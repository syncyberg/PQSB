import Introspection.Sampled
import Introspection.Products

/-! The signer of Construction 1 with retries, and its one-time unforgeability game.

    The single-round development has a message type `M`. Here `M := M₀ × R`: a
    message `m : M₀` of the retry scheme together with a nonce `ρ : R`. The
    signer runs at most `T` rounds. Round `j` runs the existing one-round signer
    at the message `(m, ρ j)` with fresh attempts under the same `k` keys, on the
    one lazily read puzzle table that all rounds and the client share. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision Independent Products
open scoped ENNReal

/-- Final reply of the retry signer. `some (ρ, pairs)` is the nonce of the round
    that succeeded with its `k` released pairs. `none` is `⊥` after every round
    failed. Failed rounds contribute nothing to the reply. -/
abbrev Reply (R N S : Type) := Option (R × List (N × S))

/-- A final move of a deterministic one-time client of the retry scheme. It
    either outputs a candidate `((M*, ρ*), pairs*)`, or asks for a signature on
    `m : M₀` and continues, with further puzzle queries, on the final reply. -/
inductive Choice (M₀ R N S : Type) where
  | finish (c : Protocol.Candidate (M₀ × R) N S)
  | request (m : M₀)
      (thenDo : Reply R N S → ClientTree ((M₀ × R) × S) (Protocol.Candidate (M₀ × R) N S))

/-- Deterministic adaptive client of the retry scheme: a decision tree of
    puzzle queries at points `((M, ρ), σ)` that ends in a `Choice`. A randomized
    client is a distribution over such trees (`AdversaryGen`). -/
abbrev Adversary (M₀ R N S : Type) := ClientTree ((M₀ × R) × S) (Choice M₀ R N S)

/-- A randomized client: after seeing the `k` public keys it fixes its coins,
    which leaves a deterministic decision tree. -/
abbrev AdversaryGen (P M₀ R N S : Type) (k : Nat) :=
  (Fin k → P) → ProbComp (Adversary M₀ R N S)

/-- The verifier of the retry scheme together with the freshness condition of
    the game. The candidate `((M*, ρ*), pairs*)` wins when `M*` differs from the
    message that was submitted for signing (if any), the `k` base signatures
    verify under their keys, and every puzzle `P((M*, ρ*), σ_i)` passes. The
    nonce is not part of the freshness condition. -/
def wins [DecidableEq M₀] (verify : K → N → S → Bool) (keys : List K)
    (signed : Option M₀) (o : (M₀ × R) × S → Bool)
    (out : Protocol.Candidate (M₀ × R) N S) : Bool :=
  decide (signed ≠ some out.1.1) && Protocol.verifies verify keys out.2 &&
    out.2.all (fun p => o (out.1,p.2))

/-- The capped retry signer `Sign'` for a fixed message `m`, on the lazily read
    table. `rounds j = (ρ j, slots j)` holds the nonce and the fresh attempts of
    round `j`. `c ρ` is the part of the row `(m, ρ)` that has been read so far,
    by the client or by an earlier round. Round `0` runs the one-round signer
    `sign` at the row of its nonce. On success the signer stops and replies with
    that nonce and the pairs. On failure it continues with the next round. After
    `T` failed rounds it replies `⊥`. The updated caches are returned. -/
def retrySign [DecidableEq R] [DecidableEq S] :
    (T : Nat) → (Fin T → R × List (List (Attempt N S))) → (R → Cache S) →
      Reply R N S × (R → Cache S)
  | 0,_,c => (none,c)
  | T+1,rounds,c =>
    let run := (sign (rounds 0).2).real (c (rounds 0).1)
    let c' := Function.update c (rounds 0).1 run.2
    match run.1 with
    | some pairs => (some ((rounds 0).1,pairs),c')
    | none => retrySign T (fun j => rounds j.succ) c'

/-- The puzzle table after signing `m`: on the rows `(m, ρ)` the values the
    signer cached take precedence over the background table. -/
def cachedAll [DecidableEq M₀] (base : (M₀ × R) × S → Bool) (m : M₀)
    (c : R → Cache S) (x : (M₀ × R) × S) : Bool :=
  if x.1.1 = m then (c x.1.2 x.2).getD (base x) else base x

/-- The real one-time unforgeability game of the retry scheme for fixed coins.
    The client reads the background table `base`. On a signing request the
    signer starts from the cache of the client's earlier reads on the rows of
    `m`, runs `retrySign`, and the client continues on the final reply (also on
    `⊥`) against the updated table. The result is whether the output wins. -/
def game [DecidableEq M₀] [DecidableEq R] [DecidableEq S]
    (verify : K → N → S → Bool) (keys : List K) (base : (M₀ × R) × S → Bool)
    (rounds : Fin T → R × List (List (Attempt N S))) (adv : Adversary M₀ R N S) : Bool :=
  let pre := observe adv base
  match pre.1 with
  | .finish c => wins verify keys none base c
  | .request m next =>
    let run := retrySign T rounds (fun ρ => preCache base (m,ρ) pre.2)
    let o := cachedAll base m run.2
    wins verify keys (some m) o (observe (next run.1) o).1

/-- One joint budget of puzzle queries for a client of the retry scheme, before
    and after the signing request, for a given final reply. -/
def Within (reply : Reply R N S) (tree : Adversary M₀ R N S) (q : Nat) : Prop :=
  match tree,q with
  | .done (.finish _),_ => True
  | .done (.request _ next),n => DepthBound (next reply) n
  | .ask _ _,0 => False
  | .ask _ next,n+1 => ∀ b, Within reply (next b) n

/-- The final move of the reduction `A'` for a fixed nonce `ρ`. A signing
    request for `m` becomes a request for `(m, ρ)` to the single-round signer.
    A successful round is passed on as the reply `(ρ, pairs)`. A failed round is
    passed on as `⊥`. -/
def lift (ρ : R) : Choice M₀ R N S → Protocol.Choice (M₀ × R) N S
  | .finish c => .finish c
  | .request m next => .request (m,ρ) (fun r => next (r.map (fun ps => (ρ,ps))))

/-- The reduction `A'` for a fixed nonce `ρ` and fixed client coins: the same
    puzzle queries, with the final move translated by `lift`. -/
def reduce (ρ : R) : Adversary M₀ R N S → Protocol.Adversary (M₀ × R) N S
  | .done c => .done (lift ρ c)
  | .ask x next => .ask x (fun b => reduce ρ (next b))

/-- The reduction `A'` of Corollary 1, an adversary against the single-round
    scheme with message type `M₀ × R`. It runs the client and answers its
    signing request with one round at a uniform nonce. -/
def reduction [SampleableType R] (client : AdversaryGen P M₀ R N S k) :
    Sampled.AdversaryGen P (M₀ × R) N S k := fun pk => do
  let adv ← client pk
  let ρ ← $ᵗ R
  return reduce ρ adv

/-- All random choices of an execution of the retry game: the public keys, the
    attempts of each of the `T` rounds for each of the `k` slots, the `T`
    nonces, the background puzzle table and the client's tree. -/
structure Execution (P M₀ R N S : Type) (k T : Nat) where
  keys : Fin k → P
  attempts : Fin T → Fin k → List (Attempt N S)
  nonces : Fin T → R
  background : (M₀ × R) × S → Bool
  adv : Adversary M₀ R N S

namespace Execution
variable {P M₀ R N S : Type} {k T : Nat}
variable [DecidableEq M₀] [DecidableEq R] [DecidableEq S]
variable (w : Execution P M₀ R N S k T)

/-- The nonce and the attempts of each round, in the form `retrySign` reads. -/
def rounds (j : Fin T) : R × List (List (Attempt N S)) :=
  (w.nonces j,List.ofFn (w.attempts j))

/-- The client wins the real retry game. -/
def win (verify : P → N → S → Bool) : Prop :=
  game verify (List.ofFn w.keys) w.background w.rounds w.adv = true

/-- The single-round execution that uses the attempts and the nonce of round
    `j` and the reduction `A'` at that nonce, with the same keys and table. -/
def round (j : Fin T) : Security.Execution P (M₀ × R) N S k :=
  ⟨w.keys,w.attempts j,w.background,reduce (w.nonces j) w.adv⟩

end Execution

/-- A round succeeds on a fresh message: the real one-round signer, run on a
    row of the puzzle table of which nothing has been read, returns pairs. -/
def roundOk [DecidableEq S] (slots : List (List (Attempt N S))) : Bool :=
  ((sign slots).real (fun _ => none)).1.isSome

section
variable {K P M₀ R N S : Type} {k T B D : Nat} [NeZero D] [SampleableType N]

/-- The private randomness of one round under fixed secret keys: `B` puzzle
    digits and `B` signed uniform selections for each of the `k` slots, exactly
    as in one round of `Sampled.experiment`. -/
def tape (scheme : Scheme K P N S) (keys : Fin k → K) (B D : Nat) [NeZero D] :
    ProbComp ((Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S)) := do
  let marks ← draws (draws ($ᵗ Fin D) B) k
  let sigs ← seq k (fun i => draws (one scheme (keys i)) B)
  return (marks,sigs)

/-- The attempts of a round: attempt `t` of slot `i` carries its selection, its
    base signature, and the coin "the digit is zero", which is the puzzle value
    the signer sees if the point is new. -/
def slots (t : (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S)) (i : Fin k) :
    List (Attempt N S) :=
  List.ofFn fun u => {nonce := (t.2 i u).1, sig := (t.2 i u).2, coin := decide (t.1 i u = 0)}

/-- The probability that one round under the secret keys `keys` succeeds on a
    fresh message. The paper's `θ` is a lower bound on this over all keys. -/
noncomputable def roundSuccess [DecidableEq S] (scheme : Scheme K P N S)
    (keys : Fin k → K) (B D : Nat) [NeZero D] : ℝ≥0∞ :=
  Pr{let t ← tape scheme keys B D}[roundOk (List.ofFn (slots t)) = true]

/-- The execution determined by the sampled values. -/
def prepare (scheme : Scheme K P N S) (keys : Fin k → K)
    (tapes : Fin T → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S))
    (adv : Adversary M₀ R N S) (table : M₀ × R → S → Fin D) (nonces : Fin T → R) :
    Execution P M₀ R N S k T :=
  ⟨fun i => scheme.pk (keys i),fun j => slots (tapes j),nonces,
   fun x => decide (table x.1 x.2 = 0),adv⟩

/-- The retry experiment: `k` key pairs, the tapes of `T` rounds under these
    keys, the client's coins given the public keys, a uniform puzzle table and
    `T` uniform nonces. -/
noncomputable def experiment [Fintype M₀] [Fintype R] [Fintype S] [SampleableType R]
    (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k) (T B D : Nat) [NeZero D] :
    ProbComp (Execution P M₀ R N S k T) := do
  let keys ← draws scheme.keygen k
  let tapes ← draws (tape scheme keys B D) T
  let adv ← client (fun i => scheme.pk (keys i))
  let table ← $ᵗ (M₀ × R → S → Fin D)
  let nonces ← draws ($ᵗ R) T
  return prepare scheme keys tapes adv table nonces

end
end Introspection.Retry
