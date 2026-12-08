import Introspection.Malleable.Basic

/-! Construction 2 of the paper (`con:script`), its one-time unforgeability game,
    and the hypotheses of Theorem 2 (`thm:script`), for the case without hidden
    oracle inputs.

    There are two random oracles, both uniform tables sampled at the start.
    `H : X → V` is the oracle of the base scheme. `chal : M × R → W` gives each
    label, a message with a nonce, its whole challenge. The message and the
    nonce affect the search only through the challenge, so the search takes a
    value in `W` and not a label. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

/-- Construction 2. The key generation and the public key of the scheme are
    those of `base`. `search` is one signing round at a challenge: it returns the
    signature payload (selections and witnesses) or fails. `baseOf` reads the base
    signature inside a payload, and `check` is the conjunction of the puzzle
    checks. `search_sign` says that a payload found by the search carries the
    honest base signature of its selections. -/
structure Construction (X V K P N S : Type) (t : Nat) (W G : Type) where
  base : Malleable.Scheme X V K P N S t
  search : (X → V) → K → W → Option G
  baseOf : G → (Fin t → N) × (Fin t → S)
  check : P → W → G → Bool
  search_sign : ∀ H k w g, search H k w = some g →
    (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i)

variable {X V K P N S M R W G L α β : Type} {t T : Nat}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The requests that a released payload answers: every component of its base signature. -/
def full (g : G) : Requests N S t :=
  fun i => some ((c.baseOf g).1 i, (c.baseOf g).2 i)

/-- Verification of the signature `(ρ, g)` on the message `m`: the base signature inside
    `g` is valid, and the puzzle checks pass at the challenge of the label `(m, ρ)`. -/
def verify (H : X → V) (chal : M × R → W) (p : P) (m : M) (ρ : R) (g : G) : Bool :=
  c.base.verify H p (c.baseOf g).1 (c.baseOf g).2 && c.check p (chal (m, ρ)) g

/-- The outcome of a list of signing rounds, each given by its nonce and its challenge:
    the nonce, the payload and the challenge of the first round whose search succeeds. -/
def rounds (H : X → V) (k : K) : List (R × W) → Option (R × G × W)
  | [] => none
  | (ρ, w) :: rest =>
    match c.search H k w with
    | some g => some (ρ, g, w)
    | none => rounds H k rest

/-- The signer with at most `T` rounds. Round `j` uses the nonce `ρs j` and the challenge
    `chal (m, ρs j)`. The reply is `(ρs j, g)` for the first `j` whose search returns a
    payload `g`, and `none` if every round fails. -/
def sign (H : X → V) (chal : M × R → W) (k : K) (m : M) (ρs : Fin T → R) : Option (R × G) :=
  (c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j)))).map fun r => (r.1, r.2.1)

end Construction

/-- A deterministic strategy with access to the two oracles: queries to `chal` at labels
    in `L`, queries to `H`, and a final value in `α`. -/
inductive Strategy (X V L W α : Type) where
  | done (out : α)
  | chal (l : L) (next : W → Strategy X V L W α)
  | hash (x : X) (next : V → Strategy X V L W α)

namespace Strategy

/-- The final value of a strategy when the oracles are the tables `H` and `chal`. -/
def run (H : X → V) (chal : L → W) : Strategy X V L W α → α
  | .done out => out
  | .chal l next => run H chal (next (chal l))
  | .hash x next => run H chal (next (H x))

/-- The labels that a strategy queries, in order, when the oracles are `H` and `chal`. -/
def labels (H : X → V) (chal : L → W) : Strategy X V L W α → List L
  | .done _ => []
  | .chal l next => l :: labels H chal (next (chal l))
  | .hash x next => labels H chal (next (H x))

/-- At most `q` queries to `chal` on every path, where a path that ends in `out` with the
    budget `q'` unused must satisfy `leaf out q'`. Queries to `H` are free. -/
inductive Within (leaf : α → Nat → Prop) : Strategy X V L W α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → Within leaf (.done out) q
  | chal (l : L) (next : W → Strategy X V L W α) (q : Nat) :
      (∀ w, Within leaf (next w) q) → Within leaf (.chal l next) (q+1)
  | hash (x : X) (next : V → Strategy X V L W α) (q : Nat) :
      (∀ v, Within leaf (next v) q) → Within leaf (.hash x next) q

end Strategy

/-- The end of the first phase of the adversary: either its output `(m, ρ, g)`, a message
    with a signature, or its single signing request for `m`, with the strategy that
    continues from the reply to an output. A reply is `none` when the signer gave up. -/
inductive Move (X V M R W G : Type) where
  | output (m : M) (ρ : R) (g : G)
  | request (m : M) (next : Option (R × G) → Strategy X V (M × R) W (M × R × G))

/-- A deterministic one-time adversary: queries to `chal` and to `H`, at most one signing
    request, more queries, then an output. -/
abbrev Tree (X V M R W G : Type) := Strategy X V (M × R) W (Move X V M R W G)

/-- The budget of the second phase: at most `q` queries to `chal`, for every reply. -/
def Move.Within : Move X V M R W G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).Within (fun _ _ => True) q

/-- At most `q` queries to `chal` on every path of the adversary, counting the queries
    before and after the signing request together and counting repetitions. -/
def Tree.Within (a : Tree X V M R W G) (q : Nat) : Prop := Strategy.Within Move.Within a q

/-- A randomized adversary draws its tree after seeing the public key. -/
abbrev Adversary (X V P M R W G : Type) := P → ProbComp (Tree X V M R W G)

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The adversary `a` wins the one-time unforgeability game with oracles `H` and `chal`,
    key `k` and signing nonces `ρs`: its output verifies, and it made no signing request
    or its output is on a message other than the one it had signed. -/
def wins (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R)
    (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let out := (next (c.sign H chal k m ρs)).run H chal
    out.1 ≠ m ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- The one-time unforgeability game of Construction 2 with a signer of at most `T` rounds:
    sample both oracles, the key, the adversary's tree and the signing nonces. -/
noncomputable def experiment [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    [SampleableType R] (T : Nat) (adv : Adversary X V P M R W G) :
    ProbComp ((X → V) × (M × R → W) × K × (Fin T → R) × Tree X V M R W G) := do
  let H ← $ᵗ (X → V)
  let chal ← $ᵗ (M × R → W)
  let k ← c.base.keygen H
  let a ← adv (c.base.pk k)
  let ρs ← $ᵗ (Fin T → R)
  return (H, chal, k, ρs, a)

/-- The probability that the adversary wins the one-time unforgeability game. -/
noncomputable def advantage [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    [SampleableType R] (T : Nat) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  Pr{let w ← c.experiment T adv}[c.wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2]

/-- The forger's bound `α` of Theorem 2. For every released payload `g₀`, a uniform
    challenge admits a payload that passes the puzzle checks and whose base signature is
    valid and a variant of the released one with probability at most `α`. -/
def ForgerBound [SampleableType W] (α : ℝ≥0∞) : Prop :=
  ∀ H k g₀, (∃ w, c.search H k w = some g₀) →
    Pr{let w ← $ᵗ W}[∃ g, c.check (c.base.pk k) w g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)] ≤ α

end Construction

/-- A deterministic search simulator: queries to `H`, requests for components of a base
    signature, then an output in `α`. It is `Malleable.Tree` with a general output. -/
inductive SimTree (X V N S : Type) (t : Nat) (α : Type) where
  | done (out : α)
  | query (x : X) (next : V → SimTree X V N S t α)
  | request (i : Fin t) (n : N) (next : S → SimTree X V N S t α)

namespace SimTree

/-- Run a simulator against the base signing oracle of the key `k`, as `Malleable.run`
    does: a second request for a component, or a request that is not allowed, ends the
    run without an output. The result is the output with the answered requests. -/
def run (sch : Scheme X V K P N S t) (H : X → V) (k : K) :
    SimTree X V N S t α → Requests N S t → Option (α × Requests N S t)
  | .done out, τ => some (out, τ)
  | .query x next, τ => run sch H k (next (H x)) τ
  | .request i n next, τ =>
    if (τ i).isNone && sch.allowed τ.asked i n then
      run sch H k (next (sch.sign H k i n)) (Function.update τ i (some (n, sch.sign H k i n)))
    else none

/-- At most `q` queries to `H` on every path. -/
inductive Within : SimTree X V N S t α → Nat → Prop where
  | done (out : α) (q : Nat) : Within (.done out) q
  | query (x : X) (next : V → SimTree X V N S t α) (q : Nat) :
      (∀ v, Within (next v) q) → Within (.query x next) (q+1)
  | request (i : Fin t) (n : N) (next : S → SimTree X V N S t α) (q : Nat) :
      (∀ s, Within (next s) q) → Within (.request i n next) q

end SimTree

/-- A search simulator receives the public key and draws a tree whose output is a
    payload with a challenge. -/
abbrev Simulator (X V P N S : Type) (t : Nat) (G W : Type) :=
  P → ProbComp (SimTree X V N S t (G × W))

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The output of a simulator tree run against the base signing oracle of the key `k`. -/
def simOut (H : X → V) (k : K) (s : SimTree X V N S t (G × W)) : Option (G × W) :=
  (s.run c.base H k Requests.empty).map Prod.fst

/-- Definition 5 without division: the search is simulatable with loss `Γ`.
    `requests`: the simulator outputs a payload `g` with a challenge, and its answered
    requests are exactly the components of the base signature in `g`.
    `dominates`: for every oracle, key and set `E`, the outcome of a round at a uniform
    challenge lies in `E` with probability at most `Γ` times the success probability of
    a round times the probability that the simulator's output lies in `E`. -/
structure Simulatable [SampleableType W] (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞) :
    Prop where
  requests : ∀ H k, ∀ s ∈ support (sim (c.base.pk k)),
    ∃ g w, s.run c.base H k Requests.empty = some ((g, w), c.full g)
  dominates : ∀ H k (E : Set (G × W)),
    Pr{let w ← $ᵗ W}[∃ g, c.search H k w = some g ∧ (g, w) ∈ E] ≤
      Γ * Pr{let w ← $ᵗ W}[(c.search H k w).isSome] *
        Pr{let s ← sim (c.base.pk k)}[∃ o ∈ c.simOut H k s, o ∈ E]

end Construction

/-! The two base adversaries of the reduction. -/

/-- Run a strategy inside the base game: queries to `chal` are answered from a table that
    the reduction holds, queries to `H` go to the oracle of the base game, and the final
    value is continued by `f`. -/
def Strategy.toBase (chal : L → W) (f : α → Malleable.Tree X V N S t) :
    Strategy X V L W α → Malleable.Tree X V N S t
  | .done out => f out
  | .chal l next => toBase chal f (next (chal l))
  | .hash x next => .query x fun v => toBase chal f (next v)

/-- Run a simulator inside the base game and continue from its output with `f`. -/
def SimTree.toBase (f : α → Malleable.Tree X V N S t) :
    SimTree X V N S t α → Malleable.Tree X V N S t
  | .done out => f out
  | .query x next => .query x fun v => toBase f (next v)
  | .request i n next => .request i n fun s => toBase f (next s)

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The output of a base adversary: the base signature inside the forged payload. -/
def outTree (out : M × R × G) : Malleable.Tree X V N S t :=
  .done (c.baseOf out.2.2).1 (c.baseOf out.2.2).2

/-- The tree of `B₁`. It runs the adversary `a` with the table `chal`. It answers the
    signing request for `m` by running the simulator `s` with its requests to the base
    signing oracle, replies with the nonce `ρ` and the simulated payload, and programs the
    table at the label `(m, ρ)` with the simulated challenge. It outputs the base
    signature of the forgery. -/
def simTree [DecidableEq M] [DecidableEq R] (chal : M × R → W) (ρ : R)
    (s : SimTree X V N S t (G × W)) (a : Tree X V M R W G) : Malleable.Tree X V N S t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request m next => s.toBase fun o =>
        (next (some (ρ, o.1))).toBase (Function.update chal (m, ρ) o.2) c.outTree

/-- The tree of `B₂`. It runs the adversary `a` with the table `chal`, answers the signing
    request with `none`, makes no request to the base signing oracle, and outputs the base
    signature of the forgery. -/
def botTree (chal : M × R → W) (a : Tree X V M R W G) : Malleable.Tree X V N S t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request _ next => (next none).toBase chal c.outTree

/-- The base adversary `B₁`: draw the adversary's tree, a table for `chal`, one nonce and
    the simulator's tree, and play `simTree`. -/
noncomputable def simReduction [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType R] (sim : Simulator X V P N S t G W)
    (adv : Adversary X V P M R W G) : Malleable.Adversary X V P N S t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × R → W)
  let ρ ← $ᵗ R
  let s ← sim p
  return c.simTree chal ρ s a

/-- The base adversary `B₂`: draw the adversary's tree and a table for `chal`, and play
    `botTree`. -/
noncomputable def botReduction [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] (adv : Adversary X V P M R W G) : Malleable.Adversary X V P N S t :=
  fun p => do
    let a ← adv p
    let chal ← $ᵗ (M × R → W)
    return c.botTree chal a

end Construction
end Introspection.Script
