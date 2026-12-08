import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Definition 4 of the paper: malleable multi-time signatures.

    The scheme signs a tuple of `t` selections, one signature component per
    selection. All algorithms may read a random oracle `H : X → V`, which a
    scheme in the standard model ignores. The adversary requests components
    one at a time, adaptively, and at most once per component. It wins with a
    valid pair that is not a variant of the requests it had answered. -/
namespace Introspection.Malleable
open OracleComp OracleSpec
open scoped ENNReal

/-- The answered requests `τ` of a run: component `i` was asked for the
    selection `n` and received the signature component `s`. -/
abbrev Requests (N S : Type) (t : Nat) := Fin t → Option (N × S)

def Requests.empty : Requests N S t := fun _ => none

/-- `τ ≤ τ'`: every answered request of `τ` is one of `τ'`. -/
def Requests.le (τ τ' : Requests N S t) : Prop := ∀ i x, τ i = some x → τ' i = some x

/-- The selections requested so far. -/
def Requests.asked (τ : Requests N S t) : Fin t → Option N := fun i => (τ i).map Prod.fst

structure Scheme (X V K P N S : Type) (t : Nat) where
  keygen : (X → V) → ProbComp K
  pk : K → P
  /-- Component `i` of the signature on a tuple whose `i`-th selection is `n`. -/
  sign : (X → V) → K → Fin t → N → S
  /-- A request is allowed when it extends the earlier ones to a tuple that can be valid. -/
  allowed : (Fin t → Option N) → Fin t → N → Bool
  verify : (X → V) → P → (Fin t → N) → (Fin t → S) → Bool
  /-- `Mall(pk, τ)`: the variants of the answered requests `τ`. -/
  mall : (X → V) → P → Requests N S t → Set ((Fin t → N) × (Fin t → S))
  mall_mono : ∀ H p τ τ', τ.le τ' → mall H p τ ⊆ mall H p τ'
  mall_empty : ∀ H p, mall H p Requests.empty = ∅
  /-- A valid signature is a variant of its own complete set of requests. -/
  mall_self : ∀ H k n, verify H (pk k) n (fun i => sign H k i (n i)) = true →
    (n, fun i => sign H k i (n i)) ∈ mall H (pk k) (fun i => some (n i, sign H k i (n i)))

/-- The malleability bound `μ` of Definition 4. -/
def Scheme.Bounded (sch : Scheme X V K P N S t) (μ : Nat) : Prop :=
  ∀ H p τ, (sch.mall H p τ).encard ≤ μ

/-- A deterministic adversary: oracle queries, component requests, then an output pair. -/
inductive Tree (X V N S : Type) (t : Nat) where
  | done (n : Fin t → N) (s : Fin t → S)
  | query (x : X) (next : V → Tree X V N S t)
  | request (i : Fin t) (n : N) (next : S → Tree X V N S t)

/-- At most `q` oracle queries on every path. -/
inductive Tree.Within : Tree X V N S t → Nat → Prop where
  | done (n : Fin t → N) (s : Fin t → S) (q : Nat) : Within (.done n s) q
  | query (x : X) (next : V → Tree X V N S t) (q : Nat) :
      (∀ v, Within (next v) q) → Within (.query x next) (q+1)
  | request (i : Fin t) (n : N) (next : S → Tree X V N S t) (q : Nat) :
      (∀ s, Within (next s) q) → Within (.request i n next) q

/-- Run the adversary against the key `k`. A second request for a component,
    or a request that is not allowed, ends the run without an output. -/
def run (sch : Scheme X V K P N S t) (H : X → V) (k : K) :
    Tree X V N S t → Requests N S t →
      Option ((Fin t → N) × (Fin t → S) × Requests N S t)
  | .done n s, τ => some (n, s, τ)
  | .query x next, τ => run sch H k (next (H x)) τ
  | .request i n next, τ =>
    if (τ i).isNone && sch.allowed τ.asked i n then
      run sch H k (next (sch.sign H k i n)) (Function.update τ i (some (n, sch.sign H k i n)))
    else none

/-- The adversary's output is valid and is not a variant of its answered requests. -/
def wins (sch : Scheme X V K P N S t) (H : X → V) (k : K) (a : Tree X V N S t) : Prop :=
  ∃ n s τ, run sch H k a Requests.empty = some (n, s, τ) ∧
    sch.verify H (sch.pk k) n s = true ∧ (n, s) ∉ sch.mall H (sch.pk k) τ

/-- A randomized adversary draws its tree after seeing the public key. -/
abbrev Adversary (X V P N S : Type) (t : Nat) := P → ProbComp (Tree X V N S t)

/-- The game `mUF`: sample the oracle and the key, then run the adversary. -/
noncomputable def experiment [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (adv : Adversary X V P N S t) :
    ProbComp ((X → V) × K × Tree X V N S t) := do
  let H ← $ᵗ (X → V)
  let k ← sch.keygen H
  let a ← adv (sch.pk k)
  return (H, k, a)

noncomputable def advantage [Fintype X] [DecidableEq X] [SampleableType V]
    (sch : Scheme X V K P N S t) (adv : Adversary X V P N S t) : ℝ≥0∞ :=
  Pr{let w ← experiment sch adv}[wins sch w.1 w.2.1 w.2.2]

end Introspection.Malleable
