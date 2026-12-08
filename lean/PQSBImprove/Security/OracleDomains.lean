/- Independent oracle cells outside the honest scheme's domain can be sampled
as private adversary randomness. This exact simulation retains signing
requests, outputs, and the upstream malleability predicate, and never increases
the number of queries charged to the honest domain. The theorem applies only
when the honest scheme really is a restriction to that domain. It does not
identify a shared SHA256 implementation with independent ideal oracles. -/
import Introspection.Malleable.Uniform
import PQSBImprove.Security.TypedHashChain

namespace PQSBImprove.Security.OracleDomains
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

variable {X Y O V K P N S : Type} {t : Nat}

/-- Change only oracle query labels, retaining every response continuation,
signing request, and final output. -/
def relabelTree (labels : X → Y) : Tree X V N S t → Tree Y V N S t
  | .done selections signatures => .done selections signatures
  | .query query next => .query (labels query) (fun value => relabelTree labels (next value))
  | .request index selection next =>
    .request index selection (fun signature => relabelTree labels (next signature))

theorem relabelTree_within (labels : X → Y) (tree : Tree X V N S t)
    (queries : Nat) (bounded : tree.Within queries) :
    (relabelTree labels tree).Within queries := by
  induction bounded with
  | done selections signatures queries => exact .done selections signatures queries
  | query query next queries _ ih => exact .query (labels query) _ queries (fun value => ih value labels)
  | request index selection next queries _ ih => exact .request index selection _ queries (fun value => ih value labels)

/-- A bijection changes the scheme's query interface without changing which
oracle cell any honest operation reads. -/
def relabelScheme (labels : X ≃ Y) (scheme : Scheme Y V K P N S t) :
    Scheme X V K P N S t where
  keygen oracle := scheme.keygen (fun query => oracle (labels.symm query))
  pk := scheme.pk
  sign oracle := scheme.sign (fun query => oracle (labels.symm query))
  allowed := scheme.allowed
  verify oracle := scheme.verify (fun query => oracle (labels.symm query))
  mall oracle := scheme.mall (fun query => oracle (labels.symm query))
  mall_mono oracle := scheme.mall_mono (fun query => oracle (labels.symm query))
  mall_empty oracle := scheme.mall_empty (fun query => oracle (labels.symm query))
  mall_self oracle := scheme.mall_self (fun query => oracle (labels.symm query))

theorem run_relabel (labels : X ≃ Y) (scheme : Scheme Y V K P N S t)
    (oracle : X → V) (key : K) (tree : Tree X V N S t) (requests : Requests N S t) :
    run (relabelScheme labels scheme) oracle key tree requests =
      run scheme (fun query => oracle (labels.symm query)) key (relabelTree labels tree) requests := by
  induction tree generalizing requests with
  | done selections signatures => rfl
  | query query next ih =>
    simpa only [run, relabelTree, Equiv.symm_apply_apply] using ih (oracle query) requests
  | request index selection next ih =>
    change (if (requests index).isNone && scheme.allowed requests.asked index selection then
      run (relabelScheme labels scheme) oracle key
        (next (scheme.sign (fun query => oracle (labels.symm query)) key index selection))
        (Function.update requests index
          (some (selection, scheme.sign (fun query => oracle (labels.symm query)) key index selection)))
      else none) = _
    simp only [relabelTree, run]
    split <;> first | exact ih _ _ | rfl

theorem wins_relabel (labels : X ≃ Y) (scheme : Scheme Y V K P N S t)
    (oracle : X → V) (key : K) (tree : Tree X V N S t) :
    wins (relabelScheme labels scheme) oracle key tree ↔
      wins scheme (fun query => oracle (labels.symm query)) key (relabelTree labels tree) := by
  simp only [wins, run_relabel]
  rfl

def relabelAdversary (labels : X → Y) (adversary : Adversary X V P N S t) :
    Adversary Y V P N S t := fun publicKey => relabelTree labels <$> adversary publicKey

theorem relabelAdversary_within (labels : X → Y) (adversary : Adversary X V P N S t)
    (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    ∀ publicKey, ∀ tree ∈ support (relabelAdversary labels adversary publicKey),
      tree.Within queries := by
  intro publicKey tree present
  simp only [relabelAdversary, support_map] at present
  obtain ⟨original, supported, rfl⟩ := (Set.mem_image _ _ _).mp present
  exact relabelTree_within labels original queries (bounded publicKey original supported)

/-- Extend an honest scheme's interface without adding honest queries. -/
def extend (scheme : Scheme X V K P N S t) : Scheme (X ⊕ O) V K P N S t where
  keygen oracle := scheme.keygen (fun x => oracle (.inl x))
  pk := scheme.pk
  sign oracle := scheme.sign (fun x => oracle (.inl x))
  allowed := scheme.allowed
  verify oracle := scheme.verify (fun x => oracle (.inl x))
  mall oracle := scheme.mall (fun x => oracle (.inl x))
  mall_mono oracle := scheme.mall_mono (fun x => oracle (.inl x))
  mall_empty oracle := scheme.mall_empty (fun x => oracle (.inl x))
  mall_self oracle := scheme.mall_self (fun x => oracle (.inl x))

/-- Outside answers are selected before the adversary is run. Adaptivity and
repeated queries are preserved because all continuations use the same table. -/
def eraseOutside (outside : O → V) : Tree (X ⊕ O) V N S t → Tree X V N S t
  | .done selections signatures => .done selections signatures
  | .query (.inl x) next => .query x (fun value => eraseOutside outside (next value))
  | .query (.inr x) next => eraseOutside outside (next (outside x))
  | .request index selection next =>
    .request index selection (fun signature => eraseOutside outside (next signature))

theorem within_add (tree : Tree X V N S t) (queries : Nat) (bounded : tree.Within queries)
    (extra : Nat) : tree.Within (queries + extra) := by
  induction bounded with
  | done selections signatures queries => exact .done selections signatures _
  | query x next queries _ ih =>
    rw [Nat.add_right_comm]
    exact .query x next _ ih
  | request index selection next queries _ ih => exact .request index selection next _ ih

/-- Erasing outside accesses cannot increase the original total-query bound. -/
theorem eraseOutside_within (outside : O → V) (tree : Tree (X ⊕ O) V N S t)
    (queries : Nat) (bounded : tree.Within queries) :
    (eraseOutside outside tree).Within queries := by
  induction tree generalizing queries with
  | done selections signatures => exact .done selections signatures queries
  | query x next ih =>
    cases bounded with
    | query _ _ q children =>
      cases x with
      | inl x => exact .query x _ q (fun value => ih value q (children value))
      | inr x => exact within_add _ q (ih (outside x) q (children (outside x))) 1
  | request index selection next ih =>
    cases bounded with
    | request _ _ _ q children =>
      exact .request index selection _ _ (fun signature => ih signature _ (children signature))

/-- Equality includes the complete request transcript, including rejection of
repeated or disallowed signing requests. -/
theorem run_eraseOutside (scheme : Scheme X V K P N S t) (inside : X → V)
    (outside : O → V) (key : K) (tree : Tree (X ⊕ O) V N S t)
    (requests : Requests N S t) :
    run (extend scheme) (Sum.elim inside outside) key tree requests =
      run scheme inside key (eraseOutside outside tree) requests := by
  induction tree generalizing requests with
  | done selections signatures => rfl
  | query x next ih =>
    cases x <;> simp only [run, eraseOutside, Sum.elim_inl, Sum.elim_inr] <;> apply ih
  | request index selection next ih =>
    change (if (requests index).isNone && scheme.allowed requests.asked index selection then
      run (extend scheme) (Sum.elim inside outside) key (next (scheme.sign inside key index selection))
        (Function.update requests index (some (selection, scheme.sign inside key index selection)))
      else none) = (if (requests index).isNone && scheme.allowed requests.asked index selection then
      run scheme inside key (eraseOutside outside (next (scheme.sign inside key index selection)))
        (Function.update requests index (some (selection, scheme.sign inside key index selection)))
      else none)
    split <;> first | exact ih _ _ | rfl

theorem wins_eraseOutside (scheme : Scheme X V K P N S t) (inside : X → V)
    (outside : O → V) (key : K) (tree : Tree (X ⊕ O) V N S t) :
    wins (extend scheme) (Sum.elim inside outside) key tree ↔
      wins scheme inside key (eraseOutside outside tree) := by
  simp only [wins]
  simp_rw [run_eraseOutside]
  rfl

/-- Sampling independent outside cells is private randomized preprocessing of
the original adversary, after it has received the same public key. -/
def simulate (outsideSampler : ProbComp (O → V))
    (adversary : Adversary (X ⊕ O) V P N S t) : Adversary X V P N S t :=
  fun publicKey => do
    let outside ← outsideSampler
    let tree ← adversary publicKey
    pure (eraseOutside outside tree)

theorem simulate_within (outsideSampler : ProbComp (O → V))
    (adversary : Adversary (X ⊕ O) V P N S t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    ∀ publicKey, ∀ tree ∈ support (simulate outsideSampler adversary publicKey),
      tree.Within queries := by
  intro publicKey tree present
  simp only [simulate, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at present
  obtain ⟨outside, _, original, supported, rfl⟩ := present
  exact eraseOutside_within outside original queries (bounded publicKey original supported)

/-- The outside oracle is sampled independently, but its distribution need
not be uniform. No finiteness or length bound is imposed on its input domain. -/
theorem product_advantage_eq (scheme : Scheme X V K P N S t)
    (insideSampler : ProbComp (X → V)) (outsideSampler : ProbComp (O → V))
    (adversary : Adversary (X ⊕ O) V P N S t) :
    Pr{let inside ← insideSampler; let outside ← outsideSampler; let key ← (extend scheme).keygen (Sum.elim inside outside); let tree ← adversary (scheme.pk key)}[
        wins (extend scheme) (Sum.elim inside outside) key tree] =
    Pr{let inside ← insideSampler; let key ← scheme.keygen inside; let tree ← simulate outsideSampler adversary (scheme.pk key)}[
        wins scheme inside key tree] := by
  simp only [extend, Sum.elim_inl, simulate, prEvent_norm]
  apply prEvent_bind_congr' insideSampler
  intro inside
  rw [prEvent_bind_bind_swap]
  apply prEvent_bind_congr' (scheme.keygen inside)
  intro key
  apply prEvent_bind_congr' outsideSampler
  intro outside
  apply prEvent_congr
  intro tree
  exact wins_eraseOutside scheme inside outside key tree

/-- A security bound quantified over all bounded randomized adversaries
therefore remains valid in the independent outside-oracle experiment. -/
theorem product_advantage_le (scheme : Scheme X V K P N S t)
    (insideSampler : ProbComp (X → V)) (outsideSampler : ProbComp (O → V))
    (queries : Nat) (bound : ℝ≥0∞)
    (secure : ∀ adversary : Adversary X V P N S t,
      (∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) →
      Pr{let inside ← insideSampler; let key ← scheme.keygen inside; let tree ← adversary (scheme.pk key)}[wins scheme inside key tree] ≤ bound)
    (adversary : Adversary (X ⊕ O) V P N S t)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let inside ← insideSampler; let outside ← outsideSampler; let key ← (extend scheme).keygen (Sum.elim inside outside); let tree ← adversary (scheme.pk key)}[
        wins (extend scheme) (Sum.elim inside outside) key tree] ≤ bound := by
  rw [product_advantage_eq]
  exact secure _ (simulate_within outsideSampler adversary queries bounded)

end PQSBImprove.Security.OracleDomains
