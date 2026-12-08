import VCVio.OracleComp.Constructions.SampleableType.Measure

namespace Introspection.Collision
open OracleComp OracleSpec
open scoped ENNReal

/-- The base signer can be randomized. Its randomness is independent of the
    puzzle oracle by type. Correctness is required for every supported signature. -/
structure Scheme (K P N S : Type) where
  keygen : ProbComp K
  pk : K → P
  sign : K → N → ProbComp S
  verify : P → N → S → Bool
  correct : ∀ k n s, s ∈ support (sign k n) → verify (pk k) n s = true

structure First (K N S : Type) where
  key : K
  nonce : N
  sig : S

structure Challenge (K N S : Type) extends First K N S where
  test : N

section
variable {K P N S : Type} [SampleableType N] [Fintype N] [DecidableEq N] [DecidableEq S]
variable (scheme : Scheme K P N S)

/-- The one-signature attack signs a uniform nonce and returns that signature
    with its new, independently chosen test nonce. -/
def first : ProbComp (First K N S) := do
  let k ← scheme.keygen
  let n ← $ᵗ N
  let s ← scheme.sign k n
  return ⟨k,n,s⟩

def samePrefix : ProbComp (Challenge K N S) :=
  first scheme >>= fun a => (fun t => ({toFirst := a, test := t} : Challenge K N S)) <$> ($ᵗ N)

def oneQueryWin (z : Challenge K N S) : Prop :=
  scheme.verify (scheme.pk z.key) z.test z.sig = true ∧ z.test ≠ z.nonce

/-- The zero-query attack generates its own independent key, gets a signature
    under it locally, and submits that signature with a random challenge nonce. -/
def crossPrefix : ProbComp (Challenge K N S) := do
  let k ← scheme.keygen
  let own ← first scheme
  let n ← $ᵗ N
  return ⟨⟨k,own.nonce,own.sig⟩,n⟩

def zeroQueryWin (z : Challenge K N S) : Prop :=
  scheme.verify (scheme.pk z.key) z.test z.sig = true

/-- The extra signing operation is used solely to define the collision event. -/
def ghost (z : Challenge K N S) : ProbComp Bool :=
  (fun s => decide (s = z.sig)) <$> scheme.sign z.key z.test

theorem collision_implies_valid (prefixGame : ProbComp (Challenge K N S)) :
    Pr{let b ← prefixGame >>= ghost scheme}[b = true] ≤
    Pr{let z ← prefixGame}[zeroQueryWin scheme z] := by
  apply prEvent_bind_le_prEvent_of_support
  intro z _ hn
  rw [ghost,prEvent_map]
  apply prEvent_eq_zero_of_forall_mem_support
  intro s hs he
  have eq : s = z.sig := of_decide_eq_true he
  apply hn
  unfold zeroQueryWin
  simpa only [← eq] using scheme.correct z.key z.test s hs

omit [DecidableEq N] [DecidableEq S] in
theorem repeated_nonce :
    Pr{let z ← samePrefix scheme}[z.test = z.nonce] ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
  apply prEvent_bind_le_of_forall_le_of_support
  intro a _
  rw [prEvent_map]
  exact (SampleableType.prEvent_uniformSample_eq_singleton a.nonce).le

theorem same_key_collision :
    Pr{let b ← samePrefix scheme >>= ghost scheme}[b = true] ≤
      Pr{let z ← samePrefix scheme}[oneQueryWin scheme z] + (Fintype.card N : ℝ≥0∞)⁻¹ := by
  classical
  calc
    _ ≤ _ := collision_implies_valid scheme (samePrefix scheme)
    _ ≤ Pr{let z ← samePrefix scheme}[oneQueryWin scheme z ∨ z.test = z.nonce] := by
      apply prEvent_mono
      intro z hz
      by_cases e : z.test = z.nonce
      · exact Or.inr e
      · exact Or.inl ⟨hz,e⟩
    _ ≤ _ := (prEvent_or_le (samePrefix scheme) _ _).trans (add_le_add le_rfl (repeated_nonce scheme))

theorem different_key_collision :
    Pr{let b ← crossPrefix scheme >>= ghost scheme}[b = true] ≤
      Pr{let z ← crossPrefix scheme}[zeroQueryWin scheme z] :=
  collision_implies_valid scheme (crossPrefix scheme)

end
end Introspection.Collision
