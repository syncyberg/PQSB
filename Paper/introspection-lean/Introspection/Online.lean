import Introspection.Extraction
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

namespace Introspection
open OracleComp OracleSpec
open scoped ENNReal

/-- A base attack can make at most one signing query by construction. -/
inductive OneShot (N S : Type) where
  | stop (result : Option (Pair N S))
  | query (nonce : N) (next : S → Option (Pair N S))

def OneShot.run (oracle : N → S) : OneShot N S → Option (Extraction N S)
  | .stop result => result.map (⟨none, ·⟩)
  | .query n next =>
    let s := oracle n
    (next s).map (⟨some (n,s), ·⟩)

/-- Everything available to the reduction before it must query its challenge signer.
    The post-signing continuation receives only the actual base reply. -/
structure SlotPlan (N S : Type) where
  before : List S
  nonce : Option N
  continueWith : Option (Pair N S) → List S × Option (Pair N S)

def SlotPlan.view (plan : SlotPlan N S) (oracle : N → S) : View N S :=
  let issued := plan.nonce.map (fun n => (n,oracle n))
  let post := plan.continueWith issued
  ⟨plan.before,issued,post.1,post.2⟩

def onlineAttack [DecidableEq N] [DecidableEq S] (verify : N → S → Bool)
    (nonces : List N) (p : SlotPlan N S) : OneShot N S :=
  let post := fun issued =>
    let ⟨qs,out⟩ := p.continueWith issued
    (hidden nonces qs ++ out.toList).find? (admissible verify issued)
  match (hidden nonces p.before).find? (admissible verify none) with
  | some pair => .stop (some pair)
  | none =>
    match p.nonce with
    | none => .stop (post none)
    | some n => .query n (fun s => post (some (n,s)))

theorem online_eq_extract [DecidableEq N] [DecidableEq S] (verify : N → S → Bool)
    (ns : List N) (p : SlotPlan N S) (oracle : N → S) :
    (onlineAttack verify ns p).run oracle = extract verify ns (p.view oracle) := by
  rcases p with ⟨qs,n,cont⟩
  cases h : (hidden ns qs).find? (admissible verify none) <;> cases n <;>
    simp [onlineAttack,OneShot.run,extract,SlotPlan.view,h]

theorem online_iff [DecidableEq N] [DecidableEq S] (verify : N → S → Bool)
    (ns : List N) (p : SlotPlan N S) (oracle : N → S) :
    ((onlineAttack verify ns p).run oracle).isSome = true ↔ HitOrFresh verify ns (p.view oracle) := by
  rw [online_eq_extract,extract_iff]

/-- VCVio probabilities, with independent challenge-index sampling. The family
    of plans can be correlated across slots. Only the index is independent. -/
theorem indexed_extraction [DecidableEq N] [DecidableEq S] {k : ℕ} [NeZero k]
    (world : ProbComp W) (verify : W → Fin k → N → S → Bool)
    (ns : W → Fin k → List N) (plan : W → Fin k → SlotPlan N S)
    (oracle : W → Fin k → N → S) :
    Pr{let w ← world}[∃ i, HitOrFresh (verify w i) (ns w i) ((plan w i).view (oracle w i))] ≤
      (k : ℝ≥0∞) * Pr{let ok ← ($ᵗ Fin k : ProbComp (Fin k)) >>= fun i =>
        (fun w => ((onlineAttack (verify w i) (ns w i) (plan w i)).run (oracle w i)).isSome)
          <$> world}[ok = true] := by
  calc
    _ ≤ ∑ i, Pr{let w ← world}[HitOrFresh (verify w i) (ns w i) ((plan w i).view (oracle w i))] := by
      simpa only [Finset.mem_univ, true_and] using
        (prEvent_exists_finset_le Finset.univ world (fun i w => HitOrFresh (verify w i) (ns w i) ((plan w i).view (oracle w i))))
    _ = _ := by simpa only [Fintype.card_fin] using countAux.symm
where
  countAux : (Fintype.card (Fin k) : ℝ≥0∞) *
      Pr{let ok ← ($ᵗ Fin k : ProbComp (Fin k)) >>= fun i =>
        (fun w => ((onlineAttack (verify w i) (ns w i) (plan w i)).run (oracle w i)).isSome)
          <$> world}[ok = true] =
      ∑ i, Pr{let w ← world}[HitOrFresh (verify w i) (ns w i) ((plan w i).view (oracle w i))] := by
    rw [SampleableType.natCast_card_mul_prEvent_uniformSample_bind]
    apply Finset.sum_congr rfl
    intro i _
    rw [prEvent_map]
    apply prEvent_congr
    intro w
    exact online_iff _ _ _ _

end Introspection
