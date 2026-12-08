import Introspection.StoppingLaw

namespace Introspection.ClaimTwo
open OracleComp OracleSpec Tapes CollisionBound CollisionTrace Security Sampled Independent Collision BaseGame StoppingLaw
open scoped ENNReal

theorem sampled_bound [Fintype K] [Fintype N] [SampleableType N] [Fintype M] [Fintype S]
    [DecidableEq M] [DecidableEq S] [DecidableEq N] [Nonempty M] [Nonempty S] [NeZero D]
    (scheme : Scheme K P N S) (client : AdversaryGen P M N S k) (hB : 0 < B) :
    Pr{let w ← Sampled.experiment scheme client B D}[w.coll] ≤
      (k*(D-1) : Nat)*(advantage scheme sameAttack + (Fintype.card N : ℝ≥0∞)⁻¹) +
      (k*(k-1)*D : Nat)*advantage scheme (crossAttack scheme) := by
  classical
  let bank' := bank scheme k B
  let raw := draws (draws ($ᵗ Fin D) B) k
  let coll (v : Fin k → Stop) := fun b => collision (sigAt (K := K) (N := N) (S := S) hB) v b
  let ae := advantage scheme sameAttack + (Fintype.card N : ℝ≥0∞)⁻¹
  let be := advantage scheme (crossAttack scheme)
  have ha : ae ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne,by simp [Fintype.card_ne_zero]⟩
  have hb : be ≠ ⊤ := ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  have hL := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (k*(D-1))) ha
  have hT := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (k*(k-1)*D)) hb
  have hR : (k*(D-1) : Nat)*ae + (k*(k-1)*D : Nat)*be ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hL,hT⟩
  apply (ENNReal.toReal_le_toReal ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne hR).mp
  have hd : 1 ≤ D := NeZero.one_le
  let finish (ms : Fin k → Fin B → Fin D) (b : Fin k → K × (Fin B → N × S)) := do
    let a ← client (fun i => scheme.pk (b i).1)
    let table ← $ᵗ (M → S → Fin D)
    return prepare scheme b ms table a
  change (Pr{let w ← raw >>= fun ms => bank' >>= finish ms}[w.coll]).toReal ≤ _
  rw [avg_bind_event]
  simp_rw [avg_bind_event bank']
  calc
    _ ≤ avg raw (fun ms => avg bank' (fun b =>
        if coll (fun i => asStop (ms i)) b then (1:ℝ) else 0)) := by
      apply avg_mono
      intro ms
      apply avg_mono
      intro b
      split
      · exact (ENNReal.toReal_le_toReal ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne (by simp)).mpr (prEvent_le_one _)
      next hn =>
        have hzero : Pr{let w ← finish ms b}[w.coll] = 0 := by
          apply (prEvent_eq_zero_iff _ _).mpr
          intro w hw hc
          unfold finish at hw
          rw [mem_support_bind_iff] at hw
          obtain ⟨a,_,hw⟩ := hw
          rw [mem_support_bind_iff] at hw
          obtain ⟨g,_,hw⟩ := hw
          simp only [support_pure,Set.mem_singleton_iff] at hw
          subst w
          exact hn (covered hB b (fun i t => decide (ms i t = 0)) hc)
        rw [hzero]; simp
    _ = profiles (1/(D:ℝ)) B k (fun st => (Pr{let b ← bank'}[coll st b]).toReal) := by
      have eq (st : Fin k → Stop) : avg bank' (fun b => if coll st b then (1:ℝ) else 0) =
          (Pr{let b ← bank'}[coll st b]).toReal := by
        rw [← mass_eq_probability]
        unfold avg mass
        apply Finset.sum_congr rfl
        intro b _
        split <;> simp_all
      simp_rw [eq]
      exact avg_profiles (D := D) B k (fun st => (Pr{let b ← bank'}[coll st b]).toReal)
    _ ≤ _ := by
      have bound := marked_collision_bound scheme hB k D (by exact_mod_cast hd)
      change _ ≤ (((k*(D-1) : Nat) : ℝ≥0∞)*ae + ((k*(k-1)*D : Nat) : ℝ≥0∞)*be).toReal
      rw [ENNReal.toReal_add hL hT]
      simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_mul]
      simpa only [ae,be,coll,bank',Nat.cast_sub hd,Nat.cast_one] using bound

end Introspection.ClaimTwo
