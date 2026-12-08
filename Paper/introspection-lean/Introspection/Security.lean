import Introspection.Embedding
import Introspection.RowClient
import Introspection.Schedule
import VCVio.EvalDist.ProbabilityBounds

namespace Introspection.Security
open OracleSpec OracleComp Protocol Transcript BaseGame Collision
open scoped ENNReal

/-- All random choices of a reference execution, including the adversary's private coins. -/
structure Execution (K M N S : Type) (k : Nat) where
  keys : Fin k → K
  attempts : Fin k → List (Attempt N S)
  background : M × S → Bool
  adv : Adversary M N S

namespace Execution
variable [DecidableEq M] [DecidableEq S]
variable (w : Execution K M N S k)

def data := List.ofFn w.attempts
def trace := Transcript.run w.background w.data w.adv
def coll := ¬ NoColl (sign w.data).virtualRun.2
def exposed (verify : K → N → S → Bool) : Prop := ∃ i : Fin k,
  HitOrFresh (verify (w.keys i)) ((scanSlot (w.attempts i)).virtualRun.2.map Attempt.nonce)
    (atSlot w.trace i.val)
def realWin (verify : K → N → S → Bool) : Prop :=
  realGame verify (List.ofFn w.keys) w.background w.data w.adv = true
def simWin (verify : K → N → S → Bool) : Prop :=
  simulatedGame verify (List.ofFn w.keys) w.background w.data w.adv = true
def fresh (verify : K → N → S → Bool) : Prop :=
  ∃ i : Fin k, ∃ p : N × S, (atSlot w.trace i.val).output = some p ∧
    verify (w.keys i) p.1 p.2 = true ∧ (atSlot w.trace i.val).released ≠ some p

theorem fresh_exposed (verify : K → N → S → Bool) (h : w.fresh verify) : w.exposed verify := by
  obtain ⟨i,p,hp,hv,hr⟩ := h
  exact ⟨i,Or.inr (Or.inr ⟨p,hp,hv,hr⟩)⟩

def reused (verify : K → N → S → Bool) : Prop := w.simWin verify ∧ ¬w.coll ∧ ¬w.fresh verify

theorem win_cover (verify : K → N → S → Bool) (correct : ∀ i a,
    a ∈ (scanSlot (w.attempts i)).virtualRun.2 → verify (w.keys i) a.nonce a.sig = true)
    (h : w.realWin verify) : (w.reused verify ∨ w.exposed verify) ∨ w.coll := by
  classical
  by_cases hc : w.coll
  · exact Or.inr hc
  by_cases he : w.exposed verify
  · exact Or.inl (Or.inr he)
  have hgood := good_of_no_slot_hit w.background w.attempts _ w.adv correct
    (Classical.not_not.mp hc) (fun i hi => he ⟨i,hi⟩)
  obtain eq := real_eq_sim_on_good verify (List.ofFn w.keys) _ _ _ hgood
  refine Or.inl (Or.inl ⟨?_,hc,fun hf => he (w.fresh_exposed verify hf)⟩)
  unfold realWin at h
  unfold simWin data
  rw [← eq]
  exact h

end Execution

/-- Probability of the operational real game, bounded by three precisely
    defined events on one reference experiment. -/
theorem real_game_decomposition [DecidableEq M] [DecidableEq S]
    (world : ProbComp (Execution K M N S k)) (verify : K → N → S → Bool)
    (correct : ∀ w ∈ support world, ∀ i a, a ∈ (scanSlot (w.attempts i)).virtualRun.2 →
      verify (w.keys i) a.nonce a.sig = true) :
    Pr{let w ← world}[w.realWin verify] ≤ Pr{let w ← world}[w.reused verify] +
      Pr{let w ← world}[w.exposed verify] + Pr{let w ← world}[w.coll] := by
  let R := fun w : Execution K M N S k => w.reused verify
  let E := fun w : Execution K M N S k => w.exposed verify
  let C := fun w : Execution K M N S k => w.coll
  calc
    _ ≤ Pr{let w ← world}[(R w ∨ E w) ∨ C w] :=
      prEvent_mono_of_support _ _ _ (fun w hw => w.win_cover verify (correct w hw))
    _ ≤ _ := (prEvent_or_le world _ _).trans (add_le_add (prEvent_or_le world R E) le_rfl)

/-- Arithmetic composition, explicitly conditional on the three event estimates
    for the supplied world. All three advantages refer to the actual one-query
    SUF experiment. The conclusion selects one concrete base adversary. -/
theorem compose [DecidableEq M] [DecidableEq N] [DecidableEq S] [SampleableType N]
    (scheme : Scheme SK P N S) (world : ProbComp (Execution P M N S k))
    (q D ell : Nat) (hk : 1 ≤ k) (hd : 1 ≤ D)
    (attack : Attacker P N S)
    (correct : ∀ w ∈ support world, ∀ i a, a ∈ (scanSlot (w.attempts i)).virtualRun.2 →
      scheme.verify (w.keys i) a.nonce a.sig = true)
    (rows : Pr{let w ← world}[w.reused scheme.verify] ≤ (q+1 : ℝ≥0∞) / D^k)
    (hits : Pr{let w ← world}[w.exposed scheme.verify] ≤ k*advantage scheme attack)
    (collisions : Pr{let w ← world}[w.coll] ≤
      (k * (D-1) : Nat) * (advantage scheme sameAttack + (2 : ℝ≥0∞)⁻¹^ell) +
      (k*(k-1)*D : Nat)*advantage scheme (crossAttack scheme)) :
    ∃ best ∈ [attack,sameAttack,crossAttack scheme],
      Pr{let w ← world}[w.realWin scheme.verify] ≤
        (q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
        (k*D : Nat)/(2 : ℝ≥0∞)^ell := by
  classical
  let a := advantage scheme attack
  let b := advantage scheme (sameAttack : Attacker P N S)
  let c := advantage scheme (crossAttack scheme)
  obtain ⟨best,mem,ha,hb,hc⟩ : ∃ best ∈ [attack,sameAttack,crossAttack scheme],
      a ≤ advantage scheme best ∧ b ≤ advantage scheme best ∧ c ≤ advantage scheme best := by
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact ⟨crossAttack scheme,by simp,hab.trans hbc,hbc,le_rfl⟩
      · exact ⟨sameAttack,by simp,hab,le_rfl,le_of_not_ge hbc⟩
    · by_cases hac : a ≤ c
      · exact ⟨crossAttack scheme,by simp,hac,(le_of_not_ge hab).trans hac,le_rfl⟩
      · exact ⟨attack,by simp,le_rfl,le_of_not_ge hab,le_of_not_ge hac⟩
  refine ⟨best,mem,?_⟩
  have coef : k + k*(D-1) + k*(k-1)*D = k^2*D := by
    obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨d',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have small : ((k*(D-1) : Nat) : ℝ≥0∞) ≤ (k*D : Nat) := by
    exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le _ _)
  have hh := (real_game_decomposition world scheme.verify correct).trans
    (add_le_add (add_le_add rows hits) collisions)
  let ε := (2 : ℝ≥0∞)⁻¹^ell
  let A := advantage scheme best
  calc
    _ ≤ _ := hh
    _ ≤ (q+1 : ℝ≥0∞)/D^k + k*A +
        ((k*(D-1) : Nat)*(A+ε) + (k*(k-1)*D : Nat)*A) := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_right ha _))
        (add_le_add (mul_le_mul_right (add_le_add hb le_rfl) _) (mul_le_mul_right hc _))
    _ = (q+1 : ℝ≥0∞)/D^k + ((k+k*(D-1)+k*(k-1)*D : Nat) : ℝ≥0∞)*A +
        (k*(D-1) : Nat)*ε := by push_cast; ring
    _ ≤ _ := by
      rw [coef]
      apply add_le_add le_rfl
      simpa only [ε,div_eq_mul_inv,ENNReal.inv_pow] using (mul_le_mul_left small ε)

end Introspection.Security
