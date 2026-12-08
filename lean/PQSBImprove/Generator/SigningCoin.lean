/- An explicit public finite coin at the proved source success lower rate.
The threshold uses only the supported assignment count and public length
windows. Its exact finite uniform law is proved generically before the
large challenge-cardinality specialization, avoiding any enumeration. -/
import PQSBImprove.Generator.SigningRate

namespace PQSBImprove.Generator.SigningCoin
open OracleComp OracleSpec KeyMaterial SigningFibers SigningWordFibers Encoding
open scoped ENNReal

def threshold (numerator denominator : Nat) (sampler : SampleableType (Fin denominator)) : ProbComp Bool := do
  let value ← @uniformSample (Fin denominator) sampler
  pure (decide (value.val < numerator))

theorem threshold_true (numerator denominator : Nat) (sampler : SampleableType (Fin denominator))
    (bounded : numerator ≤ denominator) :
    Pr{let result ← threshold numerator denominator sampler}[result = true] =
      (numerator : ℝ≥0∞) / denominator := by
  classical
  have cardinal : (Finset.univ.filter (fun value : Fin denominator => value.val < numerator)).card = numerator := by
    let equivalence : {value : Fin denominator // value.val < numerator} ≃ Fin numerator :=
      { toFun := fun value => ⟨value.val.val, value.property⟩
        invFun := fun value => ⟨⟨value.val, lt_of_lt_of_le value.isLt bounded⟩, value.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_congr equivalence
  simp only [threshold, prEvent_norm, decide_eq_true_eq]
  rw [SampleableType.prEvent_uniformSample, cardinal, Fintype.card_fin]

@[instance_reducible] noncomputable def sampler : SampleableType (Fin (Fintype.card WordBlock)) := by
  letI : Nonempty (Fin (Fintype.card WordBlock)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  exact SampleableType.ofFintype _

noncomputable def coin (lengths : Fin 8 → Nat) : ProbComp Bool :=
  threshold (SigningRate.lowerCount lengths) (Fintype.card WordBlock) sampler

theorem lowerCount_le (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    SigningRate.lowerCount lengths ≤ Fintype.card WordBlock :=
  (acceptedFor_card_lower (Equiv.refl Cell) (fun _ => ⟨0, spread_pos⟩) lengths SigningSupport.choices valid bounded).trans
    (Finset.card_le_univ _)

theorem coin_true (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    Pr{let result ← coin lengths}[result = true] = SigningRate.lowerRate lengths :=
  threshold_true _ _ sampler (lowerCount_le lengths valid bounded)

theorem coin_false (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    Pr{let result ← coin lengths}[result = false] = 1 - SigningRate.lowerRate lengths := by
  have complement := OracleComp.prEvent_not_eq_one_sub (coin lengths) (fun result => result = true)
  simpa only [Bool.not_eq_true, coin_true lengths valid bounded] using complement

/-- The actual source failure probability is at most the public coin's
failure probability, derived from the finite source success lower bound. -/
theorem failure_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (wordSampler : SampleableType WordBlock) :
    Security.FirstSuccess.failure (@uniformSample WordBlock wordSampler)
      (NonceSearch.checkedAttempt cells noise lengths) ≤ Pr{let result ← coin lengths}[result = false] := by
  rw [coin_false lengths valid bounded]
  have complement := OracleComp.prEvent_not_eq_one_sub (@uniformSample WordBlock wordSampler)
    (fun words => (NonceSearch.checkedAttempt cells noise lengths words).isSome = true)
  have failureEq : Security.FirstSuccess.failure (@uniformSample WordBlock wordSampler)
      (NonceSearch.checkedAttempt cells noise lengths) =
      1 - Pr{let words ← @uniformSample WordBlock wordSampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome = true] := by
    refine (prEvent_congr _ _ _ ?_).trans complement
    intro words
    cases NonceSearch.checkedAttempt cells noise lengths words <;> simp
  rw [failureEq]
  exact tsub_le_tsub_left (SigningRate.success_bounds cells noise lengths valid bounded wordSampler).1 1

end PQSBImprove.Generator.SigningCoin
