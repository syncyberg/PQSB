/- Exact finite couplings for replacing uniform draws by rejected draws.
The original full value is retained on rejection. A successful value is
replaced by an independent uniform rejected value, so the mismatch event is
exactly the original success event. A coordinate mask changes only the
specified rejected cells; every suffix or cached cell outside the mask is
unchanged.

These laws concern fixed predicates and masks. Applying them to a real
first-success transcript requires a separate residual-cache conditioning
law; no such adaptive conditional independence is assumed here. -/
import PQSBImprove.Security.FirstSuccess

namespace PQSBImprove.Security.RejectedSampling
open OracleComp OracleSpec
open scoped ENNReal

variable {Value : Type} (accepted : Value → Bool)

abbrev Rejected := {value : Value // accepted value = false}

/-- Preserve an already rejected original value; replace a successful one
with the supplied rejected draw. -/
def repair (original : Value) (replacement : Rejected accepted) : Rejected accepted :=
  if rejected : accepted original = false then ⟨original, rejected⟩ else replacement

/-- Swap two rejected values, and leave a successful first value unchanged.
This permutation proves the repaired marginal without conditional division. -/
def exchange (pair : Value × Rejected accepted) : Value × Rejected accepted :=
  if rejected : accepted pair.1 = false then (pair.2.val, ⟨pair.1, rejected⟩) else pair

theorem exchange_involutive : Function.Involutive (exchange accepted) := by
  rintro ⟨original, replacement⟩
  by_cases rejected : accepted original = false
  · simp [exchange, rejected, replacement.property]
  · simp [exchange, rejected]

theorem repair_eq_exchange (original : Value) (replacement : Rejected accepted) :
    repair accepted original replacement = (exchange accepted (original, replacement)).2 := by
  by_cases rejected : accepted original = false <;> simp [repair, exchange, rejected]

theorem repair_rejected (original : Value) (replacement : Rejected accepted) :
    accepted (repair accepted original replacement).val = false :=
  (repair accepted original replacement).property

theorem repair_same (original : Value) (replacement : Rejected accepted)
    (rejected : accepted original = false) : (repair accepted original replacement).val = original := by
  simp [repair, rejected]

theorem repair_mismatch (original : Value) (replacement : Rejected accepted) :
    original ≠ (repair accepted original replacement).val ↔ accepted original = true := by
  cases result : accepted original with
  | false => simp [repair, result]
  | true =>
    have different : original ≠ replacement.val := by
      intro same
      have rejected := replacement.property
      rw [← same, result] at rejected
      cases rejected
    simp [repair, result, different]

section CellProbability
variable [SampleableType Value] [SampleableType (Rejected accepted)]

noncomputable def coupling : ProbComp (Value × Value) := do
  let original ← $ᵗ Value
  let replacement ← $ᵗ Rejected accepted
  pure (original, (repair accepted original replacement).val)

/-- Full joint event law, retaining both complete values. -/
theorem joint_event (event : Value × Value → Prop) :
    Pr{let pair ← coupling accepted}[event pair] =
      Pr{let pair ← $ᵗ (Value × Rejected accepted)}[
        event (pair.1, (repair accepted pair.1 pair.2).val)] := by
  rw [SampleableType.prEvent_uniformSample_prod]
  simp only [coupling, prEvent_norm]

theorem first_event (event : Value → Prop) :
    Pr{let pair ← coupling accepted}[event pair.1] = Pr{let value ← $ᵗ Value}[event value] := by
  rw [joint_event]
  exact SampleableType.prEvent_uniformSample_fst event

theorem second_event (event : Value → Prop) :
    Pr{let pair ← coupling accepted}[event pair.2] =
      Pr{let value ← $ᵗ Rejected accepted}[event value.val] := by
  rw [joint_event]
  simp only [repair_eq_exchange]
  have permuted := SampleableType.prEvent_uniformSample_comp_of_bijective
    (exchange_involutive accepted).bijective (fun pair => event pair.2.val)
  have swapped := SampleableType.prEvent_uniformSample_comp_of_bijective
    (Equiv.prodComm (Rejected accepted) Value).bijective (fun pair => event pair.2.val)
  exact permuted.trans (swapped.symm.trans
    (SampleableType.prEvent_uniformSample_fst (β := Value) (fun value : Rejected accepted => event value.val)))

/-- Exact distributional marginal identities apply to every observer. -/
theorem first_law : (Prod.fst <$> coupling accepted) =ᵈ ($ᵗ Value : ProbComp Value) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [prEvent_map] using first_event accepted event

theorem second_law : (Prod.snd <$> coupling accepted) =ᵈ
    (Subtype.val <$> ($ᵗ Rejected accepted : ProbComp (Rejected accepted))) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [prEvent_map] using second_event accepted event

/-- This coupling has exact mismatch mass equal to one-draw success. The
rejected sampler's existence excludes an impossible empty rejected fiber. -/
theorem mismatch :
    Pr{let pair ← coupling accepted}[pair.1 ≠ pair.2] =
      Pr{let value ← $ᵗ Value}[accepted value = true] := by
  rw [joint_event]
  simp only [repair_mismatch]
  exact SampleableType.prEvent_uniformSample_fst (β := Rejected accepted)
    (fun value : Value => accepted value = true)

/-- A uniform rejected subtype is exactly the conditional law of an
original uniform draw given rejection, for every event of the full value. -/
theorem conditional_event [Fintype Value] (event : Value → Prop) :
    Pr{let value ← $ᵗ Value}[accepted value = false ∧ event value] /
        Pr{let value ← $ᵗ Value}[accepted value = false] =
      Pr{let value ← $ᵗ Rejected accepted}[event value.val] := by
  classical
  have equalCount :
      (Finset.univ.filter (fun value : Value => accepted value = false ∧ event value)).card =
      (Finset.univ.filter (fun value : Rejected accepted => event value.val)).card := by
    let equivalence : {value : Value // accepted value = false ∧ event value} ≃
        {value : Rejected accepted // event value.val} :=
      { toFun := fun value => ⟨⟨value.val, value.property.1⟩, value.property.2⟩
        invFun := fun value => ⟨value.val.val, value.val.property, value.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_subtype] using Fintype.card_congr equivalence
  have rejectedCount : (Finset.univ.filter (fun value : Value => accepted value = false)).card =
      Fintype.card (Rejected accepted) := (Fintype.card_subtype _).symm
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample, equalCount, rejectedCount]
  simp only [div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)

/-- Every event can distinguish the two complete values by at most the
exact mismatch mass, with no division by rejection probability. -/
theorem event_le (event : Value → Prop) :
    Pr{let value ← $ᵗ Value}[event value] ≤
      Pr{let value ← $ᵗ Rejected accepted}[event value.val] +
        Pr{let value ← $ᵗ Value}[accepted value = true] := by
  rw [← first_event accepted event, ← second_event accepted event, ← mismatch accepted]
  exact (prEvent_mono _ _ _ (fun pair good => by
    by_cases same : pair.1 = pair.2
    · exact Or.inl (same ▸ good)
    · exact Or.inr same)).trans (prEvent_or_le _ _ _)

end CellProbability

section Tables
variable {Index : Type}

def tableRepair (mask : Index → Bool) (original : Index → Value)
    (replacement : Index → Rejected accepted) : Index → Value :=
  fun index => if mask index then (repair accepted (original index) (replacement index)).val else original index

def tableMixed (mask : Index → Bool) (pair : (Index → Value) × (Index → Rejected accepted)) : Index → Value :=
  fun index => if mask index then (pair.2 index).val else pair.1 index

def tableExchange (mask : Index → Bool)
    (pair : (Index → Value) × (Index → Rejected accepted)) :
    (Index → Value) × (Index → Rejected accepted) :=
  (fun index => if mask index then (exchange accepted (pair.1 index, pair.2 index)).1 else pair.1 index,
   fun index => if mask index then (exchange accepted (pair.1 index, pair.2 index)).2 else pair.2 index)

theorem tableExchange_involutive (mask : Index → Bool) :
    Function.Involutive (tableExchange accepted mask) := by
  intro pair
  apply Prod.ext <;> funext index
  · cases active : mask index with
    | false => simp [tableExchange, active]
    | true =>
      simpa only [tableExchange, active, Bool.true_eq, ↓reduceIte] using
        congrArg Prod.fst (exchange_involutive accepted (pair.1 index, pair.2 index))
  · cases active : mask index with
    | false => simp [tableExchange, active]
    | true =>
      simpa only [tableExchange, active, Bool.true_eq, ↓reduceIte] using
        congrArg Prod.snd (exchange_involutive accepted (pair.1 index, pair.2 index))

theorem tableRepair_eq_mixed_exchange (mask : Index → Bool)
    (pair : (Index → Value) × (Index → Rejected accepted)) :
    tableRepair accepted mask pair.1 pair.2 = tableMixed accepted mask (tableExchange accepted mask pair) := by
  funext index
  cases active : mask index <;>
    simp [tableRepair, tableMixed, tableExchange, active, repair_eq_exchange]

theorem tableRepair_unchanged (mask : Index → Bool) (original : Index → Value)
    (replacement : Index → Rejected accepted) (index : Index) (inactive : mask index = false) :
    tableRepair accepted mask original replacement index = original index := by
  simp [tableRepair, inactive]

theorem tableRepair_rejected (mask : Index → Bool) (original : Index → Value)
    (replacement : Index → Rejected accepted) (index : Index) (active : mask index = true) :
    accepted (tableRepair accepted mask original replacement index) = false := by
  simpa only [tableRepair, active, Bool.true_eq, ↓reduceIte] using
    repair_rejected accepted (original index) (replacement index)

theorem tableRepair_mismatch (mask : Index → Bool) (original : Index → Value)
    (replacement : Index → Rejected accepted) :
    original ≠ tableRepair accepted mask original replacement ↔
      ∃ index, mask index = true ∧ accepted (original index) = true := by
  classical
  have equal : original = tableRepair accepted mask original replacement ↔
      ∀ index, original index = tableRepair accepted mask original replacement index :=
    ⟨fun same index => congrFun same index, fun same => funext same⟩
  change (¬ original = tableRepair accepted mask original replacement) ↔ _
  rw [equal, not_forall]
  apply exists_congr
  intro index
  cases active : mask index <;> simp [tableRepair, active, repair_mismatch]

variable [Fintype Index] [SampleableType Value] [SampleableType (Rejected accepted)]

noncomputable def tableCoupling (mask : Index → Bool) : ProbComp ((Index → Value) × (Index → Value)) := do
  let original ← $ᵗ (Index → Value)
  let replacement ← $ᵗ (Index → Rejected accepted)
  pure (original, tableRepair accepted mask original replacement)

theorem table_joint_event (mask : Index → Bool) (event : (Index → Value) × (Index → Value) → Prop) :
    Pr{let pair ← tableCoupling accepted mask}[event pair] =
      Pr{let pair ← $ᵗ ((Index → Value) × (Index → Rejected accepted))}[
        event (pair.1, tableRepair accepted mask pair.1 pair.2)] := by
  rw [SampleableType.prEvent_uniformSample_prod]
  simp only [tableCoupling, prEvent_norm]

theorem table_first_event (mask : Index → Bool) (event : (Index → Value) → Prop) :
    Pr{let pair ← tableCoupling accepted mask}[event pair.1] =
      Pr{let original ← $ᵗ (Index → Value)}[event original] := by
  rw [table_joint_event]
  exact SampleableType.prEvent_uniformSample_fst event

/-- The complete repaired table has exactly the product law of independent
uniform rejected cells inside the mask and independent uniform cells outside
it. This retains every suffix cell, not just the signer output. -/
theorem table_second_event (mask : Index → Bool) (event : (Index → Value) → Prop) :
    Pr{let pair ← tableCoupling accepted mask}[event pair.2] =
      Pr{let original ← $ᵗ (Index → Value); let replacement ← $ᵗ (Index → Rejected accepted)}[
        event (fun index => if mask index then (replacement index).val else original index)] := by
  rw [table_joint_event]
  simp only [tableRepair_eq_mixed_exchange]
  have law := SampleableType.prEvent_uniformSample_comp_of_bijective
    (tableExchange_involutive accepted mask).bijective (fun pair => event (tableMixed accepted mask pair))
  exact law.trans (SampleableType.prEvent_uniformSample_prod _)

theorem table_mismatch (mask : Index → Bool) :
    Pr{let pair ← tableCoupling accepted mask}[pair.1 ≠ pair.2] =
      Pr{let original ← $ᵗ (Index → Value)}[
        ∃ index, mask index = true ∧ accepted (original index) = true] := by
  rw [table_joint_event]
  simp only [tableRepair_mismatch]
  exact SampleableType.prEvent_uniformSample_fst (β := Index → Rejected accepted)
    (fun original : Index → Value => ∃ index, mask index = true ∧ accepted (original index) = true)

theorem table_first_law (mask : Index → Bool) :
    (Prod.fst <$> tableCoupling accepted mask) =ᵈ ($ᵗ (Index → Value) : ProbComp _) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [prEvent_map] using table_first_event accepted mask event

/-- Full distributional form of the fixed masked product law. -/
theorem table_second_law (mask : Index → Bool) :
    (Prod.snd <$> tableCoupling accepted mask) =ᵈ
      (do
        let original ← $ᵗ (Index → Value)
        let replacement ← $ᵗ (Index → Rejected accepted)
        pure (fun index => if mask index then (replacement index).val else original index)) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [prEvent_norm] using table_second_event accepted mask event

omit [Fintype Index] [SampleableType Value] [SampleableType (Rejected accepted)] in
/-- A fixed rejected prefix is one mask instance. Every later cell is
unchanged in each coupled run, not merely equal in distribution. -/
theorem prefix_suffix_unchanged {count : Nat} (cutoff : Nat) (original : Fin count → Value)
    (replacement : Fin count → Rejected accepted) (index : Fin count) (suffix : cutoff ≤ index.val) :
    tableRepair accepted (fun position : Fin count => decide (position.val < cutoff)) original replacement index =
      original index :=
  tableRepair_unchanged accepted _ original replacement index (by simp [Nat.not_lt.mpr suffix])

end Tables

end PQSBImprove.Security.RejectedSampling
