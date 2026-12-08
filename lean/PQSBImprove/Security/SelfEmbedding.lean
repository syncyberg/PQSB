/- Adaptive bounds for a digest occurring inside its own queried byte input.
A fixed input has only finitely many contiguous windows of the output width.
The count is proved from injective encoding; it is not a target soundness or
oracle-independence premise. The probability theorem concerns an independent
flat table and retains the explicit initial-cache qualification.
Concrete SHA and dependency-to-this-event reductions remain separate. -/
import PQSBImprove.Security.ByteDoubleHash
import PQSBImprove.Security.AdaptiveBlocks

namespace PQSBImprove.Security.SelfEmbedding
open Selection OracleComp OracleSpec TypedHashChain
open scoped ENNReal

/-- All possible starting positions of a full-width contiguous window. -/
def windows (width : Nat) (input : Bytes) : Finset Bytes :=
  (Finset.range (input.length + 1 - width)).image fun offset => (input.drop offset).take width

theorem encoded_in_windows {Output : Type} (encode : Output → Bytes) (width : Nat)
    (size : ∀ output, (encode output).length = width) (input : Bytes) (output : Output)
    (embedded : (encode output).IsInfix input) : encode output ∈ windows width input := by
  rcases embedded with ⟨left, right, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨left.length, Finset.mem_range.mpr ?_, ?_⟩
  · simp only [List.length_append, size]
    omega
  · simp only [List.append_assoc, List.drop_left, List.take_left' (size output)]

/-- An injective width-preserving encoding gives at most one output per
window, including short and empty input cases. -/
theorem embedded_card_le {Output : Type} [Fintype Output] (encode : Output → Bytes)
    (injective : Function.Injective encode) (width : Nat)
    (size : ∀ output, (encode output).length = width) (input : Bytes) :
    (Finset.univ.filter (fun output => (encode output).IsInfix input)).card ≤ input.length + 1 - width := by
  classical
  let accepted := Finset.univ.filter (fun output => (encode output).IsInfix input)
  have included : accepted.image encode ⊆ windows width input := by
    intro value member
    obtain ⟨output, selected, rfl⟩ := Finset.mem_image.mp member
    exact encoded_in_windows encode width size input output (Finset.mem_filter.mp selected).2
  calc
    accepted.card = (accepted.image encode).card := (Finset.card_image_of_injective accepted injective).symm
    _ ≤ (windows width input).card := Finset.card_le_card included
    _ ≤ input.length + 1 - width := by
      exact Finset.card_image_le.trans (by simp)

/-- Exact uniform-output counting; no computational assumption about a hash
implementation is introduced by this finite sampling inequality. -/
theorem uniform_embedding_le {Output : Type} [Fintype Output] [SampleableType Output]
    (encode : Output → Bytes) (injective : Function.Injective encode) (width : Nat)
    (size : ∀ output, (encode output).length = width) (input : Bytes) :
    Pr{let output ← $ᵗ Output}[(encode output).IsInfix input] ≤
      (input.length + 1 - width : Nat) / (Fintype.card Output : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  simp only [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast embedded_card_le encode injective width size input

def Embedded {Input : Type} (inputBytes : Input → Bytes) (input : Input)
    (table : Input → Middle) : Prop := (List.ofFn (table input)).IsInfix (inputBytes input)

noncomputable def charge (bound : Nat) : ℝ≥0∞ :=
  (bound + 1 - 32 : Nat) / (2 : ℝ≥0∞) ^ 256

theorem uniform_middle_le (bound : Nat) (input : Bytes) (bounded : input.length ≤ bound) :
    Pr{let output ← $ᵗ Middle}[(List.ofFn output).IsInfix input] ≤ charge bound := by
  have counted := uniform_embedding_le (fun output : Middle => List.ofFn output)
    (fun _ _ same => List.ofFn_inj.mp same) 32 (fun _ => List.length_ofFn) input
  rw [middle_card, Nat.cast_pow, Nat.cast_ofNat] at counted
  refine counted.trans ?_
  unfold charge
  simp only [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show input.length + 1 - 32 ≤ bound + 1 - 32 by omega)

section Adaptive
variable {Input Result : Type} [Fintype Input] [DecidableEq Input]

omit [Fintype Input] in
/-- The bad predicate is stable outside the tested cell and obeys the
uniform-window bound for every fixed background table. -/
theorem resample_le (inputBytes : Input → Bytes) (bound : Nat)
    (bounded : ∀ input, (inputBytes input).length ≤ bound)
    (input : Input) (background : Input → Middle) :
    Pr{let output ← $ᵗ Middle}[Embedded inputBytes input (Function.update background input output)] ≤
      charge bound := by
  simpa only [Embedded, Function.update_self] using uniform_middle_le bound (inputBytes input) (bounded input)

theorem fresh_query_bound (inputBytes : Input → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Middle)) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (cache : (OracleSpec.ofFn (fun _ : Input => Middle)).QueryCache) :
    Pr{let table ← $ᵗ (Input → Middle)}[
      freshBadQuery client cache table (Embedded inputBytes)] ≤ queries * charge bound :=
  prEvent_freshBadQuery_le client queries bounded cache (Embedded inputBytes) (charge bound)
    (resample_le inputBytes bound lengthBound)

/-- Every actual query is covered from an empty initial cache, including
adaptive addresses and repeated calls. This charges queried self-embedding,
not an unqueried output invented after the computation. -/
theorem queried_bound (inputBytes : Input → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Middle)) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (Input → Middle)}[
      ∃ query ∈ tableQueryLog client table, Embedded inputBytes query.1 table] ≤
        queries * charge bound :=
  prEvent_tableQueryLog_bad_le client queries bounded (Embedded inputBytes) (charge bound)
    (resample_le inputBytes bound lengthBound)

end Adaptive

/-- Concrete finite outer-byte domain used by the lazy SHA256d simulator. -/
theorem outside_queried_bound {bound : Nat} {Result : Type}
    (client : OracleComp (OracleSpec.ofFn (fun _ : ByteDoubleHash.Outside32 bound => Middle)) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Outside32 bound → Middle)}[
      ∃ query ∈ tableQueryLog client table,
        Embedded (fun input => bytes input.val) query.1 table] ≤ queries * charge bound :=
  queried_bound (fun input : ByteDoubleHash.Outside32 bound => bytes input.val) bound
    (fun input => bytes_bound input.val) client queries bounded

end PQSBImprove.Security.SelfEmbedding
