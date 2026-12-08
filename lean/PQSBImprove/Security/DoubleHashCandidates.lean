/- Candidate counting for a SHA256d-shaped finite byte-oracle experiment.
The mixed digest client receives actual big-endian 256-bit values. A single
uniform SHA-shaped table supplies both hash layers at their distinct byte
inputs; repeated BIP143 bytes remain one cell. The result payload is preserved.

The transaction family, component-hash function, pool and counting parameters
are fixed before sampling. The birthday term charges the entire byte family,
not just the cells an adaptive execution happens to visit. This does not yet
identify the experiment with component hashing or arbitrary raw SHA access
using the same oracle. No concrete or quantum SHA security is asserted. -/
import PQSBImprove.Security.IteratedHash
import PQSBImprove.Security.CandidateCompletion
import PQSBImprove.Transaction.OracleSoundness
import VCVio.OracleComp.QueryTracking.Birthday

namespace PQSBImprove.Security.DoubleHashCandidates
open Selection Sighash OracleComp OracleSpec TypedHashChain
open Curve.DigestSampling AdaptiveBlocks TransactionBlocks
open scoped ENNReal

/-- Fixed-width big-endian decoding does not merge two byte strings. -/
theorem unsigned_injective_of_length {left right : Bytes}
    (lengths : left.length = right.length) (same : Encoding.unsigned left = Encoding.unsigned right) :
    left = right := by
  induction left generalizing right with
  | nil => simpa only [List.length_nil, List.length_eq_zero_iff, eq_comm] using lengths
  | cons byte tail ih =>
    cases right with
    | nil => simp at lengths
    | cons other rest =>
      have tails : tail.length = rest.length := by simp only [List.length_cons] at lengths; omega
      have power : 0 < 256 ^ tail.length := by positivity
      have tailBound := Encoding.unsigned_lt tail
      have restBound := Encoding.unsigned_lt rest
      rw [← tails] at restBound
      simp only [Encoding.unsigned, ← tails] at same
      have head : byte.toNat = other.toNat := by
        have divided := congrArg (fun value => value / 256 ^ tail.length) same
        rw [Nat.add_comm (byte.toNat * _) _, Nat.add_mul_div_right _ _ power,
          Nat.add_comm (other.toNat * _) _, Nat.add_mul_div_right _ _ power,
          Nat.div_eq_of_lt tailBound, Nat.div_eq_of_lt restBound, Nat.zero_add, Nat.zero_add] at divided
        exact divided
      have restSame : Encoding.unsigned tail = Encoding.unsigned rest := by rw [head] at same; omega
      rw [UInt8.toNat_inj.mp head, ih tails restSame]

def word (middle : Middle) : Word :=
  ⟨Encoding.unsigned (List.ofFn middle), by
    simpa only [List.length_ofFn, wordCount,
      show (256 : Nat) ^ 32 = 2 ^ 256 from by decide] using
      Encoding.unsigned_lt (List.ofFn middle)⟩

theorem word_injective : Function.Injective word := by
  intro left right same
  have value := congrArg (fun value : Word => value.val) same
  change Encoding.unsigned (List.ofFn left) = Encoding.unsigned (List.ofFn right) at value
  exact List.ofFn_inj.mp (unsigned_injective_of_length (by simp) value)

theorem word_bijective : Function.Bijective word := by
  apply (Fintype.bijective_iff_injective_and_card word).mpr
  exact ⟨word_injective, middle_card.trans (Fintype.card_fin wordCount).symm⟩

/-- The bijection's forward map is the concrete byte decoder used by the
transaction model, not an arbitrary enumeration of the two finite sets. -/
noncomputable def wordEquiv : Middle ≃ Word := Equiv.ofBijective word word_bijective

noncomputable def wordTableEquiv (Input : Type) : (Input → Middle) ≃ (Input → Word) :=
  Equiv.arrowCongr (Equiv.refl Input) wordEquiv

@[simp] theorem wordTableEquiv_apply {Input : Type} (table : Input → Middle) (input : Input) :
    wordTableEquiv Input table input = word (table input) := rfl

def firstInput {Index : Type} (family : Family Index) (input : FullInput family) :
    IteratedHash.ByteInput family := ⟨input.val, ⟨.inl input, rfl⟩⟩

def secondInput {Index : Type} (family : Family Index) (middle : Middle) :
    IteratedHash.ByteInput family := ⟨IteratedHash.encode middle, ⟨.inr middle, rfl⟩⟩

def digestTable {Index : Type} (family : Family Index)
    (oracle : IteratedHash.ByteInput family → Middle) : FullInput family → Word :=
  fun input => word (oracle (secondInput family (oracle (firstInput family input))))

theorem digestTable_eq {Index : Type} (family : Family Index)
    (oracle : IteratedHash.ByteInput family → Middle) :
    digestTable family oracle = wordTableEquiv (FullInput family)
      ((IteratedHash.layersEquiv family oracle).2 ∘ (IteratedHash.layersEquiv family oracle).1) := rfl

/-- Restriction of arbitrary concrete functions commutes with composition.
This is pointwise; it does not make an oracle-dependent family independent. -/
theorem algorithms_table {Index : Type} (family : Family Index)
    (algorithms : Transaction.OracleSoundness.Algorithms) (input : FullInput family) :
    digestTable family (fun bytes => algorithms.sha256 bytes.val) input =
      word (algorithms.hash256 input.val) := rfl

theorem concrete_table {Index : Type} (family : Family Index) (input : FullInput family) :
    digestTable family (IteratedHash.concreteOracle family) input = word (Hash.hash256 input.val) := by
  change word ((IteratedHash.layersEquiv family (IteratedHash.concreteOracle family)).2
    ((IteratedHash.layersEquiv family (IteratedHash.concreteOracle family)).1 input)) = _
  rw [IteratedHash.concrete_layers]

/-- The discarded candidate probe preserves the complete original payload
under the same composed table, including all adaptively chosen responses. -/
theorem output_preserved {Index Result : Type} (family : Family Index)
    (candidate : Result → Option Index) (client : OracleComp (fullSpec family) Result)
    (oracle : IteratedHash.ByteInput family → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn (digestTable family oracle))
        (CandidateCompletion.complete family candidate client) =
      evalWithAnswerFn (QueryImpl.ofFn (digestTable family oracle)) client :=
  CandidateCompletion.output_preserved family candidate client (digestTable family oracle)

abbrev shaSpec {Index : Type} (family : Family Index) : OracleSpec (IteratedHash.ByteInput family) :=
  OracleSpec.ofFn (fun _ => Middle)

instance shaInputInhabited {Index : Type} (family : Family Index) :
    Inhabited (IteratedHash.ByteInput family) := ⟨secondInput family (fun _ => 0)⟩

noncomputable instance shaUniformAnswers {Index : Type} (family : Family Index) :
    UniformAnswerMeasure (shaSpec family) := UniformAnswerMeasure.ofFiniteNonempty _

/-- Both steps access the same byte oracle. A digest query exposes only the
second output; the first response determines the actual second input bytes. -/
def shaRoute {Index : Type} (family : Family Index) :
    QueryImpl (fullSpec family) (OracleComp (shaSpec family)) :=
  ⟨fun input => do
    let middle ← (shaSpec family).query (firstInput family input)
    let output ← (shaSpec family).query (secondInput family middle)
    pure (word output)⟩

def shaClient {Index Result : Type} (family : Family Index)
    (client : OracleComp (fullSpec family) Result) : OracleComp (shaSpec family) Result :=
  simulateQ (shaRoute family) client

theorem shaRoute_answer {Index : Type} (family : Family Index)
    (oracle : IteratedHash.ByteInput family → Middle) (input : FullInput family) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (shaRoute family input) = digestTable family oracle input := by
  simp [shaRoute, digestTable, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]

theorem sha_return_eq {Index Result : Type} (family : Family Index)
    (client : OracleComp (fullSpec family) Result) (oracle : IteratedHash.ByteInput family → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (shaClient family client) =
      evalWithAnswerFn (QueryImpl.ofFn (digestTable family oracle)) client := by
  rw [shaClient, evalWithAnswerFn_simulateQ]
  congr 1

theorem sha_observations_eq {Index Result : Type} (family : Family Index)
    (client : OracleComp (fullSpec family) Result) (oracle : IteratedHash.ByteInput family → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (shaClient family client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn (digestTable family oracle)) client,
        tableQueryLog client (digestTable family oracle)) := by
  rw [sha_return_eq, evalWithAnswerFn_withQueryLog]
  rfl

/-- A digest call costs two SHA accesses, including repeated accesses. -/
theorem sha_query_bound {Index Result : Type} (family : Family Index)
    (client : OracleComp (fullSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (shaClient family client) (queries * 2) := by
  apply bounded.simulateQ_of_step_le
  intro input
  simp [shaRoute, IsTotalQueryBound]

open scoped Classical in
/-- This bound is about the cells actually visited by an arbitrary adaptive
SHA client, including direct access to 32-byte second-layer inputs. It is a
separate collision event: substituting it for the whole-family term in the
candidate bound requires a same-execution composition coupling. -/
theorem touched_cache_collision_bound {Index Result : Type} (family : Family Index)
    (client : OracleComp (shaSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    Pr{let final ← (simulateQ cachingOracle client).run ∅}[CacheHasCollision final.2] ≤
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  simpa only [middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    prEvent_cacheCollision_le_birthday_total_tight client queries bounded (fun _ => le_rfl)

open scoped Classical in
theorem digest_touched_cache_collision_bound {Index Result : Type} (family : Family Index)
    (client : OracleComp (fullSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    Pr{let final ← (simulateQ cachingOracle (shaClient family client)).run ∅}[
      CacheHasCollision final.2] ≤
      (((queries * 2) * (queries * 2 - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
  touched_cache_collision_bound family (shaClient family client) (queries * 2)
    (sha_query_bound family client queries bounded)

section Probability
variable {Index Result : Type} [Fintype Index] (family : Family Index)

open scoped Classical in
/-- Lazy sampling of the single byte oracle has exactly the finite-table
return law. Applying this to withQueryLog preserves the original transcript. -/
theorem sha_random_oracle_return (client : OracleComp (fullSpec family) Result) :
    (simulateQ randomOracle (shaClient family client)).run' ∅ =ᵈ
      (do let oracle ← $ᵗ (IteratedHash.ByteInput family → Middle)
          pure (evalWithAnswerFn (QueryImpl.ofFn (digestTable family oracle)) client)) := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro result
  let : MeasurableSpace Result := ⊤
  rw [(EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_randomOracle_run'_eq_completeTable (shaClient family client)
      ∅)).prEvent_eq (· = result)]
  simp only [prEvent_norm, completeTable_empty, sha_return_eq]

theorem uniform_word_table (accepted : (FullInput family → Word) → Prop) :
    Pr{let table ← $ᵗ (FullInput family → Middle)}[
      accepted (wordTableEquiv (FullInput family) table)] =
      Pr{let table ← $ᵗ (FullInput family → Word)}[accepted table] :=
  SampleableType.prEvent_uniformSample_equiv (wordTableEquiv (FullInput family)) accepted

/-- The exact CandidateCompletion event is evaluated on the two-step table.
The Q+1 term retains its meaning as a canonical-coordinate proof probe; it is
not the cost of a real nine-digest verifier or of each underlying SHA call. -/
theorem returned_hit_bound {n : Nat} (parameters : Parameters n)
    (candidate : Result → Option Index) (client : OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let oracle ← $ᵗ (IteratedHash.ByteInput family → Middle)}[
      CandidateCompletion.ReturnedHit family parameters candidate client (digestTable family oracle)] ≤
      (queries + 1) * charge parameters +
        ((Fintype.card (FullInput family)).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have transfer := IteratedHash.actual_composition_bound family
    (fun table => CandidateCompletion.ReturnedHit family parameters candidate client
      (wordTableEquiv (FullInput family) table))
  rw [uniform_word_table family] at transfer
  change Pr{let oracle ← $ᵗ (IteratedHash.ByteInput family → Middle)}[
    CandidateCompletion.ReturnedHit family parameters candidate client (digestTable family oracle)] ≤ _ at transfer
  have final := transfer.trans (add_le_add le_rfl
    (CandidateCompletion.returned_hit_bound family parameters candidate client queries bounded))
  simpa only [add_comm] using final

/-- The same counting bound holds after revealing the entire first layer:
the adaptive digest client and candidate decoder may depend on that table.
The family and prior parameters remain fixed. Direct second-layer oracle
observations are not given by this stronger first-layer experiment. -/
theorem exposed_first_bound {n : Nat} (parameters : Parameters n)
    (candidate : (FullInput family → Middle) → Result → Option Index)
    (client : (FullInput family → Middle) → OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : ∀ first, IsTotalQueryBound (client first) queries) :
    Pr{let first ← $ᵗ (FullInput family → Middle); let second ← $ᵗ (Middle → Middle)}[
      CandidateCompletion.ReturnedHit family parameters (candidate first) (client first)
        (wordTableEquiv (FullInput family) (second ∘ first))] ≤
      (queries + 1) * charge parameters +
        ((Fintype.card (FullInput family)).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have conditioned (first : FullInput family → Middle) (injective : Function.Injective first) :
      Pr{let second ← $ᵗ (Middle → Middle)}[
        CandidateCompletion.ReturnedHit family parameters (candidate first) (client first)
          (wordTableEquiv (FullInput family) (second ∘ first))] ≤
        (queries + 1) * charge parameters := by
    rw [IteratedHash.composition_event first injective
      (fun table => CandidateCompletion.ReturnedHit family parameters (candidate first) (client first)
        (wordTableEquiv (FullInput family) table)), uniform_word_table family]
    exact CandidateCompletion.returned_hit_bound family parameters (candidate first) (client first)
      queries (bounded first)
  have transfer := prEvent_bind_le_prEvent_add ($ᵗ (FullInput family → Middle))
    (fun first => (fun second : Middle → Middle =>
      CandidateCompletion.ReturnedHit family parameters (candidate first) (client first)
        (wordTableEquiv (FullInput family) (second ∘ first))) <$> ($ᵗ (Middle → Middle)))
    (fun first => ¬ Function.Injective first) id
    (ε := (queries + 1) * charge parameters)
    (fun first good => by
      simpa only [prEvent_map, id_eq] using conditioned first (not_not.mp good))
  have final := transfer.trans (add_le_add
    (IteratedHash.first_layer_collision (A := FullInput family)) le_rfl)
  simpa only [prEvent_norm, id_eq, add_comm] using final

theorem exposed_first_byte_bound {n : Nat} (parameters : Parameters n)
    (candidate : (FullInput family → Middle) → Result → Option Index)
    (client : (FullInput family → Middle) → OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : ∀ first, IsTotalQueryBound (client first) queries) :
    Pr{let oracle ← $ᵗ (IteratedHash.ByteInput family → Middle)}[
      CandidateCompletion.ReturnedHit family parameters
        (candidate (IteratedHash.layersEquiv family oracle).1)
        (client (IteratedHash.layersEquiv family oracle).1) (digestTable family oracle)] ≤
      (queries + 1) * charge parameters +
        ((Fintype.card (FullInput family)).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  simp only [digestTable_eq]
  rw [IteratedHash.layers_law family (fun pair =>
    CandidateCompletion.ReturnedHit family parameters (candidate pair.1) (client pair.1)
      (wordTableEquiv (FullInput family) (pair.2 ∘ pair.1)))]
  exact exposed_first_bound family parameters candidate client queries bounded

end Probability
end PQSBImprove.Security.DoubleHashCandidates
