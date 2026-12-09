/- Keep the original caller value beside the literal acceptance Boolean
through generated setup and raw-oracle accounting. A pure qualification of
that actual value, such as transaction novelty, remains the same event on
both sides. It is not a premise asserting security of accepted execution. -/
import PQSBImprove.Security.GeneratedAcceptanceCharge

namespace PQSBImprove.Security.GeneratedQualifiedAcceptance
open OracleComp OracleSpec Selection Segwit Transaction Generator
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open GeneratedSecurityPrefix
open scoped ENNReal

attribute [local irreducible] RawCheckedMetadata.complete RawCheckedMetadata.program
  DynamicRawSpend.complete GeneratedPool.rawScan GeneratedPool.root

variable {bound : Nat} {Value : Type}

/-- Verification and completion retain the caller's actual return value. -/
theorem dynamic_value (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Value → Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : DynamicRawSpend.Outcome bound raw index coins => (result.1, result.2.1)) <$>
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
        (DynamicRawSpend.complete large tables.2 pool first pub pubFits coins raw index client) =
      (fun value => (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables)
        (pool value) first pub (raw value) (index value) coins)) <$>
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client := by
  rw [DynamicRawSpend.complete_eval, Functor.map_map]
  apply congrArg (fun result : Value → Value × Bool => result <$>
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client)
  funext value
  have checked := (congrArg Prod.fst (RawCheckedMetadata.complete_eval large tables (pool value) first pub pubFits
    (raw value) (index value) coins)).trans
    (RawCheckedMetadata.acceptance_preserved large tables (pool value) supported pub pubFits (raw value) (index value) coins)
  exact congrArg (fun accepted : Bool => (value, accepted)) checked

/-- Sampling the original byte oracle preserves the same joint result. -/
theorem observed_value (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : RawTableReduction.Observation bound (DynamicRawSpend.Outcome bound raw index coins) =>
      (result.1.1, result.1.2.1)) <$>
      PrivateRawReduction.original (DynamicRawSpend.complete large terminal pool first pub pubFits coins raw index client) =
      (do let source ← $ᵗ (Input bound → Middle)
          (fun value => (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
            (pool value) first pub (raw value) (index value) coins)) <$>
              simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) client) := by
  have erased := congrArg (Functor.map (fun result : DynamicRawSpend.Outcome bound raw index coins => (result.1, result.2.1)))
    (PrivateRawSpend.original_return (DynamicRawSpend.complete large terminal pool first pub pubFits coins raw index client))
  simp only [Functor.map_map, map_bind] at erased
  rw [erased]
  apply bind_congr
  intro source
  exact dynamic_value large (source, terminal) pool supported pub pubFits coins raw index client

variable (large : 4000000 ≤ bound) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : GuardedSigning.Setup → (Input bound → Terminal) → List Middle →
      OracleComp (unifSpec + byteSpec bound) Value)

/-- The original experiment retains the private/public client's actual
returned value. The qualification will only inspect that value. -/
noncomputable def original (setups : ProbComp GuardedSigning.Setup) : ProbComp (Value × Bool) := do
  let setup ← setups
  let terminal ← $ᵗ (Input bound → Terminal)
  let source ← $ᵗ (Input bound → Middle)
  let roots := (List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise i).val).map source
  let value ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (continuation setup terminal roots)
  pure (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
    (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references setup.cells setup.noise))
    first pub (raw value) (index value) coins)

include supported in
theorem cell_value (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    (fun result : GeneratedSecurityPrefix.Observation bound raw index coins => (result.1.1.2, result.1.2.1)) <$>
      originalCell large first pub pubFits coins raw index continuation setup terminal =
      (do let source ← $ᵗ (Input bound → Middle)
          let roots := (List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise i).val).map source
          (fun value => (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
            (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references setup.cells setup.noise))
            first pub (raw value) (index value) coins)) <$>
              simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (continuation setup terminal roots)) := by
  have full := observed_value large terminal (GeneratedRawReduction.publicPool terminal) supported pub pubFits coins
    (fun value : List Middle × Value => raw value.2) (fun value => index value.2)
    (GeneratedRawReduction.client (by omega) setup.cells setup.noise (continuation setup terminal))
  have projected := congrArg (Functor.map (fun result : (List Middle × Value) × Bool => (result.1.2, result.2))) full
  simp only [Functor.map_map, map_bind] at projected
  unfold originalCell
  rw [projected]
  apply bind_congr
  intro source
  rw [GeneratedRawReduction.client_eval, Functor.map_map]
  simp only [GeneratedRawReduction.publicPool, GeneratedRawReduction.source_pool]

include supported in
theorem value_law (setups : ProbComp GuardedSigning.Setup) :
    (do let setup ← setups
        let terminal ← $ᵗ (Input bound → Terminal)
        let result ← originalCell large first pub pubFits coins raw index continuation setup terminal
        pure (result.1.1.2, result.1.2.1)) =
      original large (first := first) pub coins raw index continuation setups := by
  unfold original
  apply bind_congr
  intro setup
  apply bind_congr
  intro terminal
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc] using
    cell_value large supported pub pubFits coins raw index continuation setup terminal

include supported in
/-- Setup and raw-query charges apply to acceptance together with any
pure caller qualification; no qualification is dropped during transport. -/
theorem guarded_bound (setups : ProbComp GuardedSigning.Setup) (queries : Nat)
    (bounded : ∀ setup terminal roots,
      IsQueryBoundP (continuation setup terminal roots) (fun query => query.isRight) queries)
    (qualifies : Value → Prop) :
    Pr{let result ← original large (first := first) pub coins raw index continuation setups}[
      result.2 = true ∧ qualifies result.1] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← afterSetup large first pub pubFits coins raw index continuation state}[
        GeneratedSetupCharge.Good (by omega) state ∧ (result.1.1.2.1 = true ∧ qualifies result.1.1.1.2) ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068) := by
  rw [← value_law large supported pub pubFits coins raw index continuation setups]
  simpa only [prEvent_norm] using GeneratedSecurityPrefix.guarded_bound large first pub pubFits coins raw index continuation
    setups queries bounded (fun _ _ result => result.1.2.1 = true ∧ qualifies result.1.1.2)

end PQSBImprove.Security.GeneratedQualifiedAcceptance
