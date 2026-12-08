/- Instantiate setup/raw-query accounting with the actual generated script
verifier, spending bytes, selected input and UTXO context. Acceptance is not
an abstract security-event premise. The raw verifier and completion expose
the same Boolean while retaining the useful checked report for later proofs. -/
import PQSBImprove.Security.GeneratedSecurityPrefix

namespace PQSBImprove.Security.GeneratedAcceptanceCharge
open OracleComp OracleSpec Selection Segwit Transaction Generator
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open GeneratedSecurityPrefix
open scoped ENNReal

variable {bound : Nat} {Value : Type}
    (large : 4000000 ≤ bound) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : GuardedSigning.Setup → (Input bound → Terminal) → List Middle →
      OracleComp (unifSpec + byteSpec bound) Value)

/-- The original generated public pool is computed by the same SHA table
that verifies the actual spending transaction. All private coins remain. -/
noncomputable def original (setups : ProbComp GuardedSigning.Setup) : ProbComp Bool := do
  let setup ← setups
  let terminal ← $ᵗ (Input bound → Terminal)
  let source ← $ᵗ (Input bound → Middle)
  let roots := (List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise i).val).map source
  let value ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (continuation setup terminal roots)
  pure (OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
    (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references setup.cells setup.noise))
    first pub (raw value) (index value) coins)

include supported in
theorem acceptance_law (setups : ProbComp GuardedSigning.Setup) :
    (do let setup ← setups
        let terminal ← $ᵗ (Input bound → Terminal)
        let result ← originalCell large first pub pubFits coins raw index continuation setup terminal
        pure result.1.2.1) = original large (first := first) pub coins raw index continuation setups := by
  unfold original
  apply bind_congr
  intro setup
  apply bind_congr
  intro terminal
  simpa only [originalCell, map_eq_bind_pure_comp, Function.comp_def, bind_assoc] using
    GeneratedRawReduction.original_acceptance large setup.cells setup.noise terminal supported pub pubFits coins raw index
      (continuation setup terminal)

include supported in
/-- Setup, actual accepted output, causal safety and simulator safety are
in one branch of the same experiment. The residual accepted branch, not
assumed secure here, is the input to the signing and counting composition. -/
theorem guarded_bound (setups : ProbComp GuardedSigning.Setup) (queries : Nat)
    (bounded : ∀ setup terminal roots,
      IsQueryBoundP (continuation setup terminal roots) (fun query => query.isRight) queries) :
    Pr{let accepted ← original large (first := first) pub coins raw index continuation setups}[accepted = true] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← afterSetup large first pub pubFits coins raw index continuation state}[
        GeneratedSetupCharge.Good (by omega) state ∧ result.1.1.2.1 = true ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068) := by
  rw [← acceptance_law large supported pub pubFits coins raw index continuation setups]
  simpa only [prEvent_norm] using GeneratedSecurityPrefix.guarded_bound large first pub pubFits coins raw index continuation
    setups queries bounded (fun _ _ result => result.1.2.1 = true)

end PQSBImprove.Security.GeneratedAcceptanceCharge
