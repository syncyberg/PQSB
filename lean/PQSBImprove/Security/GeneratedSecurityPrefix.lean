/- Setup and raw-query exceptions in the same original generated-key byte
experiment. No distribution is conditioned on the generated public pool.
The useful branch retains the actual setup tables, raw result, byte log and
good cache for subsequent signing and accepted-spend transfer. -/
import PQSBImprove.Security.GeneratedRawReduction
import PQSBImprove.Security.GeneratedSetupCharge

set_option maxRecDepth 4096

namespace PQSBImprove.Security.GeneratedSecurityPrefix
open OracleComp OracleSpec Selection Segwit Transaction Generator
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open Introspection.Malleable.CommitReveal
open scoped ENNReal

variable {bound : Nat} {Value : Type}

noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

abbrev Outcome (bound : Nat) (raw : Value → Bytes) (index : Value → Nat) (coins : UtxoSet) :=
  DynamicRawSpend.Outcome bound (fun value : List Middle × Value => raw value.2) (fun value => index value.2) coins

abbrev Observation (bound : Nat) (raw : Value → Bytes) (index : Value → Nat) (coins : UtxoSet) :=
  RawTableReduction.Observation bound (Outcome bound raw index coins)

variable (large : 4000000 ≤ bound) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : GuardedSigning.Setup → (Input bound → Terminal) → List Middle →
      OracleComp (unifSpec + byteSpec bound) Value)

noncomputable def originalCell (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    ProbComp (Observation bound raw index coins) :=
  PrivateRawReduction.original (DynamicRawSpend.complete large terminal (GeneratedRawReduction.publicPool terminal)
    first pub pubFits coins (fun value => raw value.2) (fun value => index value.2)
    (GeneratedRawReduction.client (by omega) setup.cells setup.noise (continuation setup terminal)))

/-- The original private trees still contain the literal setup loader and
actual dynamic suffix; the table sampler order alone is changed. -/
noncomputable def afterSetup (state : GeneratedSetupCharge.State bound) :
    ProbComp (Observation bound raw index coins × Cache (Outside32 bound) Middle) := do
  let tree ← PrivateQueryBound.trees
    (GeneratedRawReduction.client (by omega : 60 ≤ bound) state.1.cells state.1.noise (continuation state.1 state.2.2))
  let beta ← $ᵗ (Middle → Middle)
  let flat ← $ᵗ (Outside32 bound → Middle)
  pure (BytePrivateCompletion.observe (BytePrivateCompletion.byteStep (by omega) state.2.1 beta flat)
    (RawAcceptedPrefix.complete large state.2.2
      (GeneratedPool.pool (by omega) state.1.cells state.1.noise state.2.1 (GeneratedRecovered.terminalBytes state.2.2))
      first pub pubFits coins (fun value : List Middle × Value => ⟨raw value.2, index value.2⟩) tree) (empty _ _))

theorem cell_law (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    GeneratedRawReduction.independent large terminal setup.cells setup.noise first pub pubFits coins raw index
      (continuation setup terminal) =ᵈ
      (do let alpha ← $ᵗ (Outside32 bound → Middle)
          afterSetup large first pub pubFits coins raw index continuation (setup, alpha, terminal)) := by
  unfold GeneratedRawReduction.independent afterSetup
  exact EvalDistEq.bind_bind_swap _ _ _

theorem setup_law (setup : GuardedSigning.Setup) :
    (do let terminal ← $ᵗ (Input bound → Terminal)
        let result ← GeneratedRawReduction.independent large terminal setup.cells setup.noise
          first pub pubFits coins raw index (continuation setup terminal)
        pure (terminal, result)) =ᵈ
      (do let alpha ← $ᵗ (Outside32 bound → Middle)
          let terminal ← $ᵗ (Input bound → Terminal)
          let result ← afterSetup large first pub pubFits coins raw index continuation (setup, alpha, terminal)
          pure (terminal, result)) := by
  refine (EvalDistEq.bind_right _ (fun terminal =>
    (cell_law large first pub pubFits coins raw index continuation setup terminal).bind_left
      (fun result => pure (terminal, result)))).trans ?_
  simp only [bind_assoc]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Original exceptions are averaged once over setup and the terminal
oracle. The returned history and simulator failure are from that same run. -/
theorem causal_bound (setups : ProbComp GuardedSigning.Setup) (queries : Nat)
    (bounded : ∀ setup terminal roots,
      IsQueryBoundP (continuation setup terminal roots) (fun query => query.isRight) queries)
    (event : GuardedSigning.Setup → (Input bound → Terminal) → Observation bound raw index coins → Prop) :
    Pr{let setup ← setups; let terminal ← $ᵗ (Input bound → Terminal)
       let result ← originalCell large first pub pubFits coins raw index continuation setup terminal}[event setup terminal result] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← afterSetup large first pub pubFits coins raw index continuation state}[
        event state.1 state.2.2 result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
      RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068) := by
  let initial := do
    let setup ← setups
    let terminal ← $ᵗ (Input bound → Terminal)
    pure (setup, terminal)
  let left := fun pair : GuardedSigning.Setup × (Input bound → Terminal) =>
    (fun result => (pair, result)) <$> originalCell large first pub pubFits coins raw index continuation pair.1 pair.2
  let right := fun pair : GuardedSigning.Setup × (Input bound → Terminal) =>
    (fun result => (pair, result)) <$> GeneratedRawReduction.independent large pair.2 pair.1.cells pair.1.noise
      first pub pubFits coins raw index (continuation pair.1 pair.2)
  have average := PrivateRawReduction.average initial left right
    (fun observed => event observed.1.1 observed.1.2 observed.2)
    (fun observed => event observed.1.1 observed.1.2 observed.2.1 ∧
      ¬ CausalBadBound.Bad observed.2.1.2 ∧ observed.2.2.failed = false)
    (RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068))
    (fun pair _ => by
      simpa only [left, right, prEvent_norm, originalCell, add_assoc] using
        GeneratedRawReduction.causal_bound large pair.2 pair.1.cells pair.1.noise first pub pubFits coins raw index
          (continuation pair.1 pair.2) queries (bounded pair.1 pair.2) (event pair.1 pair.2))
  have law := EvalDistEq.bind_right setups (fun setup =>
    (setup_law large first pub pubFits coins raw index continuation setup).map (fun observed => (setup, observed)))
  have events := law.prEvent_eq (fun observed => event observed.1 observed.2.1 observed.2.2.1 ∧
    ¬ CausalBadBound.Bad observed.2.2.1.2 ∧ observed.2.2.2.failed = false)
  simp only [prEvent_norm] at events
  simp only [initial, left, right, prEvent_norm] at average
  rw [events] at average
  simpa only [GeneratedSetupCharge.experiment, prEvent_norm, add_assoc] using average

/-- The remaining branch has actual output, causal/collision safety, a good
cache, and an injective generated pool. Every additive charge is derived;
no later accepted-spend security inequality is supplied as a premise. -/
theorem guarded_bound (setups : ProbComp GuardedSigning.Setup) (queries : Nat)
    (bounded : ∀ setup terminal roots,
      IsQueryBoundP (continuation setup terminal roots) (fun query => query.isRight) queries)
    (event : GuardedSigning.Setup → (Input bound → Terminal) → Observation bound raw index coins → Prop) :
    Pr{let setup ← setups; let terminal ← $ᵗ (Input bound → Terminal)
       let result ← originalCell large first pub pubFits coins raw index continuation setup terminal}[event setup terminal result] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← afterSetup large first pub pubFits coins raw index continuation state}[
        GeneratedSetupCharge.Good (by omega) state ∧ event state.1 state.2.2 result.1 ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068) := by
  have rawBound := causal_bound large first pub pubFits coins raw index continuation setups queries bounded event
  have setupBound := GeneratedSetupCharge.continuation_charge (by omega : 520 ≤ bound) setups
    (afterSetup large first pub pubFits coins raw index continuation)
    (fun state result => event state.1 state.2.2 result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false)
  exact rawBound.trans (add_le_add (add_le_add setupBound le_rfl) le_rfl)

end PQSBImprove.Security.GeneratedSecurityPrefix
