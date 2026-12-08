/- The generated source predicate is the actual checked assignment search
with its ordered eleven honest replies. On a noncolliding generated setup it
equals the literal source construction at the alpha/RIPEMD honest view. The
actual complete root-loader execution supplies the physical-oracle agreement;
no agreement at unqueried SHA inputs is assumed.

The CLI shape is used only for the honest one-input/one-output component
preread. Forged contexts remain unrestricted. Terminal-collision setup failure
is an explicit separate event, never a conditioned setup distribution. -/
import PQSBImprove.Security.SourceExecution
import PQSBImprove.Security.HonestOracleLocality
import PQSBImprove.Security.GeneratedRecovered
import PQSBImprove.Security.WholeSigningSimulation

namespace PQSBImprove.Security.GeneratedSourceExecution
open OracleComp OracleSpec Introspection.Script Introspection.Malleable
open Selection Segwit Sighash CanonicalFields TypedHashChain ByteDoubleHash ByteOracleDomains
open Generator SigningWordFibers ConstructionRequests
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {bound : Nat}

def restrictedTables (enough : 520 ≤ bound) (tables : FullTables bound) : Tables :=
  (fun item => tables.1 (widen enough item), fun item => tables.2 (widen enough item))

theorem restrict_eq (enough : 520 ≤ bound) (tables : FullTables bound) :
    FullSourceSimulation.restrict enough (liftFull tables) = liftTable (restrictedTables enough tables) := by
  funext query
  cases query <;> rfl

theorem terminalBytes_input (terminal : Input bound → Terminal) (input : Input bound) :
    GeneratedRecovered.terminalBytes terminal (bytes input) = terminal input := by
  rw [GeneratedRecovered.terminalBytes, dite_eq_left (bytes_bound input)]
  apply congrArg terminal
  exact bytes_injective bound (bytes_ofBytes _ _)

variable (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)

def pool : Bytecode.CommitmentPool :=
  GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)

def oracle : UpstreamTable :=
  liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))

def key : Key := HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets

/-- This is the source checkedAttempt, preserving assignment order/signs
and actual root/tag replies, with no arbitrary guard representation choice. -/
def attempt (words : WordBlock) : Option GeneralPayload.Payload :=
  (NonceSearch.checkedAttempt cells offsets (SourceSimulation.lengths level) words).map
    (fun output => GeneralPayload.embed (honestPayload secrets
      (oracle enough alpha terminal) (key enough alpha terminal cells offsets)
      (GuardedSigning.assignmentOfList output)))

theorem guard_iff :
    GuardedSigning.Guard (oracle enough alpha terminal) (key enough alpha terminal cells offsets) ↔
      Function.Injective (pool enough alpha terminal cells offsets) := by
  constructor
  · intro guarded left right same
    exact guarded.distinct (congrArg embedTerminal same)
  · exact HonestOracleLocality.generated_guard enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets

/-- The exact source predicate discharges SourceExecution's equality field.
Only the separately charged terminal-collision exclusion is needed. -/
theorem attempt_eq_search
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (distinct : Function.Injective (pool enough alpha terminal cells offsets)) :
    attempt enough secrets level alpha terminal cells offsets =
      (SourceSimulation.construction secrets level checker).search
        (oracle enough alpha terminal) (key enough alpha terminal cells offsets) := by
  funext words
  change _ = (GuardedSigning.search secrets (SourceSimulation.lengths level)
    (oracle enough alpha terminal) (key enough alpha terminal cells offsets) words).map GeneralPayload.embed
  rw [GuardedSigning.search_on_guard secrets _ (SourceSimulation.lengths_bounded level) _ _
    ((guard_iff enough alpha terminal cells offsets).mpr distinct) ⟨cells, offsets⟩
    (HonestOracleLocality.represented enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets)]
  simp only [attempt, GuardedSigning.sourcePayload, Option.map_map, Function.comp_def]

/-- The actual generated root prefix, followed by any adaptive continuation,
supplies the entire honest-view agreement for the recovered physical table. -/
theorem recovered_agreement {Result : Type}
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation))
      (LazyDoubleHash.empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (LazyDoubleHash.empty _ _)
    let physical := FullSourceSimulation.restrict enough
      (liftFull (CompletionExecution.byteSource (by omega) result.2, terminal))
    HonestOracleLocality.SameRoots physical (oracle enough alpha terminal) (key enough alpha terminal cells offsets) ∧
      HashChain.commit physical (key enough alpha terminal cells offsets).1 =
        HashChain.commit (oracle enough alpha terminal) (key enough alpha terminal cells offsets).1 := by
  dsimp only
  rw [restrict_eq]
  apply HonestOracleLocality.generated_agreement enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
  · intro index
    have root := GeneratedRecovered.recovered_roots (by omega : 60 ≤ bound) cells offsets alpha beta flat continuation good index
    have inputEq : widen enough (HonestOracleLocality.roots cells offsets index) =
        (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val := bytes_injective bound rfl
    simpa only [restrictedTables, inputEq] using root
  · intro index
    change terminal (widen enough (embedMiddle (GeneratedPool.tags (by omega) cells offsets alpha index))) =
      GeneratedRecovered.terminalBytes terminal
        (List.ofFn (GeneratedPool.tags (by omega) cells offsets alpha index))
    exact (terminalBytes_input terminal (widen enough (embedMiddle
      (GeneratedPool.tags (by omega) cells offsets alpha index)))).symm

/-- This identity includes off-guard behavior and never fixes the complete
physical SHA table when substituting the honest source predicate. -/
theorem recovered_search {Result : Type}
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation))
      (LazyDoubleHash.empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (LazyDoubleHash.empty _ _)
    let physical := FullSourceSimulation.restrict enough
      (liftFull (CompletionExecution.byteSource (by omega) result.2, terminal))
    (SourceSimulation.construction secrets level checker).search physical (key enough alpha terminal cells offsets) =
      (SourceSimulation.construction secrets level checker).search
        (oracle enough alpha terminal) (key enough alpha terminal cells offsets) := by
  have agreement := recovered_agreement enough alpha terminal cells offsets continuation beta flat good
  dsimp only at agreement ⊢
  funext words
  exact HonestOracleLocality.source_search_eq secrets level checker _ _ _ agreement.1 agreement.2 words

/-- The actual key built by committing those same generated roots is the
honest-view key. Public-key correspondence is derived, not supplied. -/
theorem recovered_key {Result : Type}
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation))
      (LazyDoubleHash.empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (LazyDoubleHash.empty _ _)
    let physical := FullSourceSimulation.restrict enough
      (liftFull (CompletionExecution.byteSource (by omega) result.2, terminal))
    (HonestOracleLocality.roots cells offsets,
      HashChain.commit physical (HonestOracleLocality.roots cells offsets)) = key enough alpha terminal cells offsets := by
  dsimp only
  apply Prod.ext
  · rfl
  · exact (recovered_agreement enough alpha terminal cells offsets continuation beta flat good).2.trans
      (HonestOracleLocality.view_commit enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets)

/-- The ungated actual checkedAttempt payload uses the same eleven replies
as the fixed honest view, including all ordered opening/tag values. -/
theorem recovered_attempt {Result : Type}
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation))
      (LazyDoubleHash.empty _ _)).2.failed = false) (words : WordBlock) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (LazyDoubleHash.empty _ _)
    let physical := FullSourceSimulation.restrict enough
      (liftFull (CompletionExecution.byteSource (by omega) result.2, terminal))
    (GuardedSigning.sourcePayload secrets physical (key enough alpha terminal cells offsets)
      ⟨cells, offsets⟩ (SourceSimulation.lengths level) words).map GeneralPayload.embed =
        attempt enough secrets level alpha terminal cells offsets words := by
  have agreement := (recovered_agreement enough alpha terminal cells offsets continuation beta flat good).1
  dsimp only at agreement ⊢
  simp only [GuardedSigning.sourcePayload, attempt, Option.map_map]
  apply congrArg (fun encode => (NonceSearch.checkedAttempt cells offsets (SourceSimulation.lengths level) words).map encode)
  funext output
  exact congrArg GeneralPayload.embed (HonestOracleLocality.payload_eq secrets _ _ _ agreement _)

section Builder

structure Builder (context : Context) where
  input : Sighash.Input
  output : Sighash.Output
  single : context.tx.inputs = [input]
  oneOutput : context.tx.outputs = [output]
  scriptBound : output.script.length ≤ 42

include enough in
theorem componentFits (context : Context) (builder : Builder context) : FullChallengeProgram.ComponentFits bound context := by
  have small := SourceComponentLocality.builder_components context builder.input builder.output
    builder.single builder.oneOutput builder.scriptBound
  exact ⟨small.prevouts.trans (by omega), small.sequences.trans (by omega), small.outputs.trans (by omega)⟩

theorem preread_bound (context : Context) (builder : Builder context) :
    IsTotalQueryBound (SourceComponentLocality.preread enough context (componentFits enough context builder)) 4 :=
  SourceComponentLocality.preread_bound enough context _

end Builder

section Execution
variable {Before After : Type} {count : Nat}
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (pub : Bytes) (fits : blockBound (pool enough alpha terminal cells offsets) (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound (pool enough alpha terminal cells offsets) (55 + level.val) pub fits →
      Curve.DigestSampling.Word)

include enough builders in
theorem components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before) :=
  fun before => componentFits enough (contexts before) (builders before)

noncomputable def preStrategy := SourceSigningPrephase.preStrategy enough
  (pool enough alpha terminal cells offsets) (55 + level.val) pub fits alpha beta outside terminal
  contexts (components enough contexts builders) pre

noncomputable def indices := SourceSigningPrephase.indices enough
  (pool enough alpha terminal cells offsets) (55 + level.val) pub fits outside contexts
  (DeterministicSchedule.productionSchedule scheduleBound)

noncomputable def postStrategy := SourceExecution.postStrategy enough
  (pool enough alpha terminal cells offsets) (55 + level.val) pub fits contexts
  (DeterministicSchedule.productionSchedule scheduleBound) post alpha beta outside terminal

theorem indices_injective (before : SourceSigningPrephase.Return bound Before) :
    Function.Injective (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside before) :=
  SourceSigningPrephase.indices_injective enough _ _ _ _ outside contexts _
    (DeterministicSchedule.productionSchedule_injective scheduleBound) before

theorem preStrategy_bound (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside).Within
      (fun _ _ => True) (queries + 4) :=
  SourceSigningPrephase.preStrategy_bound enough _ _ _ _ alpha beta outside terminal
    contexts (components enough contexts builders) pre queries bounded

theorem postStrategy_bound (queries : Nat)
    (bounded : ∀ before released, IsTotalQueryBound (post before released) queries)
    (before : SourceSigningPrephase.Return bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :
    (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside before released).Within
      (fun _ _ => True) queries :=
  SourceExecution.postStrategy_bound enough _ _ _ _ contexts _ post alpha beta outside terminal queries bounded before released

noncomputable def physical (answers : AdaptiveBlocks.Answers Fields) :=
  SourceExecution.physicalView enough (pool enough alpha terminal cells offsets) (55 + level.val) pub fits
    contexts (components enough contexts builders) pre (attempt enough secrets level alpha terminal cells offsets)
    (DeterministicSchedule.productionSchedule scheduleBound) post alpha beta outside terminal answers

noncomputable def Good (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  (PrefixCounting.observation alpha beta (PrefixCounting.flat bound
    (pool enough alpha terminal cells offsets) (55 + level.val) pub fits outside answers)
    (SourceExecution.compileTyped enough terminal (SourceExecution.client enough
      (pool enough alpha terminal cells offsets) (55 + level.val) pub fits contexts (components enough contexts builders) pre
      (attempt enough secrets level alpha terminal cells offsets) (DeterministicSchedule.productionSchedule scheduleBound) post))
    (LazyDoubleHash.empty _ _)).2.failed = false

/-- The generated setup supplies the predicate identity; no search-equality
premise remains at this actual source execution interface. -/
theorem actual_eq (distinct : Function.Injective (pool enough alpha terminal cells offsets))
    (answers : AdaptiveBlocks.Answers Fields)
    (good : Good enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers)
    (event : SourceExecution.View bound count Before After GeneralPayload.Payload → Prop) :
    SigningGame.actual (SourceSimulation.construction secrets level checker)
      (oracle enough alpha terminal) (key enough alpha terminal cells offsets)
      (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
      (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
      (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
      (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1)) answers =
      event (physical enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers) :=
  SourceExecution.actual_eq enough _ _ _ _ contexts (components enough contexts builders) pre
    (attempt enough secrets level alpha terminal cells offsets) _ post alpha beta outside terminal answers
    (SourceSimulation.construction secrets level checker) (oracle enough alpha terminal) (key enough alpha terminal cells offsets)
    (attempt_eq_search enough secrets level alpha terminal cells offsets checker distinct) good event

/-- The concrete generated scan, CLI preread and production nonce prefix
feed the complete signing comparison. The original good-run event is
restricted without renormalizing the table distribution; both source
exhaustion and setup-collision accounting remain explicit. -/
theorem source_bound (distinct : Function.Injective (pool enough alpha terminal cells offsets))
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before released, IsTotalQueryBound (post before released) postQueries)
    (event : SourceExecution.View bound count Before After GeneralPayload.Payload → Prop) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      Good enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers ∧
        event (physical enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers)] ≤
      SigningSimulation.factor * prEvent (IndexedOfferedSimulation.offered secrets level checker
        (oracle enough alpha terminal) (key enough alpha terminal cells offsets)
        (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
        (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
        (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
        (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1))) +
      prEvent (WholeSigningSimulation.idle (oracle enough alpha terminal)
        (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
        (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
        (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1))) +
      (2 * ((preQueries + 4 : Nat) : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  refine (prEvent_mono _ _ _ ?_).trans
    (WholeSigningSimulation.source_bound secrets level checker (oracle enough alpha terminal)
      (key enough alpha terminal cells offsets)
      (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
      (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
      (indices_injective enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
      (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
      (preQueries + 4) postQueries
      (preStrategy_bound enough level alpha terminal cells offsets pub fits contexts builders pre beta outside preQueries preBound)
      (postStrategy_bound enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside postQueries postBound)
      (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1)))
  rintro answers ⟨good, accepted⟩
  rw [actual_eq enough secrets level alpha terminal cells offsets checker pub fits contexts builders pre
    scheduleBound post beta outside distinct answers good event]
  exact accepted

end Execution
end PQSBImprove.Security.GeneratedSourceExecution
