/- Honest disclosure is retained under the source reconstructed from the
actual good restored post cache. The generated113-root prefix supplies the
root agreement. The same supported public offer retains its ordered payload,
full challenge and eleven-request transcript; idle retains the empty record.
No global physical-oracle equality or transcript-honesty premise is assumed. -/
import PQSBImprove.Security.RestoredGeneratedSource
import PQSBImprove.Security.OfferedDisclosure
import PQSBImprove.Security.PublicOfferedWitness

set_option maxRecDepth 4096

noncomputable section
namespace PQSBImprove.Security.RecoveredOfferedRequests
open OracleComp OracleSpec Introspection.Malleable
open Selection Segwit Transaction Generator TypedHashChain ByteOracleDomains ByteDoubleHash
open ConstructionRequests SigningWordFibers LazyDoubleHash

variable {bound : Nat} {Nonce Before After : Type}

/-- Empty requests are honest for every source and disclose no indices. -/
theorem idle (tables : Tables) (roots : Fin 113 → Item) :
    DerivableIndices.PriorRequests tables roots ∅ ∅ (Requests.empty : WitnessBaseReduction.Transcript) := by
  constructor
  · intro position entry value present
    cases present
  · intro position entry value present
    cases present

/-- The actual idle decoder has no signing requests. Its returned output
therefore carries exactly the empty, honest transcript under any source. -/
theorem idle_public (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (client : WitnessBaseReduction.Program bound) :
    ∃ selections values,
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
        (PublicOfferedWitness.finish (PublicOfferedWitness.idle client)) Requests.empty =
        some (selections, values, Requests.empty) ∧
      DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms tables)) key.1 ∅ ∅
        (Requests.empty : WitnessBaseReduction.Transcript) := by
  rw [PublicOfferedWitness.finish_run]
  exact ⟨_, _, rfl, idle _ _⟩

/-- All disclosed indices, values and first-plan facts refer to the very
same full payload. The sets depend on the offered assignment alone. -/
def Facts (tables : Tables) (roots : Fin 113 → Item) (payload : GeneralPayload.Payload) : Prop :=
  DerivableIndices.PriorRequests tables roots (CurveForgerBound.openingSet payload)
    (CurveForgerBound.tagSet payload) payload.full ∧
  (CurveForgerBound.openingSet payload).card = 8 ∧
  (CurveForgerBound.tagSet payload).card = 3 ∧
  Disjoint (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) ∧
  PQSB.tagArrangementCount 113 (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) = 1

/-- Source-local transport is proved before substituting the large actual
cache expression. The premise names only the actual113 generated root cells. -/
theorem source_prior (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (same : ∀ index, source (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices) :
    let key := HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
    let honest := liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
    let payload := GeneralPayload.embed (honestPayload secrets honest key assignment)
    Facts (OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal)))
      (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  have roots := (RestoredGeneratedSource.source_agreement (by omega : 60 ≤ bound) enough cells offsets alpha
    source same terminal).1
  have prior := OfferedDisclosure.origin_prior secrets
    (OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal)))
    (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) assignment supported
  dsimp only at prior ⊢
  rw [HonestOracleLocality.payload_eq secrets _ _ _ roots assignment] at prior
  exact prior

/-- The public commitment pool is computed by the same recovered SHA and
original terminal table used for witness authentication. -/
theorem source_pool (enough : 520 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (same : ∀ index, source (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index) :
    referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references cells offsets) =
      GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) := by
  rw [GeneratedRecovered.algorithms_eq]
  exact RestoredGeneratedSource.source_pool (by omega : 60 ≤ bound) cells offsets alpha source same _

/-- The actual supported request tree produces this same honest-view
payload and transcript under the recovered physical source. -/
theorem source_release (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (same : ∀ index, source (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index)
    (schedule : List Nonce) (nonce : Nonce) (tree : OfferedDisclosure.FullTree bound)
    (present : some (nonce, tree) ∈ support (FullSourceSimulation.offered enough level schedule
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets).2)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        let key := HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
        let honest := liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
        let payload := GeneralPayload.embed (honestPayload secrets honest key assignment)
        tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal)) key Requests.empty =
          some ((payload, family (DisclosedFibers.roots payload.values)), payload.full) ∧
        Facts (OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal)))
          (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  have roots := (RestoredGeneratedSource.source_agreement (by omega : 60 ≤ bound) enough cells offsets alpha
    source same terminal).1
  have restricted : HonestOracleLocality.SameRoots (FullSourceSimulation.restrict enough (liftFull (source, terminal)))
      (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) := by
    rw [WitnessBaseReduction.restricted_algorithms]
    exact roots
  obtain ⟨assignment, supported, family, actual⟩ := OfferedDisclosure.offered_view_release enough secrets level
    (fun _ _ _ => true) (liftFull (source, terminal))
    (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
    _ restricted schedule nonce tree present
  refine ⟨assignment, supported, family, ?_, source_prior enough secrets cells offsets alpha source terminal same assignment supported⟩
  rw [PublicOfferedWitness.offered_run_same enough secrets level (fun _ _ _ => true)]
  exact actual

/-- The source simulator's actual request record is identical in the
honest view and the reconstructed source, including the complete challenge. -/
theorem source_tree (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (same : ∀ index, source (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index)
    (tree : FixedScheduleSimulation.RequestTree)
    (present : tree ∈ support (SourceSimulation.simulator level
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets).2)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        let key := HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
        let honest := liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
        let physical := OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal))
        let payload := GeneralPayload.embed (honestPayload secrets honest key assignment)
        let result := some ((payload, family (DisclosedFibers.roots payload.values)), payload.full)
        tree.run (base secrets) honest key Requests.empty = result ∧
        tree.run (base secrets) (liftTable physical) key Requests.empty = result ∧
        Facts physical (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  obtain ⟨assignment, supported, family, origin⟩ := OfferedDisclosure.source_origin level _ tree present
  have roots := (RestoredGeneratedSource.source_agreement (by omega : 60 ≤ bound) enough cells offsets alpha
    source same terminal).1
  have actual : tree.run (base secrets)
      (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) Requests.empty =
      some ((GeneralPayload.embed (honestPayload secrets
        (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
        (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) assignment),
        family (DisclosedFibers.roots (honestPayload secrets
          (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
          (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) assignment).values)),
        (GeneralPayload.embed (honestPayload secrets
          (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
          (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) assignment)).full) := by
    rw [origin, GeneralPayload.mapTree_run, DisclosedFibers.requestTree_run]
    rfl
  refine ⟨assignment, supported, family, actual, ?_, source_prior enough secrets cells offsets alpha source terminal same assignment supported⟩
  rw [HonestOracleLocality.request_run_eq (base secrets) _ _ _
    (HonestOracleLocality.sign_eq secrets _ _ _ roots) tree (SourceSimulation.simulator_within level _ tree present)]
  exact actual

section Restored
variable (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)

/-- This is the actual restored-post run, after the literal generated root
loader and arbitrary reply-dependent original continuation. -/
def actual := PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
  (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture
    (PrefixCounting.observation alpha oldBeta oldFlat (compile bound (by omega)
      (GeneratedRecovered.client (by omega : 60 ≤ bound) cells offsets before)) (empty _ _)).2))

theorem actual_roots (good : (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2.failed = false) :
    ∀ index, CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2
        (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets index).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index :=
  RestoredGeneratedSource.recovered_root (by omega : 60 ≤ bound) cells offsets before alpha oldBeta oldFlat beta flat post good

/-- No pool-equality premise remains: actual generated-root receipts fix
all commitments in the final recovered source. -/
theorem actual_pool (good : (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2.failed = false)
    (terminal : Input bound → Terminal) :
    referencePool (OraclePrimitives.algorithms
      (CompletionExecution.byteSource (by omega : 32 ≤ bound)
        (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2, terminal)).scriptHash
      (ReferenceKeys.references cells offsets) =
      GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) :=
  source_pool enough cells offsets alpha _ terminal
    (actual_roots enough cells offsets before alpha oldBeta oldFlat beta flat post good)

/-- Fix the actual public offered choice. Its source-view release has a
literal honest prior record for the final restored source, with the same
ordered values, full word and 8/3 first-plan disclosure sets. -/
theorem actual_choice (good : (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2.failed = false)
    (terminal : Input bound → Terminal) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (schedule : List Nonce) (nonce : Nonce) (tree : FixedScheduleSimulation.RequestTree)
    (present : some (nonce, tree) ∈ support (FixedScheduleSimulation.simulator level schedule
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets).2)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        let key := HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
        let honest := liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
        let physical := OracleDisclosure.tables (OraclePrimitives.algorithms
          (CompletionExecution.byteSource (by omega : 32 ≤ bound)
            (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2, terminal))
        let payload := GeneralPayload.embed (honestPayload secrets honest key assignment)
        let result := some ((payload, family (DisclosedFibers.roots payload.values)), payload.full)
        tree.run (base secrets) honest key Requests.empty = result ∧
        tree.run (base secrets) (liftTable physical) key Requests.empty = result ∧
        Facts physical (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  have member := GeometricRequests.offered_tree_support _ _ schedule nonce tree present
  exact source_tree enough secrets level cells offsets alpha _ terminal
    (actual_roots enough cells offsets before alpha oldBeta oldFlat beta flat post good) tree member

/-- A caller can use the actual released payload directly. Its honesty and
pool agreement follow from this observed run, not an existential replacement
payload or a supplied semantic transcript relation. -/
theorem actual_disclosure (good : (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2.failed = false)
    (terminal : Input bound → Terminal) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (schedule : List Nonce) (nonce : Nonce) (tree : FixedScheduleSimulation.RequestTree)
    (present : some (nonce, tree) ∈ support (FixedScheduleSimulation.simulator level schedule
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets).2))
    (payload : GeneralPayload.Payload) (word : WordBlock)
    (returned : (SourceSimulation.construction secrets level checker).simOut
      (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) tree = some (payload, word)) :
    let tables := OraclePrimitives.algorithms
      (CompletionExecution.byteSource (by omega : 32 ≤ bound)
        (actual enough cells offsets before alpha oldBeta oldFlat beta flat post).2, terminal)
    referencePool tables.scriptHash (ReferenceKeys.references cells offsets) =
      GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) ∧
    Facts (OracleDisclosure.tables tables) (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  obtain ⟨assignment, supported, family, observed, _, facts⟩ := actual_choice enough cells offsets before
    alpha oldBeta oldFlat beta flat post good terminal secrets level schedule nonce tree present
  change (tree.run (base secrets)
    (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
    (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) Requests.empty).map Prod.fst = _ at returned
  rw [observed] at returned
  have same := congrArg Prod.fst (Option.some.inj returned)
  dsimp only at same
  refine ⟨actual_pool enough cells offsets before alpha oldBeta oldFlat beta flat post good terminal, ?_⟩
  rw [← same]
  exact facts

end Restored

end PQSBImprove.Security.RecoveredOfferedRequests
