/- Honest offered requests reuse the same actual generated pre-cache.
The recovered table is constructed from that cache only; generated root
receipts discharge all query-presence premises. The complete actual request
return and transcript are retained, with no additional public hash queries
or access to a secret vector by the offered tree. -/
import PQSBImprove.Security.OfferedRequestCache
import PQSBImprove.Security.GeneratedOfferedRoots
import PQSBImprove.Security.OfferedBaseProgram

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedService
open OracleComp OracleSpec Selection Segwit Sighash TypedHashChain ByteDoubleHash ByteOracleDomains
open LazyDoubleHash DeferredPrivateTables Introspection.Malleable WitnessBaseReduction Generator

variable {bound : Nat} {Before Value : Type}
    (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)

local notation "client" => OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre)
local notation "actual" => PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
local notation "tables" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal) : FullTables bound)
local notation "roots" => HonestOracleLocality.roots cells offsets

include generated

/-- The original root query and its value are actually present before
any offered request is interpreted. -/
theorem root_cached (good : actual.2.failed = false) (position : Fin 113) :
    actual.2.raw (queryEquiv bound (by omega : 32 ≤ bound) (widen enough (roots position))) =
      some (GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position) := by
  have inputEq : widen enough (roots position) = (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val :=
    bytes_injective bound rfl
  rw [inputEq, queryEquiv_outside]
  exact GeneratedOfferedRoots.pre_stored_eq enough terminal
    (GeneratedSourcePrephase.rootInputs (by omega) cells offsets)
    (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicPre pre generated
    contexts components alpha beta flat good (GeneratedPool.root (by omega) cells offsets position)
    (List.mem_ofFn.mpr ⟨position, rfl⟩)

/-- Exact same-root agreement follows from those cached receipts; the
fallback value at every other cell is left unconstrained. -/
theorem root_recovered (good : actual.2.failed = false) (position : Fin 113) :
    tables.1 (widen enough (roots position)) =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
  change (actual.2.raw (queryEquiv bound (by omega) (widen enough (roots position)))).getD zeroHash = _
  rw [root_cached enough cells offsets terminal publicPre pre generated contexts components alpha beta flat good position]
  rfl

/-- The actual request interpreter preserves the whole pre-cache and
returns the literal upstream result, including all allowed/abort checks. -/
theorem cached (secrets : ProbComp (Fin 113 → Item)) (publicKey : HonestRequestGame.PublicKey)
    (tree : RequestTree bound Value) (bounded : tree.Within 0) (prior : Transcript)
    (good : actual.2.failed = false) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (HonestRequestProgram.offered enough (roots, publicKey) tree prior))).run actual.2 =
      (tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables)
        (roots, publicKey) prior, actual.2) := by
  have invariant := RestoredGeneratedSource.observation_invariant alpha beta flat
    (SourceExecution.compileTyped enough terminal client) (empty _ _)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat)
  apply OfferedRequestCache.cached enough secrets tables (roots, publicKey) alpha beta flat actual.2
    (invariant good) tree bounded prior
  intro position
  rw [root_recovered enough cells offsets terminal publicPre pre generated contexts components alpha beta flat good position]
  exact root_cached enough cells offsets terminal publicPre pre generated contexts components alpha beta flat good position

/-- Executing the whole public offered interpreter first performs the
actual enriched prephase. Its honest requests then retain that cache and
select the real response-dependent public continuation. This equality
preserves the final result and complete cache; service query logs are not
silently deleted from an asserted raw-log equality. -/
theorem physical_run {count : Nat}
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : PublicOfferedWitness.Prior bound Before → PublicOfferedWitness.Release count →
      WitnessBaseReduction.Program bound)
    (secrets : ProbComp (Fin 113 → Item)) (publicKey : HonestRequestGame.PublicKey)
    (selected : Fin count) (tree : RequestTree bound (GeneralPayload.Payload × Generator.SigningWordFibers.WordBlock))
    (bounded : tree.Within 0) (prior : Transcript) (good : actual.2.failed = false) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (OfferedBaseProgram.physical enough pool first pub fits contexts components pre nonces post
          (roots, publicKey) (some (selected, tree)) prior))).run (empty _ _) =
      match tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables)
          (roots, publicKey) prior with
      | none => (none, actual.2)
      | some (result, updated) =>
        (simulateQ (answer alpha beta flat)
          (SourceExecution.compileTyped enough terminal (do
            let pair ← OfferedBaseProgram.released enough pool first pub fits contexts nonces post actual.1.1 selected result
            pure (some (pair.1, pair.2, updated))))).run actual.2 := by
  have preRun := SourceExecution.forget_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal client) (empty _ _)
  have service := cached enough cells offsets terminal publicPre pre generated contexts components alpha beta flat
    secrets publicKey tree bounded prior good
  conv_lhs =>
    simp only [OfferedBaseProgram.physical, SourceExecution.compileTyped_bind,
      SourceExecution.compileTyped_pure, simulateQ_bind, StateT.run_bind, preRun]
    dsimp only [Bind.bind, Id.instMonad]
  rw [service]
  cases tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables)
      (roots, publicKey) prior with
  | none => rfl
  | some reply =>
    rcases reply with ⟨result, updated⟩
    rfl

end PQSBImprove.Security.GeneratedOfferedService
