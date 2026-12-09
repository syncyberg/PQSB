/- Reassemble the canonical background into the independent raw-byte
experiment without conditioning on any generated pool or private table.
The program sees only its setup and terminal proof service; alpha is used
solely to partition the independent flat table. Complete observations,
including the raw log and final cache, are preserved. -/
import PQSBImprove.Security.GeneratedSourceAverage
import PQSBImprove.Security.GeneratedIdealSetup

namespace PQSBImprove.Security.GeneratedBaseSampling
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash Generator

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields
noncomputable local instance {bound : Nat} : SampleableType (Outside32 bound → Middle) := instSampleableTypePiFintype
noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

variable {bound : Nat} {Result : Type}

/-- This fixed-table equality retains the exact raw receipts and cache. -/
theorem observation (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (program : OracleComp (byteSpec bound) Result) :
    GeneratedSourceComparison.rawObservation enough
      (PrefixCounting.observation alpha beta flat (compile bound enough program) (empty _ _)) =
      (simulateQ (DeferredPrivateTables.answer alpha beta flat)
        (compile bound enough program.withQueryLog)).run (empty _ _) := by
  rw [← GeneratedSourceComparison.byte_observation, BytePrivateCompletion.byte_observe]

attribute [local irreducible] PrefixCounting.observation GeneratedSourceComparison.rawObservation ByteDoubleHash.compile

theorem flat_observation (enough : 32 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (program : OracleComp (byteSpec bound) Result) :
    (do let outside ← $ᵗ (CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
        let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
        pure (GeneratedSourceComparison.rawObservation enough
          (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
            (compile bound enough program) (empty _ _)))) =ᵈ
    (do let flat ← $ᵗ (Outside32 bound → Middle)
        pure ((simulateQ (DeferredPrivateTables.answer alpha beta flat)
          (compile bound enough program.withQueryLog)).run (empty _ _))) := by
  have law := (GeneratedSourceComparison.flat_law bound pool first pub fits).map
    (fun flat => (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (compile bound enough program.withQueryLog)).run (empty _ _))
  simp only [observation, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at law ⊢
  exact law.symm

variable (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)

noncomputable def observed
    (program : GuardedSigning.Setup → (Input bound → Terminal) → OracleComp (byteSpec bound) Result)
    (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) :=
  GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound)
    (PrefixCounting.observation background.1.2.1 background.2.1
      (PrefixCounting.flat bound
        (GeneratedSourceExecution.pool (by omega) background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)
        (55 + level.val) pub (fits _) background.2.2 answers)
      (compile bound (by omega) (program background.1.1 background.1.2.2)) (empty _ _))

attribute [local irreducible] observed

/-- The alpha-dependent partition changes no sampling law. Its dependent
outside domain is sampled only after the original setup and alpha. -/
theorem canonical_law (setups : ProbComp GuardedSigning.Setup)
    (program : GuardedSigning.Setup → (Input bound → Terminal) → OracleComp (byteSpec bound) Result) :
    (do let background ← GeneratedSourceAverage.backgrounds (count := 0) large level pub fits setups
        let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
        pure (background.1.1, background.1.2.2, observed large level pub fits program background answers)) =ᵈ
    (do let setup ← setups
        let terminal ← $ᵗ (Input bound → Terminal)
        let result ← RawTableReduction.independent (by omega) (program setup terminal)
        pure (setup, terminal, result)) := by
  simp only [GeneratedSourceAverage.backgrounds, GeneratedSetupCharge.experiment, bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro setup
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro terminal
  simp only [RawTableReduction.independent, bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro alpha
  apply EvalDistEq.bind_right
  intro beta
  have law := (flat_observation (by omega : 32 ≤ bound)
    (GeneratedSourceExecution.pool (by omega) alpha terminal setup.cells setup.noise)
    (55 + level.val) pub (fits _) alpha beta (program setup terminal)).map
    (fun result => (setup, terminal, result))
  simpa only [observed, map_bind, map_pure] using law

/-- The ideal root sampler replaces only the setup representation. The
terminal service, actual program, raw receipts and final cache stay joint. -/
theorem roots_law (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (program : (Fin 113 → Item) → (Input bound → Terminal) → OracleComp (byteSpec bound) Result) :
    (do let background ← GeneratedSourceAverage.backgrounds (count := 0) large level pub fits
          (GeneratedIdealSetup.sample permutations)
        let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
        pure (background.1.2.2, observed large level pub fits
          (fun setup => program (GeneratedIdealSetup.roots setup)) background answers)) =ᵈ
    (do let terminal ← $ᵗ (Input bound → Terminal)
        let roots ← KeySampling.idealSecrets permutations
        let result ← RawTableReduction.independent (by omega) (program roots terminal)
        pure (terminal, result)) := by
  have first := (canonical_law large level pub fits (GeneratedIdealSetup.sample permutations)
    (fun setup => program (GeneratedIdealSetup.roots setup))).map Prod.snd
  simp only [map_bind, map_pure] at first
  refine first.trans ?_
  refine (GeneratedIdealSetup.continuation_law permutations
    (fun roots => do
      let terminal ← $ᵗ (Input bound → Terminal)
      let result ← RawTableReduction.independent (by omega) (program roots terminal)
      pure (terminal, result))).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- An independent public descriptor family is retained through the same
experiment. It is never sampled using alpha or the terminal proof service. -/
theorem family_law {Family : Type} (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (families : ProbComp Family)
    (program : Family → (Fin 113 → Item) → (Input bound → Terminal) → OracleComp (byteSpec bound) Result) :
    (do let family ← families
        let background ← GeneratedSourceAverage.backgrounds (count := 0) large level pub fits
          (GeneratedIdealSetup.sample permutations)
        let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
        pure (background.1.2.2, observed large level pub fits
          (fun setup => program family (GeneratedIdealSetup.roots setup)) background answers)) =ᵈ
    (do let terminal ← $ᵗ (Input bound → Terminal)
        let roots ← KeySampling.idealSecrets permutations
        let family ← families
        let result ← RawTableReduction.independent (by omega) (program family roots terminal)
        pure (terminal, result)) := by
  refine (EvalDistEq.bind_right (mx := families)
    (fun family => roots_law large level pub fits permutations (program family))).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro terminal
  exact EvalDistEq.bind_bind_swap _ _ _

end PQSBImprove.Security.GeneratedBaseSampling
