/- Average the proved visible-source comparison over the original joint
setup/alpha/terminal distribution and its independent beta/outside tables.
The public-pool guard remains an event, never a conditioning assumption.
The single additive exposure term is paid once after averaging. -/
import PQSBImprove.Security.GeneratedSourceComparison

namespace PQSBImprove.Security.GeneratedSourceAverage
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash Generator GeneratedSourceExecution
open scoped ENNReal

theorem weighted_average {Source Left Right Idle : Type} (sample : ProbComp Source)
    (left : Source → ProbComp Left) (right : Source → ProbComp Right) (idle : Source → ProbComp Idle)
    (leftEvent : Left → Prop) (rightEvent : Right → Prop) (idleEvent : Idle → Prop)
    (factor error : ℝ≥0∞)
    (conditional : ∀ source ∈ support sample,
      Pr{let result ← left source}[leftEvent result] ≤
        factor * Pr{let result ← right source}[rightEvent result] +
        Pr{let result ← idle source}[idleEvent result] + error) :
    Pr{let result ← sample >>= left}[leftEvent result] ≤
      factor * Pr{let result ← sample >>= right}[rightEvent result] +
      Pr{let result ← sample >>= idle}[idleEvent result] + error := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  have cell (source : Source) :
      Pr{let other ← sample}[other = source] * Pr{let result ← left source}[leftEvent result] ≤
        factor * (Pr{let other ← sample}[other = source] * Pr{let result ← right source}[rightEvent result]) +
        Pr{let other ← sample}[other = source] * Pr{let result ← idle source}[idleEvent result] +
        Pr{let other ← sample}[other = source] * error := by
    by_cases present : source ∈ support sample
    · have bound := mul_le_mul_of_nonneg_left (conditional source present)
        (show 0 ≤ Pr{let other ← sample}[other = source] from zero_le)
      simpa only [mul_add, mul_left_comm _ factor] using bound
    · have absent : Pr{let other ← sample}[other = source] = 0 := by
        simpa only [not_not] using (mem_support_iff_prEvent_ne_zero sample source).not.mp present
      simp only [absent, zero_mul, mul_zero, add_zero, le_refl]
  refine (tsum_le_tsum cell).trans_eq ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem pair_event {Draw Value : Type} (sample : ProbComp Draw) (flag : Draw → Bool)
    (value : Draw → Value) (event : Value → Prop) :
    Pr{let result ← (do let draw ← sample; pure (flag draw, value draw))}[
      result.1 = false ∧ event result.2] =
      Pr{let draw ← sample}[flag draw = false ∧ event (value draw)] := by
  simp only [prEvent_norm]

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields
noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

abbrev Background := (state : GeneratedSetupCharge.State bound) ×
  ((Middle → Middle) × (CanonicalBlocks.Other bound
    (pool (Nat.le_trans (by decide : 520 ≤ 4000000) large) state.2.1 state.2.2 state.1.cells state.1.noise)
    (55 + level.val) pub (fits _) → Curve.DigestSampling.Word))

noncomputable def backgrounds (setups : ProbComp GuardedSigning.Setup) : ProbComp (Background large level pub fits) := do
  let state ← GeneratedSetupCharge.experiment (bound := bound) setups
  let beta ← $ᵗ (Middle → Middle)
  let outside ← $ᵗ (CanonicalBlocks.Other bound
    (pool (by omega) state.2.1 state.2.2 state.1.cells state.1.noise) (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)
  pure ⟨state, beta, outside⟩

abbrev View := GeneratedCompletedSource.View bound count Before After raw index coins

noncomputable def actual (background : Background large level pub fits) : ProbComp (Bool × View (bound := bound) (count := count) (Before := Before) coins raw index) := do
  let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
  pure ((GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers).2.failed,
    GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)

variable (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (event : Background large level pub fits → View (bound := bound) (count := count) (Before := Before) coins raw index → Prop)

noncomputable def offered (background : Background large level pub fits) : ProbComp Prop :=
  IndexedOfferedSimulation.offered secrets level checker
    (oracle (by omega) background.1.2.1 background.1.2.2)
    (key (by omega) background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)
    (preStrategy (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts builders
      (GeneratedCompletedSource.pre large publicPre background.1.2.2 background.1.1) background.2.1 background.2.2)
    (indices (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts scheduleBound background.2.2)
    (postStrategy (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts scheduleBound
      (GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index background.1.2.1 background.1.2.2 background.1.1) background.2.1 background.2.2)
    (fun result => ¬ FreshReleasedLabel.Cached
      (indices (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts scheduleBound background.2.2) result ∧
      event background (result.1.1, result.2.1, result.2.2.1))

omit checker in
noncomputable def idle (background : Background large level pub fits) : ProbComp Prop :=
  WholeSigningSimulation.idle (oracle (by omega) background.1.2.1 background.1.2.2)
    (preStrategy (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts builders
      (GeneratedCompletedSource.pre large publicPre background.1.2.2 background.1.1) background.2.1 background.2.2)
    (postStrategy (by omega) level background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise pub (fits _) contexts scheduleBound
      (GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index background.1.2.1 background.1.2.2 background.1.1) background.2.1 background.2.2)
    (fun result => event background (result.1.1, result.2.1, result.2.2.1))

attribute [local irreducible] GeneratedCompletedSource.observed GeneratedCompletedSource.view
  GeneratedSourceExecution.preStrategy GeneratedSourceExecution.postStrategy GeneratedSourceExecution.indices
  IndexedOfferedSimulation.offered WholeSigningSimulation.idle

theorem cell_bound (background : Background large level pub fits)
    (good : GeneratedSetupCharge.Good (Nat.le_trans (by decide : 520 ≤ 4000000) large) background.1)
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background}[
      result.1 = false ∧ event background result.2] ≤
      SigningSimulation.factor * prEvent (offered large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker event background) +
      prEvent (idle large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index event background) +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  have bound := GeneratedCompletedSource.source_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound
    publicPost coins raw index background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2
    checker good preQueries postQueries preBound postBound (event background)
  unfold actual offered idle
  rw [pair_event]
  exact bound

theorem source_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let background ← backgrounds (count := count) large level pub fits setups; let result ← actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background}[
      GeneratedSetupCharge.Good (by omega) background.1 ∧ result.1 = false ∧ event background result.2] ≤
      SigningSimulation.factor * Pr{let background ← backgrounds (count := count) large level pub fits setups; let result ← offered large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker event background}[
          GeneratedSetupCharge.Good (by omega) background.1 ∧ result] +
      Pr{let background ← backgrounds (count := count) large level pub fits setups; let result ← idle large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index event background}[
           GeneratedSetupCharge.Good (by omega) background.1 ∧ result] +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) *
        SigningRate.upperRate (SourceSimulation.lengths level) := by
  have averaged := weighted_average (backgrounds (count := count) large level pub fits setups)
    (fun background => (fun result => (background, result)) <$>
      actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background)
    (fun background => (fun result => (background, result)) <$>
      offered large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker event background)
    (fun background => (fun result => (background, result)) <$>
      idle large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index event background)
    (fun pair => GeneratedSetupCharge.Good (by omega) pair.1.1 ∧ pair.2.1 = false ∧ event pair.1 pair.2.2)
    (fun pair => GeneratedSetupCharge.Good (by omega) pair.1.1 ∧ pair.2)
    (fun pair => GeneratedSetupCharge.Good (by omega) pair.1.1 ∧ pair.2)
    SigningSimulation.factor
    ((3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * SigningRate.upperRate (SourceSimulation.lengths level))
    (by
      intro background _
      by_cases good : GeneratedSetupCharge.Good (by omega : 520 ≤ bound) background.1
      · have bound := cell_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker event
          background good preQueries postQueries preBound postBound
        simpa only [prEvent_norm, good, true_and] using bound
      · simp only [prEvent_norm, good, false_and, prEvent_false]
        exact zero_le)
  simpa only [prEvent_norm] using averaged

end PQSBImprove.Security.GeneratedSourceAverage
