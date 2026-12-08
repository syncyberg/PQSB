/- The actual fresh-round Bad_H event for the full-byte source construction
reduces to the two public program-valued base adversaries. Signing words are
explicit independent uniform draws. The adversary's challenge answers still
come from the original same-byte SHA program, including component hashes.
The sampled full SHA/RIPEMD table and its generated key are retained.

This is the ideal fresh-round branch. Replacing a real cached signing scan
by these draws, with its exposure/coupling charge, is a separate theorem. -/
import PQSBImprove.Security.SourceByteBounds

namespace PQSBImprove.Security.SourceFreshRounds
open OracleComp OracleSpec Introspection.Script TypedHashChain ByteOracleDomains
open Selection Segwit Sighash CanonicalFields Generator SigningWordFibers SourceByteBounds
open scoped ENNReal

variable {Message : Type} [DecidableEq Message]

def compiled (construction : Construction (FullInput bound) Item ByteChainSecurity.Key (Fin 113 → Item)
    ConstructionRequests.Entry ConstructionRequests.Value 11 WordBlock GeneralPayload.Payload)
    (program : Message × Nonce → SharedChallengeReduction.Program (FullInput bound) Item WordBlock)
    (adversary : Tree (FullInput bound) Item Message Nonce WordBlock GeneralPayload.Payload)
    (choice : Option (Nonce × SimTree (FullInput bound) Item ConstructionRequests.Entry
      ConstructionRequests.Value 11 (GeneralPayload.Payload × WordBlock))) :=
  match choice with
  | none => SharedChallengeReduction.botTree construction program adversary
  | some (nonce, tree) => SharedChallengeReduction.simTree construction program nonce tree adversary

theorem released_bound {bound rounds : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key)
    (program : Message × Nonce → SharedChallengeReduction.Program (FullInput bound) Item WordBlock)
    (schedule : Fin rounds → Nonce)
    (adversary : Tree (FullInput bound) Item Message Nonce WordBlock GeneralPayload.Payload) :
    Pr{let words ← $ᵗ (Fin rounds → WordBlock)}[
      FirstSuccess.Picked (fun reply => (source enough permutations level checker).badH oracle
          (SharedChallengeReduction.table program oracle) key adversary (some reply))
        ((source enough permutations level checker).rounds oracle key
          (List.ofFn fun index => (schedule index, words index)))] ≤
      SigningSimulation.factor * Pr{let choice ← FullSourceSimulation.offered enough level (List.ofFn schedule) key.2}[
        Introspection.Malleable.wins (source enough permutations level checker).base oracle key
          (compiled (source enough permutations level checker) program adversary choice)] := by
  refine (FullSourceSimulation.table_released_event_le enough (KeySampling.idealSecrets permutations) level checker
    oracle key rounds schedule _).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply prEvent_mono_of_support
  intro choice supported wins
  cases choice with
  | none => simp [GeometricRequests.execute, FirstSuccess.Picked] at wins
  | some pair =>
    obtain ⟨nonce, tree⟩ := pair
    obtain ⟨payload, word, ran⟩ := FullSourceSimulation.offered_requests enough (KeySampling.idealSecrets permutations)
      level checker oracle key (List.ofFn schedule) nonce tree supported
    have out : (FullSourceSimulation.construction enough (KeySampling.idealSecrets permutations) level checker).simOut
        oracle key tree = some (payload, word) := by
      simp only [Construction.simOut, ran, Option.map_some]
    simp only [GeometricRequests.execute, Option.bind_some, out, Option.map_some, FirstSuccess.Picked] at wins
    apply (SharedChallengeReduction.wins_simTree (source enough permutations level checker) program oracle key nonce tree adversary).mpr
    exact (source enough permutations level checker).wins_simTree oracle key
      (SharedChallengeReduction.table program oracle) nonce tree adversary payload word ran wins

/-- Literal rounds and Bad_H, with the actual derived challenge table. The
all-failed branch uses the original botTree and is not conditioned away. -/
theorem step2 {bound rounds : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key)
    (program : Message × Nonce → SharedChallengeReduction.Program (FullInput bound) Item WordBlock)
    (schedule : Fin rounds → Nonce)
    (adversary : Tree (FullInput bound) Item Message Nonce WordBlock GeneralPayload.Payload) :
    Pr{let words ← $ᵗ (Fin rounds → WordBlock)}[
      (source enough permutations level checker).badH oracle (SharedChallengeReduction.table program oracle) key adversary
        ((source enough permutations level checker).rounds oracle key
          (List.ofFn fun index => (schedule index, words index)))] ≤
      SigningSimulation.factor * Pr{let choice ← FullSourceSimulation.offered enough level (List.ofFn schedule) key.2}[
        Introspection.Malleable.wins (source enough permutations level checker).base oracle key
          (compiled (source enough permutations level checker) program adversary choice)] +
      prEvent (pure (Introspection.Malleable.wins (source enough permutations level checker).base oracle key
        (SharedChallengeReduction.botTree (source enough permutations level checker) program adversary)) : ProbComp Prop) := by
  let outcome (words : Fin rounds → WordBlock) := (source enough permutations level checker).rounds oracle key
    (List.ofFn fun index => (schedule index, words index))
  let bad reply := (source enough permutations level checker).badH oracle
    (SharedChallengeReduction.table program oracle) key adversary reply
  have cover (words : Fin rounds → WordBlock) : bad (outcome words) →
      FirstSuccess.Picked (fun reply => bad (some reply)) (outcome words) ∨ bad none := by
    cases outcome words with
    | none => exact fun occurs => Or.inr occurs
    | some reply => exact fun occurs => Or.inl occurs
  have covered := (prEvent_mono ($ᵗ (Fin rounds → WordBlock)) (fun words => bad (outcome words))
    (fun words => FirstSuccess.Picked (fun reply => bad (some reply)) (outcome words) ∨ bad none) cover).trans
      (prEvent_or_le _ _ _)
  refine covered.trans (add_le_add (released_bound enough permutations level checker oracle key program schedule adversary) ?_)
  by_cases absent : bad none
  · have original := (source enough permutations level checker).wins_botTree oracle key
      (SharedChallengeReduction.table program oracle) adversary absent
    have wins := (SharedChallengeReduction.wins_botTree (source enough permutations level checker)
      program oracle key adversary).mpr original
    have indicator : prEvent (pure (Introspection.Malleable.wins (source enough permutations level checker).base oracle key
        (SharedChallengeReduction.botTree (source enough permutations level checker) program adversary)) : ProbComp Prop) = 1 := by simp [wins]
    rw [indicator]
    exact prEvent_le_one _
  · exact (le_of_eq (prEvent_eq_zero_of_forall_not _ _ (fun _ => absent))).trans zero_le

private theorem average_two {A : Type} (sample : ProbComp A) (left first second : A → ProbComp Prop)
    (factor : ℝ≥0∞) (bounded : ∀ value ∈ support sample,
      prEvent (left value) ≤ factor * prEvent (first value) + prEvent (second value)) :
    prEvent (sample >>= left) ≤ factor * prEvent (sample >>= first) + prEvent (sample >>= second) := by
  simpa only [add_zero] using prEvent_bind_le_combo sample left first second factor 0
    (fun value present => by simpa only [add_zero] using bounded value present)

private theorem average_event {A : Type} (sample : ProbComp A) (left first : A → ProbComp Prop)
    (event : A → Prop) (factor : ℝ≥0∞) (bounded : ∀ value ∈ support sample,
      prEvent (left value) ≤ factor * prEvent (first value) + prEvent (pure (event value) : ProbComp Prop)) :
    prEvent (sample >>= left) ≤ factor * prEvent (sample >>= first) + Pr{let value ← sample}[event value] := by
  simpa only [bind_pure_comp] using average_two sample left first (fun value => pure (event value)) factor bounded

/-- The table and key are original shared-byte samples. Only the signing
round words are independent fresh draws in this intermediate experiment. -/
noncomputable def freshBadH {bound rounds : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) : ℝ≥0∞ :=
  Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
     let key ← (source enough permutations level checker).base.keygen (liftFull tables);
     let tree ← adversary ((source enough permutations level checker).base.pk key);
     let words ← $ᵗ (Fin rounds → WordBlock)}[
    (source enough permutations level checker).badH (liftFull tables)
      (SharedChallengeReduction.table
        (challenge enough level pub fits contexts components ((source enough permutations level checker).base.pk key))
        (liftFull tables)) key tree
      ((source enough permutations level checker).rounds (liftFull tables) key
        (List.ofFn fun index => (DeterministicSchedule.productionSchedule bounded index, words index)))]

theorem reduction_bound {bound rounds : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) :
    freshBadH enough permutations level checker pub fits contexts components bounded adversary ≤
      SigningSimulation.factor * baseProbability enough permutations level checker
        (simulated enough permutations level checker pub fits contexts components bounded adversary) +
      baseProbability enough permutations level checker
        (exhausted enough permutations level checker pub fits contexts components adversary) := by
  simp only [freshBadH, baseProbability, simulated, exhausted, SharedChallengeReduction.simReduction,
    SharedChallengeReduction.botReduction, prEvent_norm]
  apply average_two
  intro tables _
  apply average_two
  intro key _
  apply average_event
  intro tree _
  have publicKey : (source enough permutations level checker).base.pk key = key.2 := rfl
  have result := step2 enough permutations level checker (liftFull tables) key
    (challenge enough level pub fits contexts components ((source enough permutations level checker).base.pk key))
    (DeterministicSchedule.productionSchedule bounded) tree
  simp only [compiled, SourceByteBounds.offered, publicKey] at result ⊢
  convert result using 1
  congr 1
  congr 1
  apply prEvent_congr
  intro choice
  cases choice with
  | none => rfl
  | some pair => cases pair; rfl

/-- The actual fresh-round base-forgery event has the concrete generated-key
bound, preserving shared SHA challenges and deterministic offered nonces. -/
theorem fresh_badH_bound {bound rounds : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) (hashes challenges : Nat)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    freshBadH enough permutations level checker pub fits contexts components bounded adversary ≤
      (SigningSimulation.factor + 1) * ByteChainSecurity.securityBound (hashes + 24 * challenges) :=
  (reduction_bound enough permutations level checker pub fits contexts components bounded adversary).trans
    (combined_base_bound enough permutations level checker pub fits contexts components bounded adversary
      hashes challenges hashBound chalBound)

end PQSBImprove.Security.SourceFreshRounds
