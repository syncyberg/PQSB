/- Concrete source base reductions with actual transaction-labelled shared
SHA challenges. All nonce pairs remain available to the adversary; the
honest offered nonce list is the bounded pinned sequence/locktime schedule.
The public program recomputes the three ALL aggregates and nine digests,
costing at most 24 raw SHA queries per challenge. Base security is applied
to the original uniform full-byte SHA/RIPEMD experiment, never to a table
conditioned on a lazy simulation's private values.

This bounds the two actual base reductions. The real signing/exposure and
curve-puzzle event transfers remain separate from these base-game bounds. -/
import PQSBImprove.Security.FullSourceSimulation
import PQSBImprove.Security.FullChallengeProgram
import PQSBImprove.Security.DeterministicSchedule

namespace PQSBImprove.Security.SourceByteBounds
open OracleComp OracleSpec Introspection.Script TypedHashChain ByteOracleDomains
open Selection Segwit Sighash CanonicalFields Generator SigningWordFibers
open scoped ENNReal

abbrev Nonce := UInt32 × UInt32

private theorem length_flatMap_const {A B : Type} (values : List A) (f : A → List B) (size : Nat)
    (fixed : ∀ value, (f value).length = size) : (values.flatMap f).length = values.length * size := by
  induction values with
  | nil => simp
  | cons value rest ih => simp [List.flatMap_cons, fixed, ih, Nat.add_mul, Nat.add_comm]

/-- Changing sequence/locktime changes component contents, but leaves all
three actual component-input lengths unchanged. -/
theorem componentFits_withNonce {bound : Nat} (base : Context)
    (fits : FullChallengeProgram.ComponentFits bound base) (nonce : Nonce) :
    FullChallengeProgram.ComponentFits bound (base.withNonce nonce.1 nonce.2) := by
  constructor
  · have left := length_flatMap_const (base.withNonce nonce.1 nonce.2).tx.inputs
      (fun input => input.previous.bytes) 36 (fun _ => Outpoint.bytes_length _)
    have right := length_flatMap_const base.tx.inputs
      (fun input => input.previous.bytes) 36 (fun _ => Outpoint.bytes_length _)
    rw [left]
    simpa only [Context.withNonce, List.length_modify, right] using fits.prevouts
  · have left := length_flatMap_const (base.withNonce nonce.1 nonce.2).tx.inputs
      (fun input => littleEndian 4 input.sequence.toNat) 4 (fun _ => by simp)
    have right := length_flatMap_const base.tx.inputs
      (fun input => littleEndian 4 input.sequence.toNat) 4 (fun _ => by simp)
    rw [left]
    simpa only [Context.withNonce, List.length_modify, right] using fits.sequences
  · exact fits.outputs

/-- Recovering the two explicit nonce fields proves label injectivity even
when every attempt uses a different component-hash function. -/
theorem fields_injective (base : Context) (hashes : Nonce → Hash256) :
    Function.Injective (fun nonce : Nonce => ofContext (hashes nonce) (base.withNonce nonce.1 nonce.2)) := by
  intro left right same
  apply Prod.ext
  · have equal := congrArg Fields.sequence same
    simpa only [ofContext, ofContextAt, Context.withNonce_sequence] using equal
  · have equal := congrArg Fields.locktime same
    simpa only [ofContext, ofContextAt, Context.withNonce_locktime] using equal

theorem schedule_fields_injective (base : Context) (hashes : NonceSchedule.Attempt → Hash256) :
    Function.Injective (fun attempt => ofContext (hashes attempt) (NonceSchedule.context base attempt)) := by
  intro left right same
  apply NonceSchedule.nonce_injective
  apply Prod.ext
  · have equal := congrArg Fields.sequence same
    simpa only [ofContext, ofContextAt, NonceSchedule.context, Context.withNonce_sequence] using equal
  · have equal := congrArg Fields.locktime same
    simpa only [ofContext, ofContextAt, NonceSchedule.context, Context.withNonce_locktime] using equal

theorem production_context (base : Context) {rounds : Nat} (bounded : rounds ≤ NonceSchedule.count)
    (index : Fin rounds) :
    base.withNonce (DeterministicSchedule.productionSchedule bounded index).1
      (DeterministicSchedule.productionSchedule bounded index).2 =
      NonceSchedule.context base ⟨index.val, index.isLt.trans_le bounded⟩ := rfl

variable {Message : Type}

/-- The source level selects the same first gate limit as the actual script.
Both the public key and the transaction label are public program inputs. -/
def challenge {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (publicKey : Fin 113 → Item) (label : Message × Nonce) :
    SharedChallengeReduction.Program (FullInput bound) Item WordBlock :=
  FullChallengeProgram.publicTransaction enough (55 + level.val) pub fits publicKey
    ⟨(contexts label.1).withNonce label.2.1 label.2.2, componentFits_withNonce _ (components label.1) label.2⟩

theorem challenge_bound {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (publicKey : Fin 113 → Item) (label : Message × Nonce) :
    IsTotalQueryBound (challenge enough level pub fits contexts components publicKey label) 24 :=
  FullChallengeProgram.publicTransaction_bound _ _ _ _ _ _

/-- This is the actual same-oracle label table, with component hashes
computed by the same H that answers both base and final digest queries. -/
theorem challenge_eval {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (publicKey : Fin 113 → Item) (oracle : FullInput bound → Item) (label : Message × Nonce) :
    SharedChallengeReduction.table (challenge enough level pub fits contexts components publicKey) oracle label =
      fun gate => DoubleHashCandidates.word (FullChallengeProgram.hash enough oracle
        (canonicalGatePreimages (FullChallengeProgram.hash enough oracle)
          ((contexts label.1).withNonce label.2.1 label.2.2)
          (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub gate)) :=
  FullChallengeProgram.transaction_eval _ _ _ _ _ _ _ _

theorem production_eval {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (publicKey : Fin 113 → Item) (oracle : FullInput bound → Item) (message : Message)
    {rounds : Nat} (bounded : rounds ≤ NonceSchedule.count) (index : Fin rounds) :
    SharedChallengeReduction.table (challenge enough level pub fits contexts components publicKey) oracle
      (message, DeterministicSchedule.productionSchedule bounded index) =
      fun gate => DoubleHashCandidates.word (FullChallengeProgram.hash enough oracle
        (canonicalGatePreimages (FullChallengeProgram.hash enough oracle)
          (NonceSchedule.context (contexts message) ⟨index.val, index.isLt.trans_le bounded⟩)
          (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub gate)) := by
  rw [challenge_eval, production_context]

abbrev Adversary (bound : Nat) (Message : Type) :=
  Introspection.Script.Adversary (FullInput bound) Item (Fin 113 → Item) Message Nonce WordBlock GeneralPayload.Payload

noncomputable def source {bound : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :=
  FullSourceSimulation.construction enough (KeySampling.idealSecrets permutations) level checker

noncomputable def offered {bound rounds : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level)
    (bounded : rounds ≤ NonceSchedule.count) :=
  FullSourceSimulation.offered enough level (List.ofFn (DeterministicSchedule.productionSchedule bounded))

/-- The measured base game samples its original full SHA/RIPEMD table,
generates its key, and then gives only the public key to the reduction. -/
noncomputable def baseProbability {bound : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (adversary : ByteChainSecurity.FullAdversary bound 11) : ℝ≥0∞ :=
  Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
     let key ← (source enough permutations level checker).base.keygen (liftFull tables);
     let tree ← adversary ((source enough permutations level checker).base.pk key)}[
    Introspection.Malleable.wins (source enough permutations level checker).base (liftFull tables) key tree]

noncomputable def simulated {bound rounds : Nat} [DecidableEq Message] (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) :=
  SharedChallengeReduction.simReduction (source enough permutations level checker)
    (challenge enough level pub fits contexts components) (offered enough level bounded) adversary

noncomputable def exhausted {bound : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (adversary : Adversary bound Message) :=
  SharedChallengeReduction.botReduction (source enough permutations level checker)
    (challenge enough level pub fits contexts components) adversary

theorem simulated_bound {bound rounds : Nat} [DecidableEq Message] (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) (hashes challenges : Nat)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    baseProbability enough permutations level checker
      (simulated enough permutations level checker pub fits contexts components bounded adversary) ≤
      ByteChainSecurity.securityBound (hashes + 24 * challenges) := by
  simpa only [baseProbability, simulated, Nat.add_zero] using SharedChallengeReduction.sim_advantage_le enough ChainAdapter.allowed permutations
    ChainAdapter.admissible (by decide : 0 < 11) (source enough permutations level checker)
    (FullSourceSimulation.honest_base_eq enough permutations level checker)
    (challenge enough level pub fits contexts components) (offered enough level bounded) adversary
    24 hashes challenges 0 (challenge_bound enough level pub fits contexts components)
    hashBound chalBound (FullSourceSimulation.offered_within enough level _)

theorem exhausted_bound {bound : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (adversary : Adversary bound Message) (hashes challenges : Nat)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    baseProbability enough permutations level checker
      (exhausted enough permutations level checker pub fits contexts components adversary) ≤
      ByteChainSecurity.securityBound (hashes + 24 * challenges) :=
  SharedChallengeReduction.bot_advantage_le enough ChainAdapter.allowed permutations
    ChainAdapter.admissible (by decide : 0 < 11) (source enough permutations level checker)
    (FullSourceSimulation.honest_base_eq enough permutations level checker)
    (challenge enough level pub fits contexts components) adversary
    24 hashes challenges (challenge_bound enough level pub fits contexts components) hashBound chalBound

/-- The concrete two-base-game charge has no scan-length factor and no
uniform-nonce term. The success simulation factor is paid exactly once. -/
theorem combined_base_bound {bound rounds : Nat} [DecidableEq Message] (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : Message → Context) (components : ∀ message, FullChallengeProgram.ComponentFits bound (contexts message))
    (bounded : rounds ≤ NonceSchedule.count) (adversary : Adversary bound Message) (hashes challenges : Nat)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    SigningSimulation.factor * baseProbability enough permutations level checker
        (simulated enough permutations level checker pub fits contexts components bounded adversary) +
      baseProbability enough permutations level checker
        (exhausted enough permutations level checker pub fits contexts components adversary) ≤
      (SigningSimulation.factor + 1) * ByteChainSecurity.securityBound (hashes + 24 * challenges) := by
  calc
    _ ≤ SigningSimulation.factor * ByteChainSecurity.securityBound (hashes + 24 * challenges) +
        ByteChainSecurity.securityBound (hashes + 24 * challenges) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (simulated_bound enough permutations level checker pub fits contexts components bounded adversary hashes challenges
          hashBound chalBound) zero_le)
        (exhausted_bound enough permutations level checker pub fits contexts components adversary hashes challenges hashBound chalBound)
    _ = _ := by ring

end PQSBImprove.Security.SourceByteBounds
