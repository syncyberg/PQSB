/- Independently randomized public clients for the fixed generated game.
A descriptor is sampled before setup and private hash tables. Its pre/post
programs can adapt to every public reply. The uniform public query budgets
are required only for descriptors in the sampler's support. -/
import PQSBImprove.Security.GeneratedSoundness

noncomputable section
namespace PQSBImprove.Security.GeneratedClientSoundness
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain Generator
open scoped ENNReal

structure Client (bound count : Nat) (Before After : Type) where
  contexts : Before → Context
  builders : ∀ before, GeneratedSourceExecution.Builder (contexts before)
  pre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before
  post : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
    SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After
  raw : After → Bytes
  index : After → Nat

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (scheduleBound : count ≤ NonceSchedule.count) (coins : UtxoSet)

/-- Actual accepted-and-fresh returned bytes in the original experiment.
The supplied UTXO snapshot is fixed; authenticity is not asserted. -/
def accepted (client : Client bound count Before After)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) : ProbComp Prop := do
  let result ← GeneratedPhysicalNovelty.original large level pub
    (CanonicalDomainBound.fits large (55 + level.val) pub pubFits)
    client.contexts (GeneratedSourceExecution.components (by omega) client.contexts client.builders) client.pre
    (DeterministicSchedule.productionSchedule scheduleBound) client.post coins client.raw client.index
    (GeneratedIdealSetup.sample permutations)
  pure (result.2 = true ∧ GeneratedPhysicalNovelty.Fresh client.contexts
    (DeterministicSchedule.productionSchedule scheduleBound) coins client.raw client.index result.1)

/-- An independent descriptor draw preserves the same complete numerical
charge. No conditioning on keys, tables or successful signing is used. -/
theorem randomized_bound (clients : ProbComp (Client bound count Before After))
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (preQueries postQueries : Nat)
    (preBound : ∀ client ∈ support clients, ∀ pool, IsTotalQueryBound (client.pre pool) preQueries)
    (postBound : ∀ client ∈ support clients, ∀ pool prior released,
      IsTotalQueryBound (client.post pool prior released) postQueries) :
    prEvent (clients >>= fun client => accepted large level pub pubFits scheduleBound coins client permutations) ≤
      GeneratedSoundnessCharge.total bound count level preQueries postQueries := by
  have averaged := prEvent_bind_le_of_forall_le_of_support clients
    (fun client => accepted large level pub pubFits scheduleBound coins client permutations) id
    (ε := GeneratedSoundnessCharge.total bound count level preQueries postQueries)
    (fun client present => by
      simpa only [accepted, prEvent_norm, id_eq] using
        GeneratedSoundness.original_bound large level pub pubFits client.contexts client.builders client.pre scheduleBound client.post
          coins client.raw client.index permutations preQueries postQueries (preBound client present) (postBound client present))
  simpa only [id_map] using averaged

end PQSBImprove.Security.GeneratedClientSoundness
