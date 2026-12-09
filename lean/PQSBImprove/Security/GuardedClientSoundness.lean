/- Independent public-client randomization preserves the improved raw
exception charge. This uses the same original accepted-and-fresh event,
fixed public key and fixed supplied UTXO snapshot as the earlier theorem.
No setup-dependent funding state is obtained by conditioning this law. -/
import PQSBImprove.Security.GuardedSoundness
import PQSBImprove.Security.GeneratedClientSoundness

noncomputable section
namespace PQSBImprove.Security.GuardedClientSoundness
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain Generator GeneratedClientSoundness
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (scheduleBound : count ≤ NonceSchedule.count) (coins : UtxoSet)

/-- The client is sampled before setup and tables. Budgets are required
only on its sampler's support; no winning-event or key conditioning occurs. -/
theorem randomized_bound (clients : ProbComp (Client bound count Before After))
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (preQueries postQueries : Nat)
    (preBound : ∀ client ∈ support clients, ∀ pool, IsTotalQueryBound (client.pre pool) preQueries)
    (postBound : ∀ client ∈ support clients, ∀ pool prior released,
      IsTotalQueryBound (client.post pool prior released) postQueries) :
    prEvent (clients >>= fun client => accepted large level pub pubFits scheduleBound coins client permutations) ≤
      GuardedSoundnessCharge.total bound count level preQueries postQueries := by
  have averaged := prEvent_bind_le_of_forall_le_of_support clients
    (fun client => accepted large level pub pubFits scheduleBound coins client permutations) id
    (ε := GuardedSoundnessCharge.total bound count level preQueries postQueries)
    (fun client present => by
      simpa only [accepted, prEvent_norm, id_eq] using
        GuardedSoundness.original_bound large level pub pubFits client.contexts client.builders client.pre scheduleBound client.post
          coins client.raw client.index permutations preQueries postQueries (preBound client present) (postBound client present))
  simpa only [id_map] using averaged

end PQSBImprove.Security.GuardedClientSoundness
