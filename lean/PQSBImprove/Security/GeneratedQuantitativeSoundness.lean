/- Quantitative corollaries for actual accepted, fresh transaction bytes in
one finite generated signing session. Client descriptors are independent
public draws and query budgets are required only on their support.

The numerical example is a conservative nonvacuity certificate in the
classical ideal-table and ideal-key experiment. It is not a practical
security-bit claim or a concrete SHA/RIPEMD/quantum security theorem. The
fixed UTXO snapshot, source-model scope and runtime boundaries are inherited
unchanged from GeneratedClientSoundness. -/
import PQSBImprove.Security.GeneratedClientSoundness
import PQSBImprove.Security.GeneratedChargeCertificate

noncomputable section
namespace PQSBImprove.Security.GeneratedQuantitativeSoundness
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain Generator
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (scheduleBound : count ≤ NonceSchedule.count) (coins : UtxoSet)

/-- Fully explicit arithmetic upper bound for the same original byte
acceptance event, with support-wise public pre/post query budgets. -/
theorem randomized_explicit (clients : ProbComp (GeneratedClientSoundness.Client bound count Before After))
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (preQueries postQueries : Nat)
    (preBound : ∀ client ∈ support clients, ∀ pool, IsTotalQueryBound (client.pre pool) preQueries)
    (postBound : ∀ client ∈ support clients, ∀ pool prior released,
      IsTotalQueryBound (client.post pool prior released) postQueries) :
    prEvent (clients >>= fun client =>
      GeneratedClientSoundness.accepted large level pub pubFits scheduleBound coins client permutations) ≤
      GeneratedChargeCertificate.publicUpper bound count level preQueries postQueries :=
  (GeneratedClientSoundness.randomized_bound large level pub pubFits scheduleBound coins
    clients permutations preQueries postQueries preBound postBound).trans
    (GeneratedChargeCertificate.total_le_publicUpper bound count level preQueries postQueries)

/-- The concrete attempt count lies in the actual bounded production
sequence/locktime schedule; no random nonce premise is introduced. -/
theorem example_schedule : 2 ^ 32 ≤ NonceSchedule.count := by decide +kernel

/-- A conservative nonvacuous accepted-byte probability for level 55,
2^32 attempted nonces, four-million-byte query inputs and at most 2^20
public calls in each adversarial phase. All appended service/verifier
queries remain included in the proved total charge. -/
theorem level55_nonvacuous (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (clients : ProbComp (GeneratedClientSoundness.Client 4000000 (2 ^ 32) Before After))
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preBound : ∀ client ∈ support clients, ∀ pool, IsTotalQueryBound (client.pre pool) (2 ^ 20))
    (postBound : ∀ client ∈ support clients, ∀ pool prior released,
      IsTotalQueryBound (client.post pool prior released) (2 ^ 20)) :
    prEvent (clients >>= fun client =>
      GeneratedClientSoundness.accepted (by decide) 0 pub pubFits example_schedule coins client permutations) <
      1 / (2 : ℝ≥0∞)^10 :=
  (GeneratedClientSoundness.randomized_bound (by decide) 0 pub pubFits example_schedule coins
    clients permutations (2 ^ 20) (2 ^ 20) preBound postBound).trans_lt
    GeneratedChargeCertificate.example_nonvacuous

end PQSBImprove.Security.GeneratedQuantitativeSoundness
