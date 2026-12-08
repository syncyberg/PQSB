/- The causal-prefix exceptions have a single bound in the actual raw SHA
experiment, including private coins, repeated inputs, and 32-byte inputs.
No independence between the prediction and collision events is required.
This is a classical finite random-oracle statement, not a claim that the
concrete SHA implementation is an information-theoretic random function. -/
import PQSBImprove.Security.PastInputPrediction
import PQSBImprove.Security.RawCollisionBound

namespace PQSBImprove.Security.CausalBadBound
open OracleComp OracleSpec Selection TypedHashChain ByteDoubleHash
open scoped ENNReal

def Bad {bound : Nat} (log : QueryLog (byteSpec bound)) : Prop :=
  PastInputPrediction.Prediction bytes log ∨ ObservedCompletion.RawCollision log

noncomputable def charge (bound queries : Nat) : ℝ≥0∞ :=
  queries * (queries * SelfEmbedding.charge bound) +
    ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))

theorem deterministic_bound {bound : Nat} {Result : Type}
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
      Bad (tableQueryLog client table)] ≤ charge bound queries := by
  unfold Bad charge
  refine (prEvent_or_le _ _ _).trans (add_le_add
    (PastInputPrediction.deterministic_bound bytes bound bytes_bound client queries bounded) ?_)
  simpa only [RawCollisionBound.Collision, ObservedCompletion.RawCollision,
    middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    RawCollisionBound.deterministic_bound client queries bounded

/-- Private sampling preserves the full returned result and ordered raw
query receipts. The two exceptional events are charged in that same law. -/
theorem private_bound {bound : Nat} {Result : Type}
    (client : OracleComp (unifSpec + byteSpec bound) Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      Bad (PrivateQueryBound.flatLog result.2)] ≤ charge bound queries := by
  unfold Bad charge
  let game := do
    let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
  have union := prEvent_or_le game
    (fun result => PastInputPrediction.Prediction bytes (PrivateQueryBound.flatLog result.2))
    (fun result => ObservedCompletion.RawCollision (PrivateQueryBound.flatLog result.2))
  simp only [game, prEvent_norm] at union
  exact union.trans (add_le_add
    (PastInputPrediction.raw_private_bound client queries bounded)
    (RawCollisionBound.raw_private_bound client queries bounded))

/-- Appending the 25 witness and three ALL-component digests costs at most
56 raw accesses. The original client's complete result is unchanged by the
completion; neither the raw bound nor the history is supplied as a premise. -/
theorem completed_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
      Bad (tableQueryLog (WitnessLocality.shaComplete enough requested client) table)] ≤
        charge bound (queries + 56) :=
  deterministic_bound _ (queries + 56)
    (ComponentCompletion.completion_bound enough requested client queries 28 bounded length)

/-- An arbitrary event that is established on the causal good branch loses
only the displayed charge. The good event may retain the complete result and
log; it need not be independent of either exceptional event. -/
theorem event_le {bound : Nat} {Result : Type}
    (client : OracleComp (unifSpec + byteSpec bound) Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (event good : Result × QueryLog (byteSpec bound) → Prop)
    (included : ∀ result log, event (result, log) → good (result, log) ∨ Bad log) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      event (result.1, PrivateQueryBound.flatLog result.2)] ≤
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      good (result.1, PrivateQueryBound.flatLog result.2)] + charge bound queries := by
  let game := do
    let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
  have inclusion := prEvent_mono game
    (fun result => event (result.1, PrivateQueryBound.flatLog result.2))
    (fun result => good (result.1, PrivateQueryBound.flatLog result.2) ∨
      Bad (PrivateQueryBound.flatLog result.2))
    (fun result accepted => included _ _ accepted)
  have union := inclusion.trans (prEvent_or_le game
    (fun result => good (result.1, PrivateQueryBound.flatLog result.2))
    (fun result => Bad (PrivateQueryBound.flatLog result.2)))
  simp only [game, prEvent_norm] at union
  exact union.trans (add_le_add le_rfl (private_bound client queries bounded))

end PQSBImprove.Security.CausalBadBound
