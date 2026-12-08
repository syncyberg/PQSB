/- Move the actual raw verifier and its single metadata completion inside
the physical source post phase. This is an exact program transformation;
the returned candidate, verification result and optional report survive.
Only SHA queries are embedded into the typed base interface. -/
import PQSBImprove.Security.GeneratedPhysicalTables

namespace PQSBImprove.Security.SourcePostCompletion
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash

variable {bound count : Nat} {Before After Payload Result : Type}

def rawRoute : QueryImpl (byteSpec bound) (OracleComp (SharedBaseQueries.RawSpec bound)) :=
  ⟨fun input => FullChallengeProgram.decodeMiddle <$>
    liftM ((SharedBaseQueries.RawSpec bound).query (.inl input))⟩

def rawLift (client : OracleComp (byteSpec bound) Result) :
    OracleComp (SharedBaseQueries.RawSpec bound) Result := simulateQ rawRoute client

theorem compile_lift (terminal : Input bound → Terminal) (client : OracleComp (byteSpec bound) Result) :
    OracleScript.compile terminal (rawLift client) = client := by
  induction client using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind input next ih =>
      simp only [OracleScript.compile, rawLift, simulateQ_bind, simulateQ_spec_query,
        rawRoute, OracleScript.route, bind_map_left, FullChallengeProgram.decodeMiddle_embed]
      exact bind_congr ih

theorem rawLift_bound (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) : IsTotalQueryBound (rawLift client) queries := by
  apply bounded.simulateQ_of_step
  intro input
  simp [rawRoute, IsTotalQueryBound]

abbrev Checked (bound : Nat) (After : Type) (raw : After → Bytes) (index : After → Nat) (coins : UtxoSet) :=
  (value : After) × RawCheckedMetadata.Result bound (raw value) (index value) coins

variable (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

def checked (client : OracleComp (SharedBaseQueries.RawSpec bound) After) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Checked bound After raw index coins) := do
  let value ← client
  let report ← rawLift (RawCheckedMetadata.complete large terminal pool first pub pubFits (raw value) (index value) coins)
  pure ⟨value, report⟩

attribute [local irreducible] RawCheckedMetadata.complete

theorem checked_compile (client : OracleComp (SharedBaseQueries.RawSpec bound) After) :
    OracleScript.compile terminal (checked large terminal pool first pub pubFits coins raw index client) =
      RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
        (fun value => ⟨raw value, index value⟩) (OracleScript.compile terminal client) := by
  rw [BytePrivateCompletion.complete_suffix]
  simp only [checked, OracleScript.compile, simulateQ_bind, simulateQ_pure]
  apply bind_congr
  intro value
  rw [show simulateQ (OracleScript.route terminal) (rawLift _) = _ from compile_lift terminal _]
  simp only [BytePrivateCompletion.post, map_eq_bind_pure_comp, Function.comp_def]

theorem checked_bound (client : OracleComp (SharedBaseQueries.RawSpec bound) After)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (checked large terminal pool first pub pubFits coins raw index client) (queries + 80068) := by
  apply isTotalQueryBound_bind bounded
  intro value
  exact isTotalQueryBound_bind (rawLift_bound _ 80068
    (RawCheckedMetadata.complete_budget large terminal pool first pub pubFits (raw value) (index value) coins))
    (n₂ := 0) (fun _ => by trivial)

/-- Verification depends only on the actual final candidate; the preceding
public prior and exact indexed release are retained as original data. -/
theorem client_completed (fits : blockBound pool first pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After) :
    RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
      (fun value : SourceExecution.Prior bound Before × SourceExecution.Release count Payload × After =>
        ⟨raw value.2.2, index value.2.2⟩)
      (OracleScript.compile terminal (SourceExecution.client (by omega) pool first pub fits
        contexts components pre accept nonces post)) =
      (fun result : SourceExecution.Prior bound Before × SourceExecution.Release count Payload ×
          Checked bound After raw index coins =>
        (⟨(result.1, result.2.1, result.2.2.1), result.2.2.2⟩ : RawAcceptedPrefix.Result bound
          (fun value : SourceExecution.Prior bound Before × SourceExecution.Release count Payload × After =>
            ⟨raw value.2.2, index value.2.2⟩) coins)) <$>
        OracleScript.compile terminal (SourceExecution.client (by omega) pool first pub fits
          contexts components pre accept nonces
          (fun prior released => checked large terminal pool first pub pubFits coins raw index (post prior released))) := by
  rw [BytePrivateCompletion.complete_suffix]
  simp only [SourceExecution.client, checked, OracleScript.compile, simulateQ_bind,
    simulateQ_pure, bind_assoc, pure_bind, map_bind, map_pure]
  apply bind_congr
  intro prior
  apply bind_congr
  intro released
  apply bind_congr
  intro value
  rw [show simulateQ (OracleScript.route terminal) (rawLift _) = _ from compile_lift terminal _]
  simp only [BytePrivateCompletion.post, map_eq_bind_pure_comp, Function.comp_def]

/-- An unchanged annotation of the caller's result commutes with the
verifier, while its dependent report still names exactly that candidate. -/
theorem complete_map {A B : Type} (mapResult : A → B) (raw : B → Bytes) (index : B → Nat)
    (client : OracleComp (byteSpec bound) A) :
    RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
      (fun value : B => ⟨raw value, index value⟩) (mapResult <$> client) =
      (fun result : RawAcceptedPrefix.Result bound
          (fun value : A => ⟨raw (mapResult value), index (mapResult value)⟩) coins =>
        (⟨mapResult result.1, result.2⟩ : RawAcceptedPrefix.Result bound
          (fun value : B => ⟨raw value, index value⟩) coins)) <$>
        RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
          (fun value : A => ⟨raw (mapResult value), index (mapResult value)⟩) client := by
  rw [BytePrivateCompletion.complete_suffix, BytePrivateCompletion.complete_suffix]
  simp only [bind_map_left, map_bind, BytePrivateCompletion.post, Functor.map_map]

end PQSBImprove.Security.SourcePostCompletion
