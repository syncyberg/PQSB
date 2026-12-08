/- The base adversary extracts its witness directly from the actual raw
transaction and selected input. Parsing is pure: no verifier rerun, extra
hash query, hidden proof payload or metadata oracle is used by this adapter.
Acceptance evidence identifies the same extracted witness outside the
already explicit differing-script collision branch. -/
import PQSBImprove.Security.RawAcceptedPrefix
import PQSBImprove.Security.WitnessBaseReduction

namespace PQSBImprove.Security.RawWitnessAdapter
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteDoubleHash ByteOracleDomains

def extract (raw : Bytes) (index : Nat) (coins : UtxoSet) : Stack :=
  match prepare raw index coins with
  | none => []
  | some prepared => match splitWitness prepared.wire with
    | none => []
    | some (_, witness) => witness

theorem extract_wire (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared)
    (script : Bytes) (witness : Stack) (wire : prepared.wire = witness.reverse ++ [script]) :
    extract raw index coins = witness := by
  have split := (splitWitness_eq_some_iff prepared.wire script witness).mpr wire
  simp only [extract, found, split]

variable {bound : Nat} {Value : Type}

def output (pool : Bytecode.CommitmentPool) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (value : Value) : WitnessBaseReduction.Output :=
  ⟨pool, extract (candidate value).raw (candidate value).index coins⟩

def program (pool : Bytecode.CommitmentPool) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) : WitnessBaseReduction.Program bound :=
  output pool coins candidate <$> client

theorem program_eval (pool : Bytecode.CommitmentPool) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (program pool coins candidate client) =
      output pool coins candidate (evalWithAnswerFn (QueryImpl.ofFn oracle) client) :=
  evalWithAnswerFn_map _ _ _

theorem program_bound (pool : Bytecode.CommitmentPool) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program pool coins candidate client) queries :=
  (isQueryBound_map_iff _ _ _ _ _).mpr bounded

/-- The actual checked report fixes the pure parse result. This lemma
uses the report only in the proof, never as adapter input. -/
theorem evidence_witness (tables : FullTables bound) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (result : RawAcceptedPrefix.Result bound candidate coins)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate result) :
    extract (candidate proof.original).raw (candidate proof.original).index coins = proof.reported.witness :=
  extract_wire _ _ _ proof.reported.prepared proof.prepared _ proof.reported.witness proof.wire

/-- Complete acceptance recovery and the public adapter consume the same
raw client result. The checker/completion suffix is not reexecuted by the
base adversary, so its query budget is unchanged. -/
theorem completed_output (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate
          (OracleScript.compile tables.2 client)))) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (program pool coins candidate client) =
      ⟨pool, proof.reported.witness⟩ := by
  have returned := (RawAcceptedPrefix.original_result large tables pool first pub pubFits coins
    candidate (OracleScript.compile tables.2 client)).symm.trans
      (congrArg Sigma.fst proof.returned)
  simp only [OracleScript.compile_eval] at returned
  calc
    _ = output pool coins candidate (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client) :=
      program_eval pool coins candidate client _
    _ = output pool coins candidate proof.original := congrArg (output pool coins candidate) returned
    _ = ⟨pool, proof.reported.witness⟩ := congrArg
      (fun witness => ({ pool := pool, witness := witness } : WitnessBaseReduction.Output))
      (evidence_witness tables references first pub coins candidate _ proof)

end PQSBImprove.Security.RawWitnessAdapter
