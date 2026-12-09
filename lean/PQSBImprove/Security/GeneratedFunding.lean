/- A public funding-output constructor for the generated commitment pool.
The output script uses an actual SHA reply from the same bounded raw
oracle; it is not a fixed snapshot chosen before setup. Its single query
must be accounted for in the client's public phase.

This constructs a local coin view, not a valid funding transaction or an
authenticated ledger entry. A security theorem for a fixed UTXO snapshot
cannot be specialized to this oracle-dependent snapshot by conditioning. -/
import PQSBImprove.Security.RawOracleVerifier
import PQSBImprove.Generator.Refinement

namespace PQSBImprove.Security.GeneratedFunding
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteDoubleHash ByteOracleDomains

variable {bound : Nat}

def coin (sha : Bytes → Fin 32 → UInt8) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (outpoint : Outpoint) (amount : UInt64) : Coin :=
  ⟨outpoint, ⟨amount, p2wsh sha (fullBytes pool first pub)⟩⟩

def program (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (outpoint : Outpoint) (amount : UInt64) :
    OracleComp (byteSpec bound) (Option Coin) := do
  let digest ← RawOracleVerifier.sha terminal (fullBytes pool first pub)
  pure (digest.map fun value => ⟨outpoint, ⟨amount, [0, 32] ++ List.ofFn value⟩⟩)

theorem program_bound (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (outpoint : Outpoint) (amount : UInt64) :
    IsTotalQueryBound (program terminal pool first pub outpoint amount) 1 := by
  unfold program
  exact isTotalQueryBound_bind (RawOracleVerifier.sha_bound terminal _) (n₂ := 0) (fun _ => by trivial)

theorem program_eval (tables : FullTables bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (outpoint : Outpoint) (amount : UInt64)
    (fits : (fullBytes pool first pub).length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (program tables.2 pool first pub outpoint amount) =
      some (coin (OraclePrimitives.algorithms tables).sha256 pool first pub outpoint amount) := by
  simp only [program, evalWithAnswerFn_bind, RawOracleVerifier.sha_eval tables _ fits,
    evalWithAnswerFn_pure, Option.map_some, coin, p2wsh]

theorem generated_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) (small : pub.length ≤ 75) (outpoint : Outpoint) (amount : UInt64) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (program tables.2 pool first pub outpoint amount) =
      some (coin (OraclePrimitives.algorithms tables).sha256 pool first pub outpoint amount) := by
  apply program_eval
  have size := fullBytes_length_lt pool first pub small
  omega

/-- The exact source-generated script determines the returned locking
script, including the original pool and the ordinary public-key bytes. -/
theorem source_binding (sha : Bytes → Fin 32 → UInt8) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75)
    (outpoint : Outpoint) (amount : UInt64) :
    (Generator.Source.script (Bytecode.poolBytes pool) pub (limits first)).map (p2wsh sha) =
      some (coin sha pool first pub outpoint amount).output.script := by
  rw [Generator.script_eq_fullBytes pool supported pub small]
  rfl

theorem lookup_coin (sha : Bytes → Fin 32 → UInt8) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (outpoint : Outpoint) (amount : UInt64) :
    lookup outpoint [coin sha pool first pub outpoint amount] =
      some (coin sha pool first pub outpoint amount) := by
  simp only [lookup, coin, ↓reduceIte]

end PQSBImprove.Security.GeneratedFunding
