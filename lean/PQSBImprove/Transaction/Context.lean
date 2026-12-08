/- Resolve the exact input outpoint against an explicit UTXO snapshot.
Ledger authenticity and unspentness are properties of the supplied snapshot;
the amount and output script used below cannot be chosen independently of it. -/
module
public import PQSBImprove.Sighash.Bounds

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

theorem outpoint_bytes_injective : Function.Injective Sighash.Outpoint.bytes := by
  intro a b same
  have hashes : List.ofFn a.txid = List.ofFn b.txid := by
    have headBytes := congrArg (List.take 32) same
    simpa [Sighash.Outpoint.bytes] using headBytes
  have indices : littleEndian 4 a.index.toNat = littleEndian 4 b.index.toNat := by
    have tailBytes := congrArg (List.drop 32) same
    simpa [Sighash.Outpoint.bytes] using tailBytes
  have fits (x : UInt32) : x.toNat < 256 ^ 4 := by
    have bound := x.toNat_lt
    norm_num at *
    exact bound
  have indexEq := UInt32.toNat_inj.mp (littleEndian_injective (fits a.index) (fits b.index) indices)
  have hashEq := List.ofFn_injective hashes
  cases a
  cases b
  simp_all

structure Coin where
  outpoint : Sighash.Outpoint
  output : Sighash.Output

/-- A finite snapshot. Lookup compares all 36 serialized outpoint bytes. -/
abbrev UtxoSet := List Coin

def lookup (key : Sighash.Outpoint) : UtxoSet → Option Coin
  | [] => none
  | coin :: rest => if coin.outpoint.bytes = key.bytes then some coin else lookup key rest

theorem lookup_sound {key : Sighash.Outpoint} {coins : UtxoSet} {coin : Coin}
    (found : lookup key coins = some coin) : coin ∈ coins ∧ coin.outpoint = key := by
  induction coins with
  | nil => simp [lookup] at found
  | cons head tail ih =>
    simp only [lookup] at found
    split at found
    next matching =>
      have same := Option.some.inj found
      subst coin
      exact ⟨by simp, outpoint_bytes_injective matching⟩
    next =>
      obtain ⟨member, same⟩ := ih found
      exact ⟨List.mem_cons_of_mem head member, same⟩

/-- Successful resolution carries the checked association. These proof fields
are derived from executable index/lookup checks, not supplied by a caller. -/
structure Resolved (tx : Sighash.Transaction) (index : Nat) (coins : UtxoSet) where
  inputBound : index < tx.inputs.length
  coin : Coin
  coinMember : coin ∈ coins
  outpointEq : coin.outpoint = tx.inputs[index].previous

def resolve (tx : Sighash.Transaction) (index : Nat) (coins : UtxoSet) :
    Option (Resolved tx index coins) :=
  if bound : index < tx.inputs.length then
    match found : lookup tx.inputs[index].previous coins with
    | none => none
    | some coin => some ⟨bound, coin, (lookup_sound found).1, (lookup_sound found).2⟩
  else none

def Resolved.context {tx : Sighash.Transaction} {index : Nat} {coins : UtxoSet}
    (resolved : Resolved tx index coins) : Sighash.Context :=
  ⟨tx, ⟨index, resolved.inputBound⟩, resolved.coin.output.value⟩

@[simp] theorem Resolved.context_tx {tx : Sighash.Transaction} {index : Nat} {coins : UtxoSet}
    (resolved : Resolved tx index coins) : resolved.context.tx = tx := rfl

@[simp] theorem Resolved.context_index {tx : Sighash.Transaction} {index : Nat} {coins : UtxoSet}
    (resolved : Resolved tx index coins) : resolved.context.inputIndex.val = index := rfl

@[simp] theorem Resolved.context_amount {tx : Sighash.Transaction} {index : Nat} {coins : UtxoSet}
    (resolved : Resolved tx index coins) : resolved.context.amount = resolved.coin.output.value := rfl

theorem Resolved.context_outpoint {tx : Sighash.Transaction} {index : Nat} {coins : UtxoSet}
    (resolved : Resolved tx index coins) : resolved.context.input.previous = resolved.coin.outpoint :=
  resolved.outpointEq.symm

theorem resolve_missing (tx : Sighash.Transaction) (index : Nat) (coins : UtxoSet)
    (missing : tx.inputs.length ≤ index) : resolve tx index coins = none := by
  simp [resolve, Nat.not_lt.mpr missing]

end PQSBImprove.Transaction
