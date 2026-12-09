/- A spending event defined from the actual raw transaction and optional
released BIP143 context. Distinct inputs are checked on those same bytes.
The excluded legitimate branch is exact context reuse, not witness-byte
reuse. This predicate does not certify ledger authenticity or full consensus
validity, and its exclusion must be part of the claimed forgery event. -/
import PQSBImprove.Security.RawAcceptedPrefix
import PQSBImprove.Transaction.UniqueInputs

namespace PQSBImprove.Security.SpendingNovelty
open Selection Segwit Sighash Transaction

/-- An auditable restriction of the accepted-spend event. A parsed spend
must have distinct input outpoints and differ from the released context. -/
def Fresh (raw : Bytes) (index : Nat) (coins : UtxoSet) (released : Option Context) : Prop :=
  ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧ UniqueInputs.rawCheck raw = true ∧
      ∀ context, released = some context → prepared.context ≠ context

/-- Parsing is deterministic, so the security event constrains the same
prepared context supplied by the actual acceptance proof. -/
theorem prepared {raw : Bytes} {index : Nat} {coins : UtxoSet} {released : Option Context}
    (fresh : Fresh raw index coins released) (actual : Prepared raw index coins)
    (found : prepare raw index coins = some actual) :
    UniqueInputs.check actual.context.tx = true ∧
      ∀ context, released = some context → actual.context ≠ context := by
  obtain ⟨original, parsed, checked, different⟩ := fresh
  have same := Option.some.inj (parsed.symm.trans found)
  subst original
  exact ⟨UniqueInputs.prepared_check actual checked, different⟩

/-- Without a release, freshness requires precisely parsing and the
explicit distinct-input check. It adds no artificial released target. -/
theorem idle_iff (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    Fresh raw index coins none ↔
      (∃ prepared : Prepared raw index coins, prepare raw index coins = some prepared) ∧
        UniqueInputs.rawCheck raw = true := by
  constructor
  · rintro ⟨prepared, found, checked, _⟩
    exact ⟨⟨prepared, found⟩, checked⟩
  · rintro ⟨⟨prepared, found⟩, checked⟩
    exact ⟨prepared, found, checked, fun _ impossible => by cases impossible⟩

/-- The actual completed report consumes freshness at the caller's raw
bytes, never at a separately supplied transaction or context. -/
theorem evidence {bound : Nat} {Value : Type}
    {tables : ByteOracleDomains.FullTables bound} {references : Fin 113 → ReferenceOpening}
    {first : Nat} {pub : Bytes} {coins : UtxoSet} {candidate : Value → RawAcceptedPrefix.Candidate}
    {result : RawAcceptedPrefix.Result bound candidate coins} {released : Option Context}
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate result)
    (fresh : Fresh (candidate result.1).raw (candidate result.1).index coins released) :
    UniqueInputs.check proof.reported.prepared.context.tx = true ∧
      ∀ context, released = some context → proof.reported.prepared.context ≠ context := by
  have original : result.1 = proof.original := congrArg Sigma.fst proof.returned
  rw [original] at fresh
  exact prepared fresh proof.reported.prepared proof.prepared

/-- Once freshness is part of the event, the two legitimate/invalid
branches are excluded using the exact decoded report. -/
theorem eliminate {raw : Bytes} {index : Nat} {coins : UtxoSet} {context : Context}
    {Left Right : Prop} (actual : Prepared raw index coins)
    (found : prepare raw index coins = some actual) (fresh : Fresh raw index coins (some context))
    (classified : Left ∨ UniqueInputs.check actual.context.tx ≠ true ∨ actual.context = context ∨ Right) :
    Left ∨ Right := by
  have facts := prepared fresh actual found
  rcases classified with base | duplicate | reused | counted
  · exact Or.inl base
  · exact False.elim (duplicate facts.1)
  · exact False.elim (facts.2 context rfl reused)
  · exact Or.inr counted

end PQSBImprove.Security.SpendingNovelty
