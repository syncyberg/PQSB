import Introspection.Retry.Game

/-! Sanity checks of the retry game on a tiny instance: messages, nonces and
    signatures are bits, there is one slot with one attempt per round, and two
    rounds. They show that the definitions are not degenerate: the signer
    retries, the rounds share the puzzle table, and the game can be won and
    lost. Nothing here is used by the theorems. -/
namespace Introspection.Retry.Sanity

/-- One slot with one attempt whose signature is `s` and whose coin is `b`. -/
def one (s b : Bool) : List (List (Attempt Unit Bool)) := [[⟨(),s,b⟩]]

/-- The first round fails, the second succeeds, and the reply carries the
    nonce of the second round. -/
example : (retrySign 2 ![(false,one true false),(true,one true true)] (fun _ _ => none)).1 =
    some (true,[((),true)]) := by decide

/-- The rounds share the table. With the same nonce and the same signature the
    second round reads the value the first round wrote, and fails as well. -/
example : (retrySign 2 ![(false,one true false),(false,one true true)] (fun _ _ => none)).1 =
    none := by decide

/-- A client that asks for a signature on `true` and then presents the released
    pairs, with the released nonce, for the message `false`. -/
def replay : Adversary Bool Bool Unit Bool :=
  .done (.request true fun r => .done ((false,(r.map Prod.fst).getD false),
    (r.map Prod.snd).getD []))

/-- It wins when every puzzle passes. -/
example : game (fun (_ : Unit) _ _ => true) [()] (fun _ => true)
    ![(false,one true false),(true,one true true)] replay = true := by decide

/-- It loses when the puzzle fails at the new message. -/
example : game (fun (_ : Unit) _ _ => true) [()] (fun x => x.1.1)
    ![(false,one true false),(true,one true true)] replay = false := by decide

/-- A signature on the signed message itself, with another nonce, is not a
    forgery. -/
example : game (fun (_ : Unit) _ _ => true) [()] (fun _ => true)
    ![(false,one true false),(true,one true true)]
    (.done (.request true fun r => .done ((true,false),(r.map Prod.snd).getD []))) = false := by
  decide

/-- After `⊥` the client continues and can still win without a signature. -/
example : game (fun (_ : Unit) _ _ => true) [()] (fun _ => true)
    ![(false,one true false),(true,one false false)]
    (.done (.request true fun r => .done ((false,false),if r.isNone then [((),true)] else []))) =
    true := by decide

end Introspection.Retry.Sanity
