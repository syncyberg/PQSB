/- Native witness-v0 P2WSH envelope checks and wire-stack interpretation.
This formal reference checker is not an assumed refinement of Core's C++ code. -/
module
public import PQSBImprove.Segwit.CurveSoundness

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

def p2wsh (sha256 : Hash256) (script : Bytes) : Bytes :=
  [0, 32] ++ List.ofFn (sha256 script)

@[simp] theorem p2wsh_length (sha256 : Hash256) (script : Bytes) :
    (p2wsh sha256 script).length = 34 := by simp [p2wsh]

theorem p2wsh_eq_iff (sha256 : Hash256) (a b : Bytes) :
    p2wsh sha256 a = p2wsh sha256 b ↔ sha256 a = sha256 b := by
  simp only [p2wsh, List.cons_append, List.nil_append, List.cons.injEq,
    true_and, List.ofFn_inj]

/-- Bitcoin serializes the witness bottom first and places the script last.
The existing script interpreter represents its operand stack top first. -/
def splitWitness (wire : List Bytes) : Option (Bytes × Stack) :=
  match wire.reverse with
  | [] => none
  | script :: stack => some (script, stack)

theorem splitWitness_eq_some_iff (wire : List Bytes) (script : Bytes) (stack : Stack) :
    splitWitness wire = some (script, stack) ↔ wire = stack.reverse ++ [script] := by
  constructor
  · intro found
    unfold splitWitness at found
    cases reversed : wire.reverse with
    | nil => simp [reversed] at found
    | cons head tail =>
      simp only [reversed, Option.some.injEq, Prod.mk.injEq] at found
      rcases found with ⟨rfl, rfl⟩
      have same := congrArg List.reverse reversed
      simpa using same
  · rintro rfl
    simp [splitWitness]

def NativeChecks (sha256 : Hash256) (scriptSig lockingScript script : Bytes) (stack : Stack) : Prop :=
  scriptSig = [] ∧ lockingScript = p2wsh sha256 script ∧ script.length ≤ 10000 ∧
    ∀ item ∈ stack, item.length ≤ 520

instance (sha256 : Hash256) (scriptSig lockingScript script : Bytes) (stack : Stack) :
    Decidable (NativeChecks sha256 scriptSig lockingScript script stack) := by
  unfold NativeChecks
  infer_instance

def verifyNative (sha256 : Hash256) (crypto : Segwit.Crypto)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) : Bool :=
  match splitWitness wire with
  | none => false
  | some (script, stack) =>
      decide (NativeChecks sha256 scriptSig lockingScript script stack) && Segwit.accepts crypto script stack

theorem verifyNative_iff (sha256 : Hash256) (crypto : Segwit.Crypto)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) :
    verifyNative sha256 crypto scriptSig lockingScript wire = true ↔
      ∃ script stack, wire = stack.reverse ++ [script] ∧
        NativeChecks sha256 scriptSig lockingScript script stack ∧ Segwit.accepts crypto script stack = true := by
  unfold verifyNative
  cases found : splitWitness wire with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro script stack wireEq
    have someEq := (splitWitness_eq_some_iff wire script stack).mpr wireEq
    rw [found] at someEq
    contradiction
  | some pair =>
    rcases pair with ⟨script, stack⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨checked, accepted⟩
      exact ⟨script, stack, (splitWitness_eq_some_iff _ _ _).mp found, checked, accepted⟩
    · rintro ⟨script', stack', wireEq, checked, accepted⟩
      have same := Option.some.inj (found.symm.trans ((splitWitness_eq_some_iff _ _ _).mpr wireEq))
      cases same
      exact ⟨checked, accepted⟩

/-- A concrete collision event, not an impossible global injectivity axiom. -/
def HashCollision (hash : Hash256) (a b : Bytes) : Prop := a ≠ b ∧ hash a = hash b

/-- Matching a P2WSH output binds the expected script or exposes a collision.
This split is necessary even with a concrete SHA256 implementation. -/
theorem native_expected_script_or_collision (sha256 : Hash256) (crypto : Segwit.Crypto)
    (expected scriptSig : Bytes) (wire : List Bytes)
    (accepted : verifyNative sha256 crypto scriptSig (p2wsh sha256 expected) wire = true) :
    (∃ (actual : Bytes) (stack : Stack), wire = stack.reverse ++ [actual] ∧
        actual.length ≤ 10000 ∧ scriptSig = [] ∧ HashCollision sha256 expected actual) ∨
      ∃ stack : Stack, wire = stack.reverse ++ [expected] ∧
        NativeChecks sha256 scriptSig (p2wsh sha256 expected) expected stack ∧
        Segwit.accepts crypto expected stack = true := by
  obtain ⟨actual, stack, wireEq, checked, ran⟩ := (verifyNative_iff _ _ _ _ _).mp accepted
  by_cases same : expected = actual
  · subst actual
    exact Or.inr ⟨stack, wireEq, checked, ran⟩
  · exact Or.inl ⟨actual, stack, wireEq, checked.2.2.1, checked.1,
      same, (p2wsh_eq_iff _ _ _).mp checked.2.1⟩

end PQSBImprove.Transaction
