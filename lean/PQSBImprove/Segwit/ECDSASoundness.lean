/- Complete fixed-script soundness with BIP143 messages and upstream ECV.
Concrete curve interpretation, hash implementations, and Core refinement remain open. -/
module
public import PQSBImprove.Segwit.ParsedSoundness
public import PQSBImprove.ECDSA.TransactionVerifier

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding ECDSA

attribute [local irreducible] PQSB.pairsD

variable {E : Type*} [AddCommGroup E]
  [Module (ZMod scalarOrder) E] [DecidableEq E]

/-- All four ECV facts use the same decoded keys and parsed signatures. Each
signature retains its own hash-type byte in the actual before/after suffix. -/
def ECVGate (environment : Environment E) (before after : Bytes) (limit : Nat) (frame : Frame) : Prop :=
  ∃ opening short a b pointA pointB,
    parseSignature frame.opening = some opening ∧ parseSignature frame.short = some short ∧
    parsePublicKey frame.a = some a ∧ parsePublicKey frame.b = some b ∧
    opening.InRange ∧ short.InRange ∧
    environment.decodeKey a = some pointA ∧ environment.decodeKey b = some pointB ∧
    PQSB.ECV environment.generator environment.xcoord pointA
      (environment.message before opening.hashType) opening.r opening.s ∧
    PQSB.ECV environment.generator environment.xcoord pointB
      (environment.message before short.hashType) short.r short.s ∧
    PQSB.ECV environment.generator environment.xcoord pointB
      (environment.message after opening.hashType) opening.r opening.s ∧
    PQSB.ECV environment.generator environment.xcoord pointA
      (environment.message after short.hashType) short.r short.s ∧
    PQSB.derLen short.r + PQSB.derLen short.s + 7 = limit ∧
    (short.r, short.s) ∈ PQSB.pairsD scalarOrder limit

theorem ParsedGate.ecv {environment : Environment E} {before after : Bytes} {limit : Nat} {frame : Frame}
    (checks : ParsedGate environment.backend before after limit frame) :
    ECVGate environment before after limit frame := by
  obtain ⟨opening, short, a, b, openingParsed, shortParsed, aParsed, bParsed,
    openingRange, shortRange, first, second, third, fourth, size, pair⟩ := checks
  obtain ⟨pointA, aDecoded, firstECV⟩ := (environment.verify_iff _ _ _).mp first
  obtain ⟨pointB, bDecoded, secondECV⟩ := (environment.verify_iff _ _ _).mp second
  obtain ⟨pointB', bDecoded', thirdECV⟩ := (environment.verify_iff _ _ _).mp third
  obtain ⟨pointA', aDecoded', fourthECV⟩ := (environment.verify_iff _ _ _).mp fourth
  have aEq := Option.some.inj (aDecoded'.symm.trans aDecoded)
  have bEq := Option.some.inj (bDecoded'.symm.trans bDecoded)
  subst pointA' pointB'
  exact ⟨opening, short, a, b, pointA, pointB, openingParsed, shortParsed, aParsed, bParsed,
    openingRange, shortRange, aDecoded, bDecoded, firstECV, secondECV, thirdECV, fourthECV, size, pair⟩

inductive ECVGates (environment : Environment E) (tail : Bytes) : List Nat → Bytes → List Frame → Prop
  | nil (before : Bytes) : ECVGates environment tail [] before []
  | cons {limit : Nat} {limits : List Nat} {before : Bytes} {frame : Frame} {frames : List Frame}
      (head : ECVGate environment before (afterContext limits tail) limit frame)
      (rest : ECVGates environment tail limits (afterContext limits tail) frames) :
      ECVGates environment tail (limit :: limits) before (frame :: frames)

theorem ParsedGates.ecv {environment : Environment E} {tail before : Bytes} {limits : List Nat} {frames : List Frame}
    (checks : ParsedGates environment.backend tail limits before frames) :
    ECVGates environment tail limits before frames := by
  induction checks with
  | nil => exact .nil _
  | cons head _ ih => exact .cons head.ecv ih

/-- This theorem replaces the arbitrary signature hook with explicit message
construction and ECDSA operations. Its curve/hash/decoder parameters are still
semantic interfaces, not a verified implementation of secp256k1 or Bitcoin Core. -/
theorem ecv_full_script_sound (environment : Environment E)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubSize : pub.length ≤ 75) (witness : Stack)
    (accepted : accepts environment.backend.crypto (fullBytes pool first pub) witness = true) :
    ∃ beforeGates frames signature w es ts rest selectedStack raws,
      frames.length = 8 ∧ witness.length = 44 ∧
      beforeGates = frames.flatMap Frame.stack ++ [signature] ∧
      ECVGates environment (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      SpendSignature environment (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) signature pub ∧
      Eval ScriptNum.codec environment.backend.crypto.hash
        (Bytecode.signatureSemantics (environment.backend.crypto.atContext (fullBytes pool first pub))
          (environment.backend.key_length _))
        (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) selectedStack ∧
      Execution ScriptNum.decode environment.backend.crypto.hash selectionProgram (Bytecode.poolBytes pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest) ∧
      WitnessRun environment.backend.crypto.hash (selectionWitnessActions es ts) witness beforeGates ∧
      OpeningsBound environment.backend.crypto.hash witness frames es ∧ TagsBound environment.backend.crypto.hash witness ts := by
  obtain ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, witnessLength, stackEq, gates, ordinary, evaluation, execution, model, trace, openings, tags⟩ :=
    parsed_full_script_sound environment.backend pool supported pub pubSize witness accepted
  exact ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, witnessLength, stackEq, gates.ecv, spendSignature_of_verified environment ordinary,
    evaluation, execution, model, trace, openings, tags⟩

end PQSBImprove.Segwit
