/- Complete script soundness with concrete parsing and upstream DER length bounds. -/
module
public import PQSBImprove.Encoding.ParsedCrypto

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding

-- Use the proved membership characterization without enumerating the interval.
attribute [local irreducible] PQSB.pairsD

def ParsedGate (backend : Backend) (before after : Bytes) (limit : Nat) (frame : Frame) : Prop :=
  ∃ opening short a b,
    parseSignature frame.opening = some opening ∧ parseSignature frame.short = some short ∧
    parsePublicKey frame.a = some a ∧ parsePublicKey frame.b = some b ∧
    opening.InRange ∧ short.InRange ∧
    backend.verify before opening a = true ∧ backend.verify before short b = true ∧
    backend.verify after opening b = true ∧ backend.verify after short a = true ∧
    PQSB.derLen short.r + PQSB.derLen short.s + 7 = limit ∧
    (short.r, short.s) ∈ PQSB.pairsD scalarOrder limit

theorem GateChecks.parsed {backend : Backend} {before after : Bytes} {limit : Nat} {frame : Frame}
    (checks : GateChecks backend.crypto before after limit frame) : ParsedGate backend before after limit frame := by
  obtain ⟨opening, a, openingParsed, aParsed, openingRange, first⟩ :=
    (backend.verify_iff _ _ _).mp checks.opening_before
  obtain ⟨short, b, shortParsed, bParsed, shortRange, second⟩ :=
    (backend.verify_iff _ _ _).mp checks.short_before
  obtain ⟨opening', b', openingParsed', bParsed', _, third⟩ :=
    (backend.verify_iff _ _ _).mp checks.opening_after
  obtain ⟨short', a', shortParsed', aParsed', _, fourth⟩ :=
    (backend.verify_iff _ _ _).mp checks.short_after
  have openingEq := Option.some.inj (openingParsed'.symm.trans openingParsed)
  have shortEq := Option.some.inj (shortParsed'.symm.trans shortParsed)
  have aEq := Option.some.inj (aParsed'.symm.trans aParsed)
  have bEq := Option.some.inj (bParsed'.symm.trans bParsed)
  subst opening' short' a' b'
  have pair := @signature_in_pairs frame.short short limit shortParsed shortRange checks.short_size
  exact ⟨opening, short, a, b, openingParsed, shortParsed, aParsed, bParsed,
    openingRange, shortRange, first, second, third, fourth,
    (parseSignature_derLen shortParsed).trans checks.short_size,
    pair⟩

inductive ParsedGates (backend : Backend) (tail : Bytes) : List Nat → Bytes → List Frame → Prop
  | nil (before : Bytes) : ParsedGates backend tail [] before []
  | cons {limit : Nat} {limits : List Nat} {before : Bytes} {frame : Frame} {frames : List Frame}
      (head : ParsedGate backend before (afterContext limits tail) limit frame)
      (rest : ParsedGates backend tail limits (afterContext limits tail) frames) :
      ParsedGates backend tail (limit :: limits) before (frame :: frames)

theorem GatesChecks.parsed {backend : Backend} {tail before : Bytes} {limits : List Nat} {frames : List Frame}
    (checks : GatesChecks backend.crypto tail limits before frames) : ParsedGates backend tail limits before frames := by
  induction checks with
  | nil => exact .nil _
  | cons head _ ih => exact .cons head.parsed ih

/-- The length interfaces are now proved by the concrete parsers and typed hash
result. Backend verification is still a parameter, not an ECV or Core theorem. -/
theorem parsed_full_script_sound (backend : Backend)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubSize : pub.length ≤ 75) (witness : Stack)
    (accepted : accepts backend.crypto (fullBytes pool first pub) witness = true) :
    ∃ beforeGates frames signature w es ts rest selectedStack raws,
      frames.length = 8 ∧ witness.length = 44 ∧
      beforeGates = frames.flatMap Frame.stack ++ [signature] ∧
      ParsedGates backend (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      Verified backend (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) signature pub ∧
      Eval ScriptNum.codec backend.crypto.hash
        (Bytecode.signatureSemantics (backend.crypto.atContext (fullBytes pool first pub)) (backend.key_length _))
        (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) selectedStack ∧
      Execution ScriptNum.decode backend.crypto.hash selectionProgram (Bytecode.poolBytes pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest) ∧
      WitnessRun backend.crypto.hash (selectionWitnessActions es ts) witness beforeGates ∧
      OpeningsBound backend.crypto.hash witness frames es ∧ TagsBound backend.crypto.hash witness ts := by
  obtain ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, witnessLength, stackEq, gates, ordinary, evaluation, execution, _, model, trace, openings, tags⟩ :=
    full_script_bound backend.crypto backend.hash_size backend.key_length pool supported pub pubSize witness accepted
  exact ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, witnessLength, stackEq, gates.parsed, (backend.verify_iff _ _ _).mp ordinary,
    evaluation, execution, model, trace, openings, tags⟩

end PQSBImprove.Segwit
