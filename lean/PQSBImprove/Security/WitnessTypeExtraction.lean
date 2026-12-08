/- Extract the eight short-signature hash types directly from the original
witness stack. The selection program's index restoration proves that these
are the very same bytes used by every accepted ECV gate. No hash-table lookup
or supplied execution trace is needed to compute the extraction. -/
import PQSBImprove.Security.WitnessLocality

namespace PQSBImprove.Security.WitnessTypeExtraction
open Selection Segwit Encoding Transaction ECDSA

/-- Total raw-witness extraction, with the same default as traceTypes. -/
def types (witness : Stack) : Fin 8 → UInt8 := fun index =>
  (((witness[5 * index.val + 4]?).bind parseSignature).map Signature.hashType).getD 1

/-- Each frame has four items and its short signature is the fourth. -/
theorem frame_short_at {frames : List Frame} {index : Nat} {frame : Frame}
    (present : frames[index]? = some frame) (tail : Stack) :
    (frames.flatMap Frame.stack ++ tail)[4 * index + 3]? = some frame.short := by
  induction frames generalizing index with
  | nil => simp at present
  | cons head frames ih =>
    cases index with
    | zero =>
      have eq : head = frame := by simpa using present
      subst head
      rfl
    | succ index =>
      have pos : 4 * (index + 1) + 3 = (4 * index + 3) + 4 := by omega
      rw [pos]
      exact ih (by simpa using present)

/-- Static certificate for the fixed 113/422 selection schedule. -/
theorem short_survives (openings : Fin 8 → Bytes) (tags : Fin 3 → Bytes)
    (index : Fin 8) :
    restoreIndex (selectionWitnessActions openings tags) (4 * index.val + 3) =
      5 * index.val + 4 := by
  fin_cases index <;>
    norm_num [selectionWitnessActions, restoreIndex, WitnessAction.restoreIndex]

/-- Acceptance binds the short signature to its original raw-witness position. -/
theorem short_origin (trace : WitnessTrace) (environment : Environment Curve.Point)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid environment pool first pub witness)
    (index : Fin 8) (frame : Frame) (present : trace.frames[index.val]? = some frame) :
    witness[5 * index.val + 4]? = some frame.short := by
  obtain ⟨_, _, before, _, _, _, _, _, run, _, _⟩ := valid
  have origin := run.reindex (4 * index.val + 3)
  rw [short_survives, before] at origin
  exact origin.symm.trans (frame_short_at present [trace.signature])

/-- The charged metadata program can compute the accepted trace's types using
only the original witness, including arbitrary valid short hash-type bytes. -/
theorem types_eq_trace (trace : WitnessTrace) (environment : Environment Curve.Point)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid environment pool first pub witness) :
    types witness = WitnessLocality.traceTypes trace := by
  funext index
  have bound : index.val < trace.frames.length := by rw [valid.1]; exact index.isLt
  let frame := trace.frames[index.val]'bound
  have present : trace.frames[index.val]? = some frame := List.getElem?_eq_getElem bound
  have origin := short_origin trace environment pool first pub witness valid index frame present
  simp only [types, origin, Option.bind_some, WitnessLocality.traceTypes, present,
    Option.map_some, Option.getD_some, WitnessLocality.shortType]

end PQSBImprove.Security.WitnessTypeExtraction
