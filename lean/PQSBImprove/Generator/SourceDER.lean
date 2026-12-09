/- Source parse_der with checked indexing, truncating slices and the final
negative-index byte read. Consecutive checked index reads are represented
by list patterns; missing indices return none, including caught IndexError.
The source has no 73-byte cap. The reference cap is retained explicitly and
is subsequently derived for accepted in-range scalar values. All final
hash-type bytes remain unrestricted; no Python VM equivalence is asserted. -/
import PQSBImprove.Generator.SourceSerialization

namespace PQSBImprove.Generator.SourceDER
open Selection Encoding

def canonicalSource : Bytes → Bool
  | [] => false
  | first :: [] => decide (first.toNat &&& 128 = 0)
  | first :: second :: _ =>
      decide (first.toNat &&& 128 = 0 ∧ (first ≠ 0 ∨ second.toNat &&& 128 ≠ 0))

theorem high_bit : ∀ byte : UInt8, byte.toNat &&& 128 = 0 ↔ byte.toNat < 128 := by
  decide +kernel

theorem canonical_eq (bytes : Bytes) : canonicalSource bytes = canonical bytes := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
      cases rest with
      | nil => simp [canonicalSource, canonical, high_bit]
      | cons second rest =>
          simp only [canonicalSource, canonical, ← Bool.decide_and, high_bit]
          apply decide_eq_decide.mpr
          simp only [ne_eq, high_bit, not_lt]

/-- The two source length equalities are integer equations; these natural
forms do not turn negative short-input differences into truncated zeros. -/
theorem outer_length (size : UInt8) (length : Nat) :
    size.toNat + 3 = length ↔ (size.toNat : Int) = (length : Int) - 3 := by omega

theorem inner_length (r s : UInt8) (length : Nat) :
    7 + r.toNat + s.toNat = length ↔
      (6 : Int) + r.toNat + s.toNat = (length : Int) - 1 := by omega

/-- Reads 0..3, then 4+lr and 5+lr are checked patterns; take/drop retains
Python's truncating nonnegative slices. getLast? is the source sig[-1]. -/
def parse : Bytes → Option Signature
  | marker :: total :: rMarker :: rLength :: body =>
      if marker = 0x30 ∧ total.toNat + 3 = body.length + 4 ∧ rMarker = 2 then
        let r := body.take rLength.toNat
        match body.drop rLength.toNat with
        | sMarker :: sLength :: tail =>
            let s := tail.take sLength.toNat
            if sMarker = 2 ∧ 7 + rLength.toNat + sLength.toNat = body.length + 4 ∧
                canonicalSource r = true ∧ canonicalSource s = true then
              ((marker :: total :: rMarker :: rLength :: body).getLast?).map (fun hashType => ⟨r, s, hashType⟩)
            else none
        | _ => none
      else none
  | _ => none

/-- The externally returned numeric tuple, keeping the same unrestricted
last byte, is exactly the source int.from_bytes interpretation. -/
def parseDER (bytes : Bytes) : Option (Nat × Nat × UInt8) :=
  (parse bytes).map fun signature => (signature.r, signature.s, signature.hashType)

private theorem split_read {A : Type} (body : List A) (n : Nat) {head next : A} {tail : List A}
    (read : body.drop n = head :: next :: tail) :
    (body.take n).length = n ∧ body = body.take n ++ head :: next :: tail := by
  have length := congrArg List.length read
  simp only [List.length_drop, List.length_cons] at length
  refine ⟨by rw [List.length_take]; omega, ?_⟩
  rw [← read, List.take_append_drop]

private theorem split_last {A : Type} (tail : List A) (n : Nat) (length : tail.length = n + 1) :
    ∃ last, tail = tail.take n ++ [last] ∧ (tail.take n).length = n := by
  have one : (tail.drop n).length = 1 := by simp [length]
  obtain ⟨last, atEnd⟩ := List.length_eq_one_iff.mp one
  exact ⟨last, by rw [← atEnd, List.take_append_drop], by simp [length]⟩

/-- Successful source parsing reconstructs the original bytes, canonical
integer payloads and exact lengths. The one-byte outer length yields 258,
not the separate Bitcoin reference 73-byte limit. -/
theorem parse_sound {bytes : Bytes} {signature : Signature}
    (returned : parse bytes = some signature) :
    bytes = signature.bytes ∧ canonical signature.rBytes = true ∧ canonical signature.sBytes = true ∧
      bytes.length = signature.rBytes.length + signature.sBytes.length + 7 ∧
      9 ≤ bytes.length ∧ bytes.length ≤ 258 := by
  cases bytes with
  | nil => contradiction
  | cons marker bytes =>
    cases bytes with
    | nil => contradiction
    | cons total bytes =>
      cases bytes with
      | nil => contradiction
      | cons rMarker bytes =>
        cases bytes with
        | nil => contradiction
        | cons rLength body =>
          simp only [parse] at returned
          split at returned
          next header =>
            cases suffix : body.drop rLength.toNat with
            | nil => simp only [suffix] at returned; contradiction
            | cons sMarker rest =>
              cases rest with
              | nil => simp only [suffix] at returned; contradiction
              | cons sLength tail =>
                simp only [suffix] at returned
                split at returned
                next valid =>
                  have first := split_read body rLength.toNat suffix
                  have tailLength : tail.length = sLength.toNat + 1 := by
                    have length := congrArg List.length first.2
                    simp only [List.length_append, first.1, List.length_cons] at length
                    omega
                  obtain ⟨last, tailEq, secondLength⟩ := split_last tail sLength.toNat tailLength
                  have bodyEq : body = body.take rLength.toNat ++ [sMarker, sLength] ++ tail.take sLength.toNat ++ [last] := by
                    refine first.2.trans ?_
                    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
                      congrArg (fun rest => body.take rLength.toNat ++ sMarker :: sLength :: rest) tailEq
                  have whole : marker :: total :: rMarker :: rLength :: body =
                      [marker, total, rMarker, rLength] ++ body.take rLength.toNat ++
                        [sMarker, sLength] ++ tail.take sLength.toNat ++ [last] := by
                    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
                      congrArg (fun rest => [marker, total, rMarker, rLength] ++ rest) bodyEq
                  have lastEq : (marker :: total :: rMarker :: rLength :: body).getLast? = some last := by
                    rw [whole]
                    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
                  rw [lastEq, Option.map_some] at returned
                  cases returned
                  have rValid : canonical (body.take rLength.toNat) = true := by simpa only [canonical_eq] using valid.2.2.1
                  have sValid : canonical (tail.take sLength.toNat) = true := by simpa only [canonical_eq] using valid.2.2.2
                  have rPositive := List.length_pos_iff.mpr (canonical_nonempty rValid)
                  have sPositive := List.length_pos_iff.mpr (canonical_nonempty sValid)
                  have totalBound := total.toNat_lt
                  have size : rLength.toNat + sLength.toNat + 4 = total.toNat := by omega
                  refine ⟨?_, rValid, sValid, ?_, ?_, ?_⟩
                  · refine whole.trans ?_
                    simp only [Signature.bytes, integerBytes, first.1, secondLength, size,
                      UInt8.ofNat_toNat, header.1, header.2.2, valid.1,
                      List.cons_append, List.nil_append, List.append_assoc]
                  · simp only [List.length_cons]
                    omega
                  · simp only [List.length_cons]
                    omega
                  · simp only [List.length_cons]
                    omega
                next => contradiction
          next => contradiction

/-- Re-encoding a source-canonical payload returns that exact payload whenever
its one-byte total length is representable. -/
theorem parse_bytes (signature : Signature)
    (rValid : canonical signature.rBytes = true) (sValid : canonical signature.sBytes = true)
    (bounded : signature.rBytes.length + signature.sBytes.length + 4 < 256) :
    parse signature.bytes = some signature := by
  have rBound : signature.rBytes.length < 256 := by omega
  have sBound : signature.sBytes.length < 256 := by omega
  have outer : (UInt8.ofNat (signature.rBytes.length + signature.sBytes.length + 4)).toNat =
      signature.rBytes.length + signature.sBytes.length + 4 := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded]
  have rLength : (UInt8.ofNat signature.rBytes.length).toNat = signature.rBytes.length := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt rBound]
  have sLength : (UInt8.ofNat signature.sBytes.length).toNat = signature.sBytes.length := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt sBound]
  simp only [Signature.bytes, integerBytes, List.cons_append, List.nil_append,
    List.append_assoc, parse, outer, rLength, List.length_append, List.length_cons,
    List.length_nil]
  simp only [show signature.rBytes.length + signature.sBytes.length + 4 + 3 =
    signature.rBytes.length + (signature.sBytes.length + 1 + 1 + 1) + 4 by omega,
    and_self, ↓reduceIte, List.drop_left, List.take_left, sLength, canonical_eq,
    rValid, sValid]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨signature.hashType, ?_, by cases signature; rfl⟩
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    (show ([UInt8.ofNat signature.rBytes.length] ++ signature.rBytes ++
      [2, UInt8.ofNat signature.sBytes.length] ++ signature.sBytes ++ [signature.hashType]).getLast? =
        some signature.hashType by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or])

/-- On the reference's explicit length domain the parsers return identical
canonical integer bytes and the same unrestricted hash-type byte. -/
theorem reference_of_bounded {bytes : Bytes} {signature : Signature}
    (parsed : parse bytes = some signature) (bounded : bytes.length ≤ 73) :
    parseSignature bytes = some signature := by
  obtain ⟨same, rValid, sValid, length, minimum, _⟩ := parse_sound parsed
  rw [same]
  exact ReferenceKeys.parseSignature_bytes signature rValid sValid (by omega) (by omega)

theorem source_of_reference {bytes : Bytes} {signature : Signature}
    (parsed : parseSignature bytes = some signature) : parse bytes = some signature := by
  obtain ⟨same, rValid, sValid, length, _, maximum⟩ := parseSignature_sound parsed
  rw [same]
  exact parse_bytes signature rValid sValid (by omega)

/-- The scalar guard derives the omitted 73-byte limit; it is not assumed
from a successful source parse alone. -/
theorem length_of_range {bytes : Bytes} {signature : Signature}
    (parsed : parse bytes = some signature) (range : signature.InRange) : bytes.length ≤ 73 := by
  obtain ⟨_, rValid, sValid, length, _, _⟩ := parse_sound parsed
  have rMax := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel)
    signature.r range.1 range.2.1
  have sMax := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel)
    signature.s range.2.2.1 range.2.2.2
  rw [Signature.r, canonical_derLen rValid] at rMax
  rw [Signature.s, canonical_derLen sValid] at sMax
  omega

theorem reference_of_range {bytes : Bytes} {signature : Signature}
    (parsed : parse bytes = some signature) (range : signature.InRange) :
    parseSignature bytes = some signature :=
  reference_of_bounded parsed (length_of_range parsed range)

/-- Exact parser agreement after the verifier's scalar guard, for arbitrary
input bytes including caught indexing failures. -/
theorem accepted_iff (bytes : Bytes) (signature : Signature) :
    (parse bytes = some signature ∧ signature.InRange) ↔
      (parseSignature bytes = some signature ∧ signature.InRange) :=
  ⟨fun good => ⟨reference_of_range good.1 good.2, good.2⟩,
    fun good => ⟨source_of_reference good.1, good.2⟩⟩

end PQSBImprove.Generator.SourceDER
