/- Candidate uniqueness for the pinned TagLock signer. The generated 226
signed scalars have pairwise circular gaps greater than twice the largest
short-signature radius. This file retains integer digest subtraction,
modulo reduction, both signs, and the source's exact-length lower bound.
It does not assume a distribution of challenges or a search simulator. -/
module
public import PQSBImprove.Generator.KeyMaterial
public import PQSB.Distance

@[expose] public section
namespace PQSBImprove.Generator.UniqueSigning
open KeyMaterial Encoding Finset

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩

abbrev Candidate := Bool × Cell

/-- The source's sign flag: false is +1 and true is -1. -/
def signedInt (negative : Bool) (scalar : Nat) : Int :=
  if negative then -(scalar : Int) else scalar

/-- The exact Python remainder of the signed expression. In particular, z0
less than z1 is handled by integer subtraction, not truncated subtraction. -/
def remainder (z0 z1 scalar : Nat) (negative : Bool) : Nat :=
  ((((z0 : Int) - (z1 : Int)) * 2 + signedInt negative scalar) % (scalarOrder : Int)).toNat

def folded (z0 z1 scalar : Nat) (negative : Bool) : Nat :=
  min (remainder z0 z1 scalar negative) (scalarOrder - remainder z0 z1 scalar negative)

def lowerBound (length : Nat) : Nat := 2 ^ (8 * (length - 28) - 9)
def upperBound (length : Nat) : Nat := PQSB.Lmax (length - 28)

/-- The exact successful branch of predicate.sign_of for supported lengths.
The minimum of 30 is the source's explicit bounds(D) validity check. -/
def SourcePass (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (length z0 z1 : Nat) (candidate : Candidate) : Prop :=
  30 ≤ length ∧
    lowerBound length ≤ folded z0 z1 (generated cells offsets candidate.2) candidate.1 ∧
    folded z0 z1 (generated cells offsets candidate.2) candidate.1 ≤ upperBound length

def difference (z0 z1 : Nat) : ZMod scalarOrder :=
  ((z0 : ZMod scalarOrder) - (z1 : ZMod scalarOrder)) * 2

theorem remainder_eq_field (z0 z1 scalar : Nat) (negative : Bool) :
    remainder z0 z1 scalar negative =
      (difference z0 z1 + if negative then -(scalar : ZMod scalarOrder) else scalar).val := by
  have converted := congrArg Int.toNat
    (ZMod.val_intCast (n := scalarOrder)
      (((z0 : Int) - (z1 : Int)) * 2 + signedInt negative scalar))
  simp only [Int.toNat_natCast] at converted
  rw [remainder, ← converted]
  congr 1
  cases negative <;> simp [signedInt, difference]

theorem signedGenerated_cast (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (candidate : Candidate) :
    (signedGenerated cells offsets candidate : ZMod scalarOrder) =
      if candidate.1 then -(generated cells offsets candidate.2 : ZMod scalarOrder)
      else generated cells offsets candidate.2 := by
  have range := generated_range cells offsets candidate.2
  unfold signedGenerated
  split
  · rw [Nat.cast_sub (Nat.le_of_lt range.2)]
    simp
  · rfl

theorem remainder_eq_shift (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) (candidate : Candidate) :
    remainder z0 z1 (generated cells offsets candidate.2) candidate.1 =
      ((difference z0 z1).val + signedGenerated cells offsets candidate) % scalarOrder := by
  rw [remainder_eq_field, ← signedGenerated_cast, ZMod.val_add]
  rw [ZMod.val_cast_of_lt (signedGenerated_range cells offsets candidate).2]

/-- Reducing a sum of two canonical residues requires at most one wrap. -/
theorem add_mod_cases {modulus left right : Nat} (leftBound : left < modulus)
    (rightBound : right < modulus) :
    (left + right) % modulus = left + right ∨
      (left + right) % modulus + modulus = left + right := by
  by_cases below : left + right < modulus
  · exact Or.inl (Nat.mod_eq_of_lt below)
  · right
    have above : modulus ≤ left + right := by omega
    rw [Nat.mod_eq_sub_mod above, Nat.mod_eq_of_lt (show left + right - modulus < modulus by omega)]
    omega

/-- Two circularly separated centers cannot both lie within the same shifted
radius. Zero residues and wraparound at the modulus are included explicitly. -/
theorem separated_windows_disjoint {modulus radius delta left right : Nat}
    (deltaBound : delta < modulus) (leftBound : left < modulus) (rightBound : right < modulus)
    (separated : (left + 2 * radius < right ∧ right + 2 * radius < left + modulus) ∨
      (right + 2 * radius < left ∧ left + 2 * radius < right + modulus))
    (leftNear : min ((delta + left) % modulus) (modulus - (delta + left) % modulus) ≤ radius)
    (rightNear : min ((delta + right) % modulus) (modulus - (delta + right) % modulus) ≤ radius) : False := by
  have leftCases := add_mod_cases deltaBound leftBound
  have rightCases := add_mod_cases deltaBound rightBound
  have leftResidue := Nat.mod_lt (delta + left) (show 0 < modulus by omega)
  have rightResidue := Nat.mod_lt (delta + right) (show 0 < modulus by omega)
  simp only [min_le_iff] at leftNear rightNear
  rcases separated with forward | backward <;>
    rcases leftCases with leftNoWrap | leftWrap <;>
    rcases rightCases with rightNoWrap | rightWrap <;>
    rcases leftNear with leftLow | leftHigh <;>
    rcases rightNear with rightLow | rightHigh <;> omega

/-- Any two successful signed candidates within the maximal radius coincide,
including the + and - candidates of the same generated scalar. -/
theorem radius_candidate_unique (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) {left right : Candidate}
    (leftPass : folded z0 z1 (generated cells offsets left.2) left.1 ≤ radius)
    (rightPass : folded z0 z1 (generated cells offsets right.2) right.1 ≤ radius) : left = right := by
  by_contra different
  have separated := signedGenerated_separated cells offsets different
  simp only [folded, remainder_eq_shift] at leftPass rightPass
  exact separated_windows_disjoint (ZMod.val_lt (difference z0 z1))
    (signedGenerated_range cells offsets left).2 (signedGenerated_range cells offsets right).2
    separated leftPass rightPass

theorem upperBound_le_radius {length : Nat} (bounded : length ≤ 59) : upperBound length ≤ radius := by
  rw [upperBound, radius_eq_Lmax]
  exact PQSB.Lmax_mono (Nat.sub_le_sub_right bounded 28)

/-- The actual exact-length sign_of success condition admits at most one
root/sign pair for every supported limit up to 59 bytes. -/
theorem sourcePass_unique (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {left right : Candidate}
    (leftPass : SourcePass cells offsets length z0 z1 left)
    (rightPass : SourcePass cells offsets length z0 z1 right) : left = right :=
  radius_candidate_unique cells offsets z0 z1
    (leftPass.2.2.trans (upperBound_le_radius bounded))
    (rightPass.2.2.trans (upperBound_le_radius bounded))

/-- A zero second scalar never passes the actual source test. -/
theorem sourcePass_nonzero (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    0 < folded z0 z1 (generated cells offsets candidate.2) candidate.1 := by
  have positive : 0 < lowerBound length := by unfold lowerBound; positivity
  exact positive.trans_le accepted.2.1

theorem lowerBound_eq {length : Nat} (valid : 30 ≤ length) :
    lowerBound length = PQSB.Lmax (length - 28 - 1) + 1 := by
  have exponent : 8 * (length - 28 - 1) - 1 = 8 * (length - 28) - 9 := by omega
  unfold lowerBound PQSB.Lmax
  rw [exponent, Nat.sub_add_cancel (show 1 ≤ 2 ^ (8 * (length - 28) - 9) by
    have positive : 0 < (2 : Nat) ^ (8 * (length - 28) - 9) := by positivity
    omega)]

/-- The numeric source interval is exactly the strict DER payload length for
fixed r, with zero excluded. The fixed first component occupies 21 bytes. -/
theorem bounds_iff_der_length {length value : Nat} (valid : 30 ≤ length) :
    (lowerBound length ≤ value ∧ value ≤ upperBound length) ↔
      0 < value ∧ PQSB.derLen PQSB.secpR + PQSB.derLen value + 7 = length := by
  rw [PQSB.derLen_secpR]
  constructor
  · rintro ⟨minimum, maximum⟩
    have positive : 0 < value :=
      (show 0 < lowerBound length by unfold lowerBound; positivity).trans_le minimum
    have exactLength : PQSB.derLen value = length - 28 := by
      apply (PQSB.derLen_eq_iff positive (by omega)).mpr
      rw [lowerBound_eq valid] at minimum
      exact ⟨by omega, maximum⟩
    exact ⟨positive, by omega⟩
  · rintro ⟨positive, total⟩
    have exactLength : PQSB.derLen value = length - 28 := by omega
    have interval := (PQSB.derLen_eq_iff positive (show 1 ≤ length - 28 by omega)).mp exactLength
    rw [lowerBound_eq valid]
    exact ⟨by omega, interval.2⟩

theorem sourcePass_der_length (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    PQSB.derLen PQSB.secpR +
      PQSB.derLen (folded z0 z1 (generated cells offsets candidate.2) candidate.1) + 7 = length :=
  ((bounds_iff_der_length accepted.1).mp accepted.2).2

/-- Executable source-shaped sign_of. The source's integer 0 result is
represented by none; invalid bounds retain their explicit ValueError text. -/
def signOf (length z0 z1 scalar : Nat) : Except String (Option Bool) :=
  if 30 ≤ length then
    if lowerBound length ≤ folded z0 z1 scalar false ∧ folded z0 z1 scalar false ≤ upperBound length then
      .ok (some false)
    else if lowerBound length ≤ folded z0 z1 scalar true ∧ folded z0 z1 scalar true ≤ upperBound length then
      .ok (some true)
    else .ok none
  else .error "D below 30"

theorem signOf_invalid {length : Nat} (invalid : length < 30) (z0 z1 scalar : Nat) :
    signOf length z0 z1 scalar = .error "D below 30" := by
  simp only [signOf, show ¬ 30 ≤ length by omega, ite_false]

/-- Every actual successful signOf branch satisfies the original exact
length interval and identifies the returned sign without reinterpretation. -/
theorem signOf_sound (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {index : Cell} {negative : Bool}
    (returned : signOf length z0 z1 (generated cells offsets index) = .ok (some negative)) :
    SourcePass cells offsets length z0 z1 (negative, index) := by
  unfold signOf at returned
  split at returned
  next valid =>
    split at returned
    next positive =>
      have same : false = negative := by simpa only [Except.ok.injEq, Option.some.injEq] using returned
      subst negative
      exact ⟨valid, positive⟩
    next notPositive =>
      split at returned
      next negativePass =>
        have same : true = negative := by simpa only [Except.ok.injEq, Option.some.injEq] using returned
        subst negative
        exact ⟨valid, negativePass⟩
      next neither => cases returned
  next invalid => cases returned

/-- On generated separated keys, testing +1 first cannot hide a successful
-1 candidate: at most one of those two windows contains the digest. -/
theorem signOf_complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {index : Cell} {negative : Bool}
    (accepted : SourcePass cells offsets length z0 z1 (negative, index)) :
    signOf length z0 z1 (generated cells offsets index) = .ok (some negative) := by
  have valid := accepted.1
  cases negative with
  | false => simp only [signOf, valid, accepted.2, and_self, ite_true]
  | true =>
    have noPositive : ¬ (lowerBound length ≤ folded z0 z1 (generated cells offsets index) false ∧
        folded z0 z1 (generated cells offsets index) false ≤ upperBound length) := by
      intro positive
      have impossible := sourcePass_unique cells offsets bounded
        (left := (false, index)) (right := (true, index)) ⟨valid, positive⟩ accepted
      have signs := congrArg Prod.fst impossible
      cases signs
    simp only [signOf, valid, noPositive, accepted.2, and_self, ite_true, ite_false]

theorem signOf_eq_some_iff (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {index : Cell} {negative : Bool} :
    signOf length z0 z1 (generated cells offsets index) = .ok (some negative) ↔
      SourcePass cells offsets length z0 z1 (negative, index) :=
  ⟨signOf_sound cells offsets, signOf_complete cells offsets bounded⟩

/-- Two entries returned by the actual per-root sign test coincide in both
root index and sign, even when they came from different binary-search probes. -/
theorem signOf_returned_unique (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {left right : Candidate}
    (leftReturned : signOf length z0 z1 (generated cells offsets left.2) = .ok (some left.1))
    (rightReturned : signOf length z0 z1 (generated cells offsets right.2) = .ok (some right.1)) :
    left = right :=
  sourcePass_unique cells offsets bounded
    (signOf_sound cells offsets leftReturned) (signOf_sound cells offsets rightReturned)

/-- Every list produced by retaining only source-valid candidates is
subsingleton, regardless of its enumeration order or repeated probes. -/
theorem passing_list_subsingleton (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) (candidates : List Candidate)
    (sound : ∀ candidate ∈ candidates, SourcePass cells offsets length z0 z1 candidate) :
    ∀ left ∈ candidates, ∀ right ∈ candidates, left = right := by
  intro left leftMember right rightMember
  exact sourcePass_unique cells offsets bounded (sound left leftMember) (sound right rightMember)

/-- The source additionally suppresses duplicate (index, sign) insertions,
so its candidate list has length at most one once soundness is established. -/
theorem passing_list_length_le_one (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) (candidates : List Candidate)
    (sound : ∀ candidate ∈ candidates, SourcePass cells offsets length z0 z1 candidate)
    (noDuplicates : candidates.Nodup) : candidates.length ≤ 1 := by
  have singleton := passing_list_subsingleton cells offsets bounded candidates sound
  cases candidates with
  | nil => simp
  | cons head tail =>
    cases tail with
    | nil => simp
    | cons next rest =>
      have same := singleton head (by simp) next (by simp)
      subst next
      simp at noDuplicates

end PQSBImprove.Generator.UniqueSigning
