/- The zero-public-key branch of pinned predicate.items. Integer remainders
preserve negative signs and unreduced input digests. The finite exclusions
below concern uniform scalar translations of a fixed digest difference;
they do not assert independence across adjacent digest pairs or a search
simulation density. Python runtime and modular-inverse implementation
correspondence are outside this mathematical source model. -/
module
public import PQSBImprove.Generator.UniqueSigning
public import PQSBImprove.Curve.Fibers

@[expose] public section
namespace PQSBImprove.Generator.SourceItems
open KeyMaterial UniqueSigning Encoding Finset

abbrev Scalar := ZMod scalarOrder
local instance : NeZero scalarOrder := ⟨by decide +kernel⟩

def halfOrder : Nat := (scalarOrder + 1) / 2
def rScalar : Scalar := PQSB.secpR
def rInverse : Nat := rScalar⁻¹.val

theorem halfOrder_cast : (halfOrder : Scalar) = (2 : Scalar)⁻¹ := by decide +kernel
theorem rScalar_ne_zero : rScalar ≠ 0 := by decide +kernel
theorem rScalar_eq_curve : rScalar = Curve.curveData.r := by
  rw [rScalar, ← Curve.curveData_r_val, ZMod.natCast_zmod_val]
theorem rInverse_cast : (rInverse : Scalar) = rScalar⁻¹ := ZMod.natCast_zmod_val _
theorem rInverse_inverse : (PQSB.secpR * rInverse) % scalarOrder = 1 := by
  have law := congrArg ZMod.val (mul_inv_cancel₀ rScalar_ne_zero)
  simpa only [ZMod.val_mul, rScalar, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show PQSB.secpR < scalarOrder from PQSB.secpR_lt), rInverse, ZMod.val_one] using law

def signedScalar (scalar : Nat) (negative : Bool) : Scalar :=
  if negative then -(scalar : Scalar) else scalar

def center (scalar : Nat) (negative : Bool) : Scalar :=
  signedScalar scalar negative * (2 : Scalar)⁻¹

def keyA (z1 scalar : Nat) (negative : Bool) : Scalar :=
  (center scalar negative - z1) * rScalar⁻¹

def keyB (z0 scalar : Nat) (negative : Bool) : Scalar :=
  (-center scalar negative - z0) * rScalar⁻¹

/-- Numeric operations in predicate.items before DER and compressed keys. -/
def sourceCenter (scalar : Nat) (negative : Bool) : Nat :=
  ((signedInt negative scalar * (halfOrder : Int)) % (scalarOrder : Int)).toNat

def sourceA (z1 scalar : Nat) (negative : Bool) : Nat :=
  ((((sourceCenter scalar negative : Int) - (z1 : Int)) * (rInverse : Int)) % (scalarOrder : Int)).toNat

def sourceB (z0 scalar : Nat) (negative : Bool) : Nat :=
  (((-(sourceCenter scalar negative : Int) - (z0 : Int)) * (rInverse : Int)) % (scalarOrder : Int)).toNat

theorem sourceCenter_eq (scalar : Nat) (negative : Bool) :
    sourceCenter scalar negative = (center scalar negative).val := by
  have converted := congrArg Int.toNat
    (ZMod.val_intCast (n := scalarOrder) (signedInt negative scalar * (halfOrder : Int)))
  simp only [Int.toNat_natCast] at converted
  rw [sourceCenter, ← converted]
  cases negative <;> simp [signedInt, center, signedScalar, halfOrder_cast]

theorem sourceA_eq (z1 scalar : Nat) (negative : Bool) :
    sourceA z1 scalar negative = (keyA z1 scalar negative).val := by
  have converted := congrArg Int.toNat (ZMod.val_intCast (n := scalarOrder)
    (((sourceCenter scalar negative : Int) - (z1 : Int)) * (rInverse : Int)))
  simp only [Int.toNat_natCast] at converted
  rw [sourceA, ← converted]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, sourceCenter_eq,
    ZMod.natCast_zmod_val, rInverse_cast, keyA]

theorem sourceB_eq (z0 scalar : Nat) (negative : Bool) :
    sourceB z0 scalar negative = (keyB z0 scalar negative).val := by
  have converted := congrArg Int.toNat (ZMod.val_intCast (n := scalarOrder)
    ((-(sourceCenter scalar negative : Int) - (z0 : Int)) * (rInverse : Int)))
  simp only [Int.toNat_natCast] at converted
  rw [sourceB, ← converted]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast, sourceCenter_eq,
    ZMod.natCast_zmod_val, rInverse_cast, keyB]

theorem keyA_zero_iff (z1 scalar : Nat) (negative : Bool) :
    keyA z1 scalar negative = 0 ↔ (z1 : Scalar) = center scalar negative := by
  rw [keyA, mul_eq_zero, inv_eq_zero, or_iff_left rScalar_ne_zero, sub_eq_zero]
  exact eq_comm

theorem keyB_zero_iff (z0 scalar : Nat) (negative : Bool) :
    keyB z0 scalar negative = 0 ↔ (z0 : Scalar) = -center scalar negative := by
  rw [keyB, mul_eq_zero, inv_eq_zero, or_iff_left rScalar_ne_zero, sub_eq_zero]
  exact eq_comm

structure Numbers where
  shortScalar : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

/-- The source returns None exactly at a zero key. The successful record is
the numeric input to DER and point compression, without replacing bytes. -/
def items (z0 z1 scalar : Nat) (negative : Bool) : Option Numbers :=
  let a := sourceA z1 scalar negative
  let b := sourceB z0 scalar negative
  if a = 0 ∨ b = 0 then none
  else some ⟨folded z0 z1 scalar negative, a, b⟩

theorem items_isSome_iff (z0 z1 scalar : Nat) (negative : Bool) :
    (items z0 z1 scalar negative).isSome = true ↔
      (z1 : Scalar) ≠ center scalar negative ∧ (z0 : Scalar) ≠ -center scalar negative := by
  simp only [items, sourceA_eq, sourceB_eq]
  simp only [ZMod.val_eq_zero, keyA_zero_iff, keyB_zero_iff]
  split
  next rejected => simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and_or, not_not]; exact rejected
  next accepted => simp only [Option.isSome_some, true_iff]; exact not_or.mp accepted

/-- The source's all(items(...)) filter over its ordered assignment. -/
def itemsOk (digests : Nat → Nat) (scalars : Cell → Nat) (assignment : List Candidate) : Bool :=
  (assignment.zipIdx).all fun entry =>
    (items (digests (entry.2 + 1)) (digests entry.2) (scalars entry.1.2) entry.1.1).isSome

theorem itemsOk_iff (digests : Nat → Nat) (scalars : Cell → Nat) (assignment : List Candidate) :
    itemsOk digests scalars assignment = true ↔
      ∀ candidate index, (candidate, index) ∈ assignment.zipIdx →
        (digests index : Scalar) ≠ center (scalars candidate.2) candidate.1 ∧
        (digests (index + 1) : Scalar) ≠ -center (scalars candidate.2) candidate.1 := by
  simp only [itemsOk, List.all_eq_true, Prod.forall, items_isSome_iff]

/-- Scalar multiplication by the proved nonzero standard generator detects
zero exactly; this is a concrete secp256k1 statement. -/
theorem generator_zero_iff (scalar : Scalar) : scalar • Curve.generator = 0 ↔ scalar = 0 := by
  constructor
  · intro zero
    apply Curve.generator_smul_bijective.1
    simpa only [zero_smul Scalar Curve.generator] using zero
  · rintro rfl
    exact zero_smul Scalar Curve.generator

theorem items_curve_nonzero (z0 z1 scalar : Nat) (negative : Bool) :
    (items z0 z1 scalar negative).isSome = true ↔
      keyA z1 scalar negative • Curve.generator ≠ 0 ∧
      keyB z0 scalar negative • Curve.generator ≠ 0 := by
  simp only [items_isSome_iff, ne_eq, generator_zero_iff, keyA_zero_iff, keyB_zero_iff]

/-- At fixed delta=z0-z1, the two rejected z1 values. The set keeps a possible
coincidence until the generated short-signature condition excludes it. -/
def exclusions (c delta : Scalar) : Finset Scalar := {c, -c - delta}

theorem mem_exclusions (c delta base : Scalar) :
    base ∈ exclusions c delta ↔ base = c ∨ base + delta = -c := by
  simp only [exclusions, mem_insert, mem_singleton]
  constructor
  · rintro (first | second)
    · exact Or.inl first
    · right; rw [second]; ring
  · rintro (first | second)
    · exact Or.inl first
    · right; linear_combination second

theorem exclusions_card (c delta : Scalar) :
    (exclusions c delta).card = if c = -c - delta then 1 else 2 := by
  classical
  by_cases same : c = -c - delta
  · rw [ite_eq_left same]
    change #{c, -c - delta} = 1
    rw [← same, insert_eq_of_mem (mem_singleton_self _), card_singleton]
  · rw [ite_eq_right same]
    exact card_pair same

def scalarFold (value : Scalar) : Nat := min value.val (scalarOrder - value.val)

theorem scalarFold_neg (value : Scalar) : scalarFold (-value) = scalarFold value := by
  by_cases zero : value = 0
  · simp only [zero, neg_zero]
  · have bounded := value.val_lt
    rw [scalarFold, ZMod.neg_val, ite_eq_right zero, Nat.sub_sub_self bounded.le, min_comm]
    rfl

theorem folded_eq (z0 z1 scalar : Nat) (negative : Bool) :
    folded z0 z1 scalar negative = scalarFold (difference z0 z1 + signedScalar scalar negative) := by
  rw [folded, remainder_eq_field]
  rfl

theorem generated_fold (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (candidate : Candidate) :
    scalarFold (signedScalar (generated cells offsets candidate.2) candidate.1) =
      generated cells offsets candidate.2 := by
  have bounded := generated_range cells offsets candidate.2
  have low := scalar_low (cells candidate.2) (offsets candidate.2)
  change generated cells offsets candidate.2 ≤ (scalarOrder - 1) / 2 at low
  have positiveFold : scalarFold (generated cells offsets candidate.2 : Scalar) =
      generated cells offsets candidate.2 := by
    rw [scalarFold, ZMod.val_cast_of_lt bounded.2, min_eq_left (by omega)]
  cases sign : candidate.1 <;> simp only [signedScalar, Bool.false_eq_true,
    ↓reduceIte, scalarFold_neg, positiveFold]

theorem center_twice (scalar : Nat) (negative : Bool) :
    2 * center scalar negative = signedScalar scalar negative := by
  have two : (2 : Scalar) ≠ 0 := by decide +kernel
  unfold center
  calc
    2 * (signedScalar scalar negative * 2⁻¹) = signedScalar scalar negative * (2 * 2⁻¹) := by ring
    _ = signedScalar scalar negative := by rw [mul_inv_cancel₀ two, mul_one]

/-- Coincident zero-key exclusions would make the folded short scalar equal
the original generated scalar, which is outside every supported window. -/
theorem sourcePass_exclusions_distinct (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    center (generated cells offsets candidate.2) candidate.1 ≠
      -center (generated cells offsets candidate.2) candidate.1 - ((z0 : Scalar) - z1) := by
  intro same
  have twice := center_twice (generated cells offsets candidate.2) candidate.1
  have relation : difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1 =
      -signedScalar (generated cells offsets candidate.2) candidate.1 := by
    unfold difference
    linear_combination 2 * same - 2 * twice
  have short := accepted.2.2.trans (upperBound_le_radius bounded)
  rw [folded_eq, relation, scalarFold_neg, generated_fold] at short
  have minimum := (scalar_bounds (cells candidate.2) (offsets candidate.2)).1
  change lower ≤ generated cells offsets candidate.2 at minimum
  have lowerDef : lower = radius + 1 := rfl
  omega

theorem sourcePass_exclusions_card (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    (exclusions (center (generated cells offsets candidate.2) candidate.1)
      ((z0 : Scalar) - z1)).card = 2 := by
  rw [exclusions_card, ite_eq_right (sourcePass_exclusions_distinct cells offsets bounded accepted)]

/-- Every possible translation of a fixed scalar digest difference. -/
theorem translated_items_iff (scalar : Nat) (negative : Bool) (delta base : Scalar) :
    (items (base + delta).val base.val scalar negative).isSome = true ↔
      base ∉ exclusions (center scalar negative) delta := by
  rw [items_isSome_iff]
  simp only [ZMod.natCast_zmod_val, mem_exclusions, not_or]

/-- Translation leaves the exact length test unchanged, including both
signs and the source lower bound. -/
theorem translated_pass_iff (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (length z0 z1 : Nat) (candidate : Candidate) (base : Scalar) :
    SourcePass cells offsets length (base + ((z0 : Scalar) - z1)).val base.val candidate ↔
      SourcePass cells offsets length z0 z1 candidate := by
  have unchanged : difference (base + ((z0 : Scalar) - z1)).val base.val = difference z0 z1 := by
    simp only [difference, ZMod.natCast_zmod_val]
    ring
  simp only [SourcePass, folded_eq, unchanged]

/-- Precisely two of the n possible scalar translations fail items for a
source-valid generated candidate. This is a cardinality result, not a claim
about concrete hashes, adaptive search, or adjacent-pair independence. -/
theorem rejected_translations_card (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    ((univ : Finset Scalar).filter fun base =>
      (items (base + ((z0 : Scalar) - z1)).val base.val
        (generated cells offsets candidate.2) candidate.1).isSome ≠ true).card = 2 := by
  classical
  have sets : ((univ : Finset Scalar).filter fun base =>
      (items (base + ((z0 : Scalar) - z1)).val base.val
        (generated cells offsets candidate.2) candidate.1).isSome ≠ true) =
      exclusions (center (generated cells offsets candidate.2) candidate.1) ((z0 : Scalar) - z1) := by
    ext base
    simp only [mem_filter, mem_univ, true_and, ne_eq, translated_items_iff, not_not]
  rw [sets]
  exact sourcePass_exclusions_card cells offsets bounded accepted

/-- The exact finite uniform-scalar exclusion mass for one fixed passing
pair difference. A separate argument is needed for a conditioned search or
for the eight adjacent pairs sharing nine message digests. -/
theorem rejected_translation_mass (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    (((univ : Finset Scalar).filter fun base =>
      (items (base + ((z0 : Scalar) - z1)).val base.val
        (generated cells offsets candidate.2) candidate.1).isSome ≠ true).card : ℚ) /
        Fintype.card Scalar = 2 / (scalarOrder : ℚ) := by
  rw [rejected_translations_card cells offsets bounded accepted, ZMod.card]
  rfl

theorem signOf_items_iff (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) (candidate : Candidate) :
    (signOf length z0 z1 (generated cells offsets candidate.2) = .ok (some candidate.1) ∧
      (items z0 z1 (generated cells offsets candidate.2) candidate.1).isSome = true) ↔
    SourcePass cells offsets length z0 z1 candidate ∧
      (z1 : Scalar) ≠ center (generated cells offsets candidate.2) candidate.1 ∧
      (z0 : Scalar) ≠ -center (generated cells offsets candidate.2) candidate.1 := by
  rw [signOf_eq_some_iff cells offsets bounded, items_isSome_iff]

theorem sourceA_point (z1 scalar : Nat) (negative : Bool) :
    sourceA z1 scalar negative • Curve.generator = keyA z1 scalar negative • Curve.generator := by
  rw [sourceA_eq, Curve.scalar_smul_eq]

theorem sourceB_point (z0 scalar : Nat) (negative : Bool) :
    sourceB z0 scalar negative • Curve.generator = keyB z0 scalar negative • Curve.generator := by
  rw [sourceB_eq, Curve.scalar_smul_eq]

def halfGenerator : Curve.Point := (2⁻¹ : Scalar) • Curve.generator

theorem halfGenerator_nonzero : halfGenerator ≠ 0 := by
  rw [halfGenerator, ne_eq, generator_zero_iff, inv_eq_zero]
  decide +kernel

theorem halfGenerator_xcoord : Curve.xcoord halfGenerator = rScalar := rScalar_eq_curve.symm

theorem keyA_relation (z1 scalar : Nat) (negative : Bool) :
    (z1 : Scalar) • Curve.generator + rScalar • (keyA z1 scalar negative • Curve.generator) =
      signedScalar scalar negative • halfGenerator := by
  rw [halfGenerator, smul_smul, smul_smul, ← add_smul]
  apply congrArg (fun value : Scalar => value • Curve.generator)
  unfold keyA center
  field_simp [rScalar_ne_zero]
  ring

theorem keyB_relation (z0 scalar : Nat) (negative : Bool) :
    (z0 : Scalar) • Curve.generator + rScalar • (keyB z0 scalar negative • Curve.generator) =
      (-signedScalar scalar negative) • halfGenerator := by
  rw [halfGenerator, smul_smul, smul_smul, ← add_smul]
  apply congrArg (fun value : Scalar => value • Curve.generator)
  unfold keyB center
  field_simp [rScalar_ne_zero]
  ring

theorem shortA_relation (z0 z1 scalar : Nat) (negative : Bool) :
    (z0 : Scalar) • Curve.generator + rScalar • (keyA z1 scalar negative • Curve.generator) =
      (difference z0 z1 + signedScalar scalar negative) • halfGenerator := by
  rw [halfGenerator, smul_smul, smul_smul, ← add_smul]
  apply congrArg (fun value : Scalar => value • Curve.generator)
  unfold keyA center difference
  have two : (2 : Scalar) ≠ 0 := by decide +kernel
  field_simp [rScalar_ne_zero, two]
  ring

theorem shortB_relation (z0 z1 scalar : Nat) (negative : Bool) :
    (z1 : Scalar) • Curve.generator + rScalar • (keyB z0 scalar negative • Curve.generator) =
      (-(difference z0 z1 + signedScalar scalar negative)) • halfGenerator := by
  rw [halfGenerator, smul_smul, smul_smul, ← add_smul]
  apply congrArg (fun value : Scalar => value • Curve.generator)
  unfold keyB center difference
  have two : (2 : Scalar) ≠ 0 := by decide +kernel
  field_simp [rScalar_ne_zero, two]
  ring

theorem scalarFold_cast (value : Scalar) :
    (scalarFold value : Scalar) = value ∨ (scalarFold value : Scalar) = -value := by
  by_cases low : value.val ≤ scalarOrder - value.val
  · left
    rw [scalarFold, min_eq_left low, ZMod.natCast_zmod_val]
  · right
    rw [scalarFold, min_eq_right (by omega), Nat.cast_sub value.val_lt.le,
      ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem signed_ecv {point : Curve.Point} {message scalar signed : Scalar}
    (pointNonzero : point ≠ 0) (scalarNonzero : scalar ≠ 0)
    (signs : signed = scalar ∨ signed = -scalar)
    (relation : message • Curve.generator + rScalar • point = signed • halfGenerator) :
    PQSB.ECV Curve.generator Curve.xcoord point message rScalar scalar := by
  rcases signs with same | opposite
  · exact PQSB.ECV.of_point pointNonzero rScalar_ne_zero scalarNonzero
      halfGenerator_nonzero halfGenerator_xcoord (same ▸ relation)
  · apply PQSB.ECV.of_point pointNonzero rScalar_ne_zero scalarNonzero
      (neg_ne_zero.mpr halfGenerator_nonzero)
    · rw [Curve.xcoord_neg, halfGenerator_xcoord]
    · rw [opposite, neg_smul, ← smul_neg] at relation
      exact relation

/-- All four concrete curve checks for the actual source-chosen sign and
folded short scalar. The None filter supplies the exact nonzero keys; this
statement neither reselects an existential sign nor changes the scalar. -/
theorem source_items_ecv (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate)
    (present : (items z0 z1 (generated cells offsets candidate.2) candidate.1).isSome = true) :
    let s : Scalar := generated cells offsets candidate.2
    let u : Scalar := folded z0 z1 (generated cells offsets candidate.2) candidate.1
    let A := keyA z1 (generated cells offsets candidate.2) candidate.1 • Curve.generator
    let B := keyB z0 (generated cells offsets candidate.2) candidate.1 • Curve.generator
    PQSB.ECV Curve.generator Curve.xcoord A z1 rScalar s ∧
    PQSB.ECV Curve.generator Curve.xcoord B z0 rScalar s ∧
    PQSB.ECV Curve.generator Curve.xcoord A z0 rScalar u ∧
    PQSB.ECV Curve.generator Curve.xcoord B z1 rScalar u := by
  dsimp only
  have points := (items_curve_nonzero _ _ _ _).mp present
  have sNonzero := ECDSA.cast_ne_zero_of_range (generated_range cells offsets candidate.2)
  have uPositive := sourcePass_nonzero cells offsets accepted
  have uBound : folded z0 z1 (generated cells offsets candidate.2) candidate.1 < scalarOrder := by
    unfold folded
    exact lt_of_le_of_lt (min_le_left _ _) (by rw [remainder_eq_field]; exact ZMod.val_lt _)
  have uNonzero := ECDSA.cast_ne_zero_of_range ⟨uPositive, uBound⟩
  have signs : signedScalar (generated cells offsets candidate.2) candidate.1 =
        (generated cells offsets candidate.2 : Scalar) ∨
      signedScalar (generated cells offsets candidate.2) candidate.1 =
        -(generated cells offsets candidate.2 : Scalar) := by
    cases candidate.1 <;> simp [signedScalar]
  have oppositeSigns : -signedScalar (generated cells offsets candidate.2) candidate.1 =
        (generated cells offsets candidate.2 : Scalar) ∨
      -signedScalar (generated cells offsets candidate.2) candidate.1 =
        -(generated cells offsets candidate.2 : Scalar) := by
    rcases signs with same | opposite
    · exact Or.inr (congrArg Neg.neg same)
    · exact Or.inl (by rw [opposite, neg_neg])
  have foldedSigns := scalarFold_cast
    (difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1)
  rw [← folded_eq] at foldedSigns
  have shortSigns : difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1 =
        (folded z0 z1 (generated cells offsets candidate.2) candidate.1 : Scalar) ∨
      difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1 =
        -(folded z0 z1 (generated cells offsets candidate.2) candidate.1 : Scalar) := by
    rcases foldedSigns with same | opposite
    · exact Or.inl same.symm
    · exact Or.inr (by rw [opposite, neg_neg])
  have negativeShortSigns : -(difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1) =
        (folded z0 z1 (generated cells offsets candidate.2) candidate.1 : Scalar) ∨
      -(difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1) =
        -(folded z0 z1 (generated cells offsets candidate.2) candidate.1 : Scalar) := by
    rcases shortSigns with same | opposite
    · exact Or.inr (congrArg Neg.neg same)
    · exact Or.inl (by rw [opposite, neg_neg])
  exact ⟨signed_ecv points.1 sNonzero signs (keyA_relation _ _ _),
    signed_ecv points.2 sNonzero oppositeSigns (keyB_relation _ _ _),
    signed_ecv points.1 uNonzero shortSigns (shortA_relation _ _ _ _),
    signed_ecv points.2 uNonzero negativeShortSigns (shortB_relation _ _ _ _)⟩

end PQSBImprove.Generator.SourceItems
