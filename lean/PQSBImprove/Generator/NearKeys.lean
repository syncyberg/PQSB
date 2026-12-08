/- Lossless arithmetic model of the pinned predicate.near_keys prefilter.
This concerns prefix selection for the source's signed scalar windows;
it does not model hashlib state copying or claim a nonce distribution. -/
module
public import PQSBImprove.Generator.SourceItems
public import PQSBImprove.Generator.SourceMatches
public import Mathlib.Data.Nat.Size

@[expose] public section
namespace PQSBImprove.Generator.NearKeys
open KeyMaterial UniqueSigning SourceItems Encoding Finset

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩

def margin (limit : Nat) : Nat := limit / 2 + 1
def prefixBytes (limit : Nat) : Nat := min 15 ((256 - (2 * margin limit + 1).size) / 8)
def shift (limit : Nat) : Nat := 256 - 8 * prefixBytes limit
def bucket (limit : Nat) : Nat := 2 ^ shift limit
def allOnes (limit : Nat) : Nat := 2 ^ (8 * prefixBytes limit) - 1

theorem prefixBytes_le (limit : Nat) : prefixBytes limit ≤ 15 := min_le_left _ _
theorem shift_ge (limit : Nat) : 136 ≤ shift limit := by
  have bounded := prefixBytes_le limit
  unfold shift
  omega

theorem margin_bound {limit : Nat} (bounded : limit ≤ radius) : 2 * margin limit + 1 < 2 ^ 248 := by
  have division := Nat.div_mul_le_self limit 2
  have cap : radius + 3 < 2 ^ 248 := by decide +kernel
  unfold margin
  omega

theorem size_bound {limit : Nat} (bounded : limit ≤ radius) :
    (2 * margin limit + 1).size ≤ 248 := Nat.size_le.mpr (margin_bound bounded)

theorem prefixBytes_pos {limit : Nat} (bounded : limit ≤ radius) : 0 < prefixBytes limit := by
  have size := size_bound bounded
  have division : 1 ≤ (256 - (2 * margin limit + 1).size) / 8 := by omega
  unfold prefixBytes
  omega

theorem window_lt_bucket {limit : Nat} (bounded : limit ≤ radius) : 2 * margin limit + 1 < bucket limit := by
  have size := size_bound bounded
  have small : prefixBytes limit ≤ (256 - (2 * margin limit + 1).size) / 8 := min_le_right _ _
  have quotient := Nat.div_mul_le_self (256 - (2 * margin limit + 1).size) 8
  have exponent : (2 * margin limit + 1).size ≤ shift limit := by unfold shift; omega
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) exponent)

theorem bucket_pos (limit : Nat) : 0 < bucket limit := by unfold bucket; positivity

theorem bucket_le {limit : Nat} (bounded : limit ≤ radius) : bucket limit ≤ 2 ^ 248 := by
  have positive := prefixBytes_pos bounded
  have shiftBound : shift limit ≤ 248 := by unfold shift; omega
  exact Nat.pow_le_pow_right (by decide) shiftBound

/-- An interval shorter than one prefix bucket meets at most the buckets
containing its two endpoints, retaining an exact endpoint on a boundary. -/
theorem interval_prefix {size lower value upper : Nat} (sizePositive : 0 < size)
    (left : lower ≤ value) (right : value ≤ upper) (short : upper ≤ lower + size) :
    value / size = lower / size ∨ value / size = upper / size := by
  have lowerQ := Nat.div_le_div_right (c := size) left
  have upperQ := Nat.div_le_div_right (c := size) right
  have span : upper / size ≤ lower / size + 1 := by
    have bound := Nat.div_le_div_right (c := size) short
    simpa only [Nat.add_div_right _ sizePositive] using bound
  omega

/-- The reduced circular window, split at zero when either endpoint wraps. -/
def InWindow (modulus center width value : Nat) : Prop :=
  if center < width then value ≤ center + width ∨ modulus + center - width ≤ value
  else if modulus ≤ center + width then center - width ≤ value ∨ value ≤ center + width - modulus
  else center - width ≤ value ∧ value ≤ center + width

/-- The extra top prefix is required at a modulus that is not aligned to a
power-of-two bucket. It handles a third prefix in a wrapped window. -/
theorem circular_prefix {modulus size center width value : Nat}
    (sizePositive : 0 < size) (widthSmall : 2 * width < size)
    (sizeBound : size ≤ modulus) (centerBound : center < modulus) (valueBound : value < modulus)
    (inside : InWindow modulus center width value) :
    value / size = ((modulus + center - width) % modulus) / size ∨
      value / size = ((center + width) % modulus) / size ∨ value / size = (modulus - 1) / size := by
  have widthBound : width < modulus := by omega
  unfold InWindow at inside
  by_cases leftWrap : center < width
  · rw [ite_eq_left leftWrap] at inside
    have upperBound : center + width < modulus := by omega
    have lowerBound : modulus + center - width < modulus := by omega
    rw [Nat.mod_eq_of_lt lowerBound, Nat.mod_eq_of_lt upperBound]
    rcases inside with below | above
    · right; left
      have upperSmall : center + width < size := by omega
      rw [Nat.div_eq_of_lt (by omega : value < size), Nat.div_eq_of_lt upperSmall]
    · have endpoints := interval_prefix sizePositive above
        (show value ≤ modulus - 1 by omega)
        (show modulus - 1 ≤ modulus + center - width + size by omega)
      exact endpoints.elim Or.inl (fun top => Or.inr (Or.inr top))
  · rw [ite_eq_right leftWrap] at inside
    have lower : (modulus + center - width) % modulus = center - width := by
      have rewrite : modulus + center - width = (center - width) + modulus := by omega
      rw [rewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [lower]
    by_cases rightWrap : modulus ≤ center + width
    · rw [ite_eq_left rightWrap] at inside
      rw [Nat.mod_eq_sub_mod rightWrap, Nat.mod_eq_of_lt (by omega : center + width - modulus < modulus)]
      rcases inside with above | below
      · have endpoints := interval_prefix sizePositive above
          (show value ≤ modulus - 1 by omega)
          (show modulus - 1 ≤ center - width + size by omega)
        exact endpoints.elim Or.inl (fun top => Or.inr (Or.inr top))
      · right; left
        have upperSmall : center + width - modulus < size := by omega
        rw [Nat.div_eq_of_lt (by omega : value < size), Nat.div_eq_of_lt upperSmall]
    · rw [ite_eq_right rightWrap] at inside
      rw [Nat.mod_eq_of_lt (by omega : center + width < modulus)]
      exact (interval_prefix sizePositive inside.1 inside.2 (by omega)).elim Or.inl
        (fun upper => Or.inr (Or.inl upper))

theorem offset_window {modulus center width value : Nat} {offset : Int}
    (widthBound : width < modulus) (centerBound : center < modulus) (valueBound : value < modulus)
    (left : -(width : Int) ≤ offset) (right : offset ≤ (width : Int))
    (same : ((center : Int) + offset) % (modulus : Int) = (value : Int)) :
    InWindow modulus center width value := by
  have cases : (value : Int) = (center : Int) + offset ∨
      (value : Int) = (center : Int) + offset + modulus ∨
      (value : Int) = (center : Int) + offset - modulus := by
    by_cases nonnegative : 0 ≤ (center : Int) + offset
    · by_cases below : (center : Int) + offset < modulus
      · left
        rw [Int.emod_eq_of_lt nonnegative below] at same
        exact same.symm
      · right; right
        have reduced := Int.emod_eq_of_lt
          (show 0 ≤ (center : Int) + offset - modulus by omega)
          (show (center : Int) + offset - modulus < modulus by omega)
        rw [Int.sub_emod_right, same] at reduced
        exact reduced
    · right; left
      have reduced := Int.emod_eq_of_lt
        (show 0 ≤ (center : Int) + offset + modulus by omega)
        (show (center : Int) + offset + modulus < modulus by omega)
      rw [Int.add_emod_right, same] at reduced
      exact reduced
  unfold InWindow
  split <;> (try split) <;> rcases cases with first | second | third <;> omega

theorem field_window {center width : Nat} {value : Scalar} {offset : Int}
    (widthBound : width < scalarOrder) (centerBound : center < scalarOrder)
    (left : -(width : Int) ≤ offset) (right : offset ≤ (width : Int))
    (same : value = (center : Scalar) + (offset : Scalar)) :
    InWindow scalarOrder center width value.val := by
  apply offset_window widthBound centerBound value.val_lt left right
  have converted := ZMod.val_intCast (n := scalarOrder) ((center : Int) + offset)
  rw [Int.cast_add, Int.cast_natCast, ← same] at converted
  exact converted.symm

/-- Halving a circular short residue has two branches because the field
order is odd; both source centers and the extra one-byte margin are kept. -/
theorem doubling_offsets {limit : Nat} (bounded : limit ≤ radius) (value : Scalar)
    (short : scalarFold (2 * value) ≤ limit) :
    (∃ offset : Int, -(margin limit : Int) ≤ offset ∧ offset ≤ (margin limit : Int) ∧
      value = (offset : Scalar)) ∨
    (∃ offset : Int, -(margin limit : Int) ≤ offset ∧ offset ≤ (margin limit : Int) ∧
      value = (halfOrder : Scalar) + (offset : Scalar)) := by
  have cases := add_mod_cases value.val_lt value.val_lt
  have residueBound := Nat.mod_lt (value.val + value.val) (show 0 < scalarOrder by decide +kernel)
  have doubled : (2 * value).val = (value.val + value.val) % scalarOrder := by rw [two_mul, ZMod.val_add]
  rw [scalarFold, doubled, min_le_iff] at short
  have half : 2 * halfOrder = scalarOrder + 1 := by decide +kernel
  have width : margin limit = limit / 2 + 1 := rfl
  have bound := value.val_lt
  have small : margin limit ≤ halfOrder := by
    have window := window_lt_bucket bounded
    have cap := bucket_le bounded
    have numeric : 2 ^ 248 < halfOrder := by decide +kernel
    omega
  have possibilities : value.val ≤ margin limit ∨ scalarOrder - margin limit ≤ value.val ∨
      (halfOrder - margin limit ≤ value.val ∧ value.val ≤ halfOrder + margin limit) := by
    rcases cases with noWrap | wrapped <;> rcases short with low | high <;> omega
  rcases possibilities with low | high | middle
  · left
    refine ⟨(value.val : Int), by omega, by omega, ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · left
    refine ⟨(value.val : Int) - scalarOrder, by omega, by omega, ?_⟩
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, ZMod.natCast_zmod_val]
  · right
    refine ⟨(value.val : Int) - halfOrder, by omega, by omega, ?_⟩
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

theorem bucket_product (limit : Nat) :
    (allOnes limit + 1) * bucket limit = 2 ^ 256 := by
  have small := prefixBytes_le limit
  have exponent : 8 * prefixBytes limit + shift limit = 256 := by unfold shift; omega
  have positive : 0 < 2 ^ (8 * prefixBytes limit) := by positivity
  rw [allOnes, Nat.sub_add_cancel (by omega), bucket, ← pow_add, exponent]

theorem top_prefix (limit : Nat) : (scalarOrder - 1) / bucket limit = allOnes limit := by
  have minimum : 2 ^ 136 ≤ bucket limit := Nat.pow_le_pow_right (by decide) (shift_ge limit)
  have product := bucket_product limit
  rw [add_mul, one_mul] at product
  have close : 2 ^ 256 < scalarOrder + 2 ^ 136 := by decide +kernel
  have order : 2 ^ 256 - 2 ^ 129 < scalarOrder ∧ scalarOrder < 2 ^ 256 := by decide +kernel
  have size : 2 ^ 129 < 2 ^ 136 := by decide +kernel
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul, one_mul]
    omega

/-- Raw 256-bit digest values at or above n are admitted by the all-ones
prefix, before any reduction. The main search uses a reduced difference. -/
theorem overflow_prefix {limit value : Nat} (above : scalarOrder ≤ value) (word : value < 2 ^ 256) :
    value / bucket limit = allOnes limit := by
  have minimum : 2 ^ 136 ≤ bucket limit := Nat.pow_le_pow_right (by decide) (shift_ge limit)
  have product := bucket_product limit
  rw [add_mul, one_mul] at product
  have close : 2 ^ 256 < scalarOrder + 2 ^ 136 := by decide +kernel
  have order : 2 ^ 256 - 2 ^ 129 < scalarOrder := by decide +kernel
  have size : 2 ^ 129 < 2 ^ 136 := by decide +kernel
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul, one_mul]
    omega

def lowerEndpoint (center width : Nat) : Nat :=
  (((center : Int) - (width : Int)) % (scalarOrder : Int)).toNat

def upperEndpoint (center width : Nat) : Nat := (center + width) % scalarOrder

theorem lowerEndpoint_field (center width : Nat) :
    lowerEndpoint center width = ((center : Scalar) - width).val := by
  have converted := congrArg Int.toNat (ZMod.val_intCast (n := scalarOrder) ((center : Int) - (width : Int)))
  simpa only [lowerEndpoint, Int.toNat_natCast, Int.cast_sub, Int.cast_natCast] using converted.symm

theorem upperEndpoint_field (center width : Nat) :
    upperEndpoint center width = ((center : Scalar) + width).val := by
  rw [upperEndpoint, ← ZMod.val_natCast, Nat.cast_add]

def windowPrefixes (limit center : Nat) : Finset Nat :=
  {lowerEndpoint center (margin limit) / bucket limit, upperEndpoint center (margin limit) / bucket limit}

def sourceCenter (key anchor : Nat) : Nat := ((key + 2 * anchor) * halfOrder) % scalarOrder

/-- The exact set made by the source's loop: both endpoints at g and g+h,
plus the all-ones prefix. Repeated insertions have ordinary set semantics. -/
def nearKeys (keys : List Nat) (limit anchor : Nat := 0) : Finset Nat :=
  insert (allOnes limit) (keys.toFinset.biUnion fun key =>
    windowPrefixes limit (sourceCenter key anchor) ∪
      windowPrefixes limit (sourceCenter key anchor + halfOrder))

theorem window_prefix {limit center : Nat} (bounded : limit ≤ radius) {value : Scalar}
    (inside : InWindow scalarOrder (center : Scalar).val (margin limit) value.val) :
    value.val / bucket limit ∈ windowPrefixes limit center ∨
      value.val / bucket limit = allOnes limit := by
  have positive := bucket_pos limit
  have short := window_lt_bucket bounded
  have cap := bucket_le bounded
  have numeric : 2 ^ 248 < scalarOrder := by decide +kernel
  have widthBound : margin limit < scalarOrder := by omega
  have ends := circular_prefix positive (by omega) (by omega) (ZMod.val_lt (center : Scalar)) value.val_lt inside
  have lowerEq : lowerEndpoint center (margin limit) =
      (scalarOrder + (center : Scalar).val - margin limit) % scalarOrder := by
    rw [lowerEndpoint_field]
    have enough : margin limit ≤ scalarOrder + (center : Scalar).val := by omega
    have cast : ((scalarOrder + (center : Scalar).val - margin limit : Nat) : Scalar) =
        (center : Scalar) - margin limit := by
      rw [Nat.cast_sub enough, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_add]
    rw [← cast, ZMod.val_natCast]
  have upperEq : upperEndpoint center (margin limit) =
      ((center : Scalar).val + margin limit) % scalarOrder := by
    simp only [upperEndpoint_field, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rcases ends with lower | upper | top
  · left; rw [windowPrefixes, mem_insert, lowerEq]; exact Or.inl lower
  · left; rw [windowPrefixes, mem_insert, mem_singleton, upperEq]; exact Or.inr upper
  · exact Or.inr (top.trans (top_prefix limit))

theorem window_offset_prefix {limit center : Nat} (bounded : limit ≤ radius) {value : Scalar} {offset : Int}
    (left : -(margin limit : Int) ≤ offset) (right : offset ≤ (margin limit : Int))
    (same : value = (center : Scalar) + (offset : Scalar)) :
    value.val / bucket limit ∈ windowPrefixes limit center ∨ value.val / bucket limit = allOnes limit := by
  apply window_prefix bounded
  have short := window_lt_bucket bounded
  have cap := bucket_le bounded
  have numeric : 2 ^ 248 < scalarOrder := by decide +kernel
  apply field_window (by omega) (ZMod.val_lt (center : Scalar)) left right
  simpa only [ZMod.natCast_zmod_val] using same

theorem sourceCenter_field (key anchor : Nat) :
    (sourceCenter key anchor : Scalar) = ((key : Scalar) + 2 * anchor) * (2 : Scalar)⁻¹ := by
  simp only [sourceCenter, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, halfOrder_cast]

theorem nearKeys_complete {keys : List Nat} {key limit anchor : Nat} (member : key ∈ keys)
    (bounded : limit ≤ radius) (value : Scalar)
    (short : scalarFold (2 * (value - anchor) - key) ≤ limit) :
    value.val / bucket limit ∈ nearKeys keys limit anchor := by
  let g := sourceCenter key anchor
  have two : (2 : Scalar) ≠ 0 := by decide +kernel
  have relation : 2 * (value - (g : Scalar)) = 2 * (value - anchor) - key := by
    dsimp only [g]
    rw [sourceCenter_field]
    field_simp [two]
    ring
  have halves := doubling_offsets bounded (value - (g : Scalar)) (relation ▸ short)
  have insertWindow {c : Nat} (chosen : c = g ∨ c = g + halfOrder)
      (allowed : value.val / bucket limit ∈ windowPrefixes limit c ∨
        value.val / bucket limit = allOnes limit) :
      value.val / bucket limit ∈ nearKeys keys limit anchor := by
    rw [nearKeys, mem_insert]
    rcases allowed with window | overflow
    · right
      apply mem_biUnion.mpr
      refine ⟨key, List.mem_toFinset.mpr member, ?_⟩
      rcases chosen with rfl | rfl
      · exact mem_union_left _ window
      · exact mem_union_right _ window
    · exact Or.inl overflow
  rcases halves with ⟨offset, left, right, same⟩ | ⟨offset, left, right, same⟩
  · apply insertWindow (Or.inl rfl)
    apply window_offset_prefix bounded left right
    linear_combination same
  · apply insertWindow (Or.inr rfl)
    apply window_offset_prefix bounded left right
    rw [Nat.cast_add]
    linear_combination same

/-- Completeness for raw digest inputs to near_keys, retaining the explicit
256-bit overflow prefix rather than silently reducing the returned prefix. -/
theorem sourcePass_no_false_negative (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {keys : List Nat} {length z0 z1 : Nat} {candidate : Candidate}
    (bounded : length ≤ 59) (word : z1 < 2 ^ 256)
    (member : signedGenerated cells offsets candidate ∈ keys)
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    z1 >>> shift (upperBound length) ∈ nearKeys keys (upperBound length) z0 := by
  rw [Nat.shiftRight_eq_div_pow]
  change z1 / bucket (upperBound length) ∈ _
  by_cases reduced : z1 < scalarOrder
  · have scalarPass : scalarFold
        (2 * ((z1 : Scalar) - z0) - (signedGenerated cells offsets candidate : Scalar)) ≤ upperBound length := by
      rw [signedGenerated_cast]
      have relation : 2 * ((z1 : Scalar) - z0) - signedScalar (generated cells offsets candidate.2) candidate.1 =
          -(difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1) := by
        unfold difference
        ring
      change scalarFold (2 * ((z1 : Scalar) - z0) - signedScalar _ _) ≤ _
      rw [relation, scalarFold_neg, ← folded_eq]
      exact accepted.2.2
    have allowed := nearKeys_complete member (upperBound_le_radius bounded) (z1 : Scalar) scalarPass
    simpa only [ZMod.val_cast_of_lt reduced] using allowed
  · rw [overflow_prefix (by omega) word]
    exact mem_insert_self _ _

/-- The exact signed key list from Lock._table, retaining its labels until
the key projection and using the already proved complete sort. -/
def signedKeys (cells : Equiv.Perm Cell) (offsets : Cell → Offset) : List Nat :=
  (SourceMatches.table cells offsets).map (signedGenerated cells offsets)

theorem signedKeys_mem (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (candidate : Candidate) :
    signedGenerated cells offsets candidate ∈ signedKeys cells offsets :=
  List.mem_map.mpr ⟨candidate, SourceMatches.mem_table cells offsets candidate, rfl⟩

/-- Lock.search uses near_keys with anchor zero on (z1-z0)%N. Every candidate
that its eventual exact matches test accepts passes this actual prefilter. -/
theorem search_prefilter (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate} (bounded : length ≤ 59)
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    (((((z1 : Int) - (z0 : Int)) % (scalarOrder : Int)).toNat) >>> shift (upperBound length)) ∈
      nearKeys (signedKeys cells offsets) (upperBound length) 0 := by
  let value : Scalar := (z1 : Scalar) - z0
  have converted := congrArg Int.toNat (ZMod.val_intCast (n := scalarOrder) ((z1 : Int) - (z0 : Int)))
  simp only [Int.toNat_natCast, Int.cast_sub, Int.cast_natCast] at converted
  rw [← converted, Nat.shiftRight_eq_div_pow]
  change value.val / bucket (upperBound length) ∈ _
  apply nearKeys_complete (signedKeys_mem cells offsets candidate) (upperBound_le_radius bounded)
  have relation : 2 * (value - (0 : Scalar)) - (signedGenerated cells offsets candidate : Scalar) =
      -(difference z0 z1 + signedScalar (generated cells offsets candidate.2) candidate.1) := by
    rw [signedGenerated_cast]
    change 2 * (value - 0) - signedScalar _ _ = _
    dsimp only [value, difference]
    ring
  simp only [Nat.cast_zero]
  rw [relation, scalarFold_neg, ← folded_eq]
  exact accepted.2.2

/-- Exact source clamp and floor-division arithmetic for supported windows.
Nat.size is the bit-length specification of Python int.bit_length. -/
theorem prefixBytes_eq_python {limit : Nat} (bounded : limit ≤ radius) :
    prefixBytes limit =
      (max (0 : Int) (min 15 ((256 - ((2 * margin limit + 1).size : Int)) / 8))).toNat := by
  have size := size_bound bounded
  unfold prefixBytes
  omega

end PQSBImprove.Generator.NearKeys
