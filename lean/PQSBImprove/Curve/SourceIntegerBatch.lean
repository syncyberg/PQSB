/- Literal integer modular assignments of the pinned `_g_table` batch
normalization. Prefixes and reverse accumulators are reduced at each source
assignment. Cast refinement is unconditional for the totalized model;
inverse_valid separately proves that nonzero input Z values cannot call
the source inverse on zero. Python runtime semantics remain external. -/
import PQSBImprove.Curve.SourceIntegerInverse
import PQSBImprove.Curve.SourceBatchInverse

namespace PQSBImprove.Curve.SourceIntegerBatch
open SourceIntegerArithmetic SourceIntegerInverse

abbrev castValue (value : Int) : Fp := (value : Fp)
abbrev castRecord (record : Int × Int) : Fp × Fp := ((record.1 : Fp), (record.2 : Fp))

def prefixes (acc : Int) : List Int → List (Int × Int) × Int
  | [] => ([], acc)
  | value :: rest =>
      let after := prefixes (reduce (acc * value)) rest
      ((value, acc) :: after.1, after.2)

def reversePass (acc : Int) : List (Int × Int) → List Int × Int
  | [] => ([], acc)
  | record :: rest =>
      let zi := reduce (acc * record.2)
      let after := reversePass (reduce (acc * record.1)) rest
      (zi :: after.1, after.2)

theorem prefixes_cast (acc : Int) (values : List Int) :
    ((prefixes acc values).1.map castRecord, castValue (prefixes acc values).2) =
      SourceBatchInverse.prefixes (castValue acc) (values.map castValue) := by
  induction values generalizing acc with
  | nil => rfl
  | cons value rest ih =>
      have records := congrArg Prod.fst (ih (reduce (acc * value)))
      have product := congrArg Prod.snd (ih (reduce (acc * value)))
      simp only [castValue, reduce_cast, Int.cast_mul] at records product
      simp only [prefixes, SourceBatchInverse.prefixes, List.map_cons]
      exact Prod.ext (congrArg (castRecord (value, acc) :: ·) records) product

theorem reversePass_cast (acc : Int) (records : List (Int × Int)) :
    ((reversePass acc records).1.map castValue, castValue (reversePass acc records).2) =
      SourceBatchInverse.reversePass (castValue acc) (records.map castRecord) := by
  induction records generalizing acc with
  | nil => rfl
  | cons record rest ih =>
      have values := congrArg Prod.fst (ih (reduce (acc * record.1)))
      have product := congrArg Prod.snd (ih (reduce (acc * record.1)))
      simp only [castValue, reduce_cast, Int.cast_mul] at values product
      simp only [reversePass, SourceBatchInverse.reversePass, List.map_cons]
      apply Prod.ext
      · simpa only [castValue, castRecord, reduce_cast, Int.cast_mul] using
          congrArg (((acc : Fp) * (record.2 : Fp)) :: ·) values
      · exact product

def batch (values : List Int) : List Int :=
  let prepared := prefixes 1 values
  (reversePass (inverse fieldPrime prepared.2) prepared.1.reverse).1.reverse

theorem batch_cast (values : List Int) :
    (batch values).map castValue = SourceBatchInverse.batch (values.map castValue) := by
  have forward := prefixes_cast 1 values
  have records := congrArg Prod.fst forward
  have product := congrArg Prod.snd forward
  simp only [castValue, Int.cast_one] at records product
  have reverse := congrArg Prod.fst
    (reversePass_cast (inverse fieldPrime (prefixes 1 values).2) (prefixes 1 values).1.reverse)
  simp only [castValue, inverse_cast, List.map_reverse, records, product] at reverse
  simpa only [batch, SourceBatchInverse.batch, List.map_reverse] using congrArg List.reverse reverse

/-- The single source inversion is well defined for nonzero input residues;
this obligation is separate from the totalized loop equality. -/
theorem inverse_valid (values : List Int)
    (nonzero : ∀ value ∈ values, (value : Fp) ≠ 0) :
    ((prefixes 1 values).2 * inverse fieldPrime (prefixes 1 values).2) % (fieldPrime : Int) = 1 := by
  apply inverse_spec
  have product := congrArg Prod.snd (prefixes_cast 1 values)
  simp only [castValue, Int.cast_one, SourceBatchInverse.prefixes_product, one_mul] at product
  rw [product]
  apply List.prod_ne_zero
  intro member
  obtain ⟨integer, present, zero⟩ := List.mem_map.mp member
  exact nonzero integer present zero

def affineWithInverse (point : Coordinates) (zi : Int) : Int × Int :=
  let zz := reduce (zi * zi)
  (reduce (point 0 * zz), reduce (point 1 * zz * zi))

theorem affineWithInverse_cast (point : Coordinates) (zi : Int) :
    castAffine (affineWithInverse point zi) =
      SourceBatchInverse.affineWithInverse (SourceIntegerArithmetic.cast point) (castValue zi) := by
  simp [affineWithInverse, SourceBatchInverse.affineWithInverse, castAffine,
    SourceIntegerArithmetic.cast, castValue]

def normalize (points : List Coordinates) : List (Int × Int) :=
  List.zipWith affineWithInverse points (batch (points.map (fun point => point 2)))

theorem normalize_cast (points : List Coordinates) :
    (normalize points).map castAffine =
      SourceBatchInverse.normalize (points.map SourceIntegerArithmetic.cast) := by
  unfold normalize SourceBatchInverse.normalize
  rw [List.map_zipWith, List.zipWith_map_left]
  have batches : (batch (points.map (fun point => point 2))).map castValue =
      SourceBatchInverse.batch ((points.map SourceIntegerArithmetic.cast).map (fun point => point 2)) := by
    simpa only [List.map_map, Function.comp_def, SourceIntegerArithmetic.cast, castValue]
      using batch_cast (points.map (fun point => point 2))
  rw [← batches, List.zipWith_map_right]
  congr 1
  funext point zi
  exact affineWithInverse_cast point zi

theorem normalize_canonical (points : List Coordinates) :
    ∀ point ∈ normalize points, AffineCanonical point := by
  unfold normalize
  generalize batch (points.map (fun point => point 2)) = values
  induction points generalizing values with
  | nil => simp
  | cons point rest ih =>
      cases values with
      | nil => simp
      | cons zi values =>
          intro result member
          simp only [List.zipWith_cons_cons, List.mem_cons] at member
          rcases member with rfl | member
          · exact ⟨reduce_range _, reduce_range _⟩
          · exact ih values result member

end PQSBImprove.Curve.SourceIntegerBatch
