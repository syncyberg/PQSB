/- The prefix-product and reverse accumulator loops used by pinned
qsb2/ecc.py:_g_table. Every inverse is returned at the original list index.
The nonzero inputs are explicit; generator-row nonzeroness is a separate
group-order obligation. This models field operations, not Python execution. -/
import PQSBImprove.Curve.SourceJacobian

namespace PQSBImprove.Curve.SourceBatchInverse

section Field
variable {F : Type} [Field F]

/-- Forward source pass: record the old accumulator before multiplying by
the current Z. Each record keeps its Z beside that exact prefix product. -/
def prefixes (acc : F) : List F → List (F × F) × F
  | [] => ([], acc)
  | value :: rest =>
      let after := prefixes (acc * value) rest
      ((value, acc) :: after.1, after.2)

/-- Reverse source pass: compute zi from the current inverse accumulator
and saved prefix, then multiply the accumulator by the current Z. -/
def reversePass (acc : F) : List (F × F) → List F × F
  | [] => ([], acc)
  | record :: rest =>
      let zi := acc * record.2
      let after := reversePass (acc * record.1) rest
      (zi :: after.1, after.2)

theorem prefixes_values (acc : F) (values : List F) :
    (prefixes acc values).1.map Prod.fst = values := by
  induction values generalizing acc with
  | nil => rfl
  | cons value rest ih => simp only [prefixes, List.map_cons, ih]

theorem prefixes_product (acc : F) (values : List F) :
    (prefixes acc values).2 = acc * values.prod := by
  induction values generalizing acc with
  | nil => simp [prefixes]
  | cons value rest ih => simp only [prefixes, ih, List.prod_cons, mul_assoc]

theorem reversePass_append (acc : F) (left right : List (F × F)) :
    reversePass acc (left ++ right) =
      let first := reversePass acc left
      let last := reversePass first.2 right
      (first.1 ++ last.1, last.2) := by
  induction left generalizing acc with
  | nil => rfl
  | cons record rest ih => simp only [List.cons_append, reversePass, ih]

/-- The literal two-pass algorithm produces the coordinate-wise inverses
and restores the inverse of the initial accumulator, without any table
correctness premise. Rejected zero inputs are not silently normalized. -/
theorem reversePass_prefixes (acc : F) (values : List F)
    (accNonzero : acc ≠ 0) (nonzero : ∀ value ∈ values, value ≠ 0) :
    reversePass (prefixes acc values).2⁻¹ (prefixes acc values).1.reverse =
      (values.reverse.map Inv.inv, acc⁻¹) := by
  induction values generalizing acc with
  | nil => rfl
  | cons value rest ih =>
      have valueNonzero := nonzero value (by simp)
      have restNonzero : ∀ item ∈ rest, item ≠ 0 := fun item member => nonzero item (by simp [member])
      have step := ih (acc * value) (mul_ne_zero accNonzero valueNonzero) restNonzero
      simp only [prefixes, List.reverse_cons, reversePass_append, step, reversePass,
        List.map_append, List.map_cons, List.map_nil]
      have first : (acc * value)⁻¹ * acc = value⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ accNonzero, mul_one]
      have last : (acc * value)⁻¹ * value = acc⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ valueNonzero, mul_one]
      rw [first, last]

/-- Reverse-pass outputs are restored to original array order, matching
the source writes into out[k] while k runs downwards. -/
def batch (values : List F) : List F :=
  let prepared := prefixes 1 values
  (reversePass prepared.2⁻¹ prepared.1.reverse).1.reverse

theorem batch_eq (values : List F) (nonzero : ∀ value ∈ values, value ≠ 0) :
    batch values = values.map Inv.inv := by
  dsimp only [batch]
  rw [reversePass_prefixes 1 values one_ne_zero nonzero]
  simp only [List.map_reverse, List.reverse_reverse]

theorem batch_length (values : List F) (nonzero : ∀ value ∈ values, value ≠ 0) :
    (batch values).length = values.length := by rw [batch_eq values nonzero, List.length_map]

end Field

/-- Exact X*zi^2,Y*zi^3 assignments after each source inverse is recovered. -/
def affineWithInverse (point : SourceJacobian.Coordinates) (inverse : Fp) : Fp × Fp :=
  let square := inverse * inverse
  (point 0 * square, point 1 * square * inverse)

/-- The source's output array in original order after its single inversion. -/
def normalize (points : List SourceJacobian.Coordinates) : List (Fp × Fp) :=
  List.zipWith affineWithInverse points (batch (points.map (fun point => point 2)))

theorem normalize_eq (points : List SourceJacobian.Coordinates)
    (nonzero : ∀ point ∈ points, point 2 ≠ 0) :
    (normalize points).map some = points.map SourceJacobian.affine := by
  have coordinatesNonzero : ∀ value ∈ points.map (fun point => point 2), value ≠ 0 := by
    intro value member
    obtain ⟨point, present, rfl⟩ := List.mem_map.mp member
    exact nonzero point present
  unfold normalize
  rw [batch_eq _ coordinatesNonzero]
  simp only [List.map_map, List.zipWith_map_right, List.zipWith_self]
  apply List.map_congr_left
  intro point present
  rw [SourceJacobian.affine, ite_eq_right (nonzero point present)]
  rfl

/-- Normalizing actual non-infinite valid representatives yields exactly
all affine points already used by the concrete mathematical verifier. -/
theorem normalize_decoded (points : List SourceJacobian.Coordinates)
    (valid : ∀ point ∈ points, SourceJacobian.jacobian.Nonsingular point)
    (nonzero : ∀ point ∈ points, SourceJacobian.decode point ≠ 0) :
    (normalize points).map some = points.map (fun point => Curve.coordinates (SourceJacobian.decode point)) := by
  have zNonzero : ∀ point ∈ points, point 2 ≠ 0 := by
    intro point present zero
    apply nonzero point present
    exact WeierstrassCurve.Jacobian.Point.toAffine_of_Z_eq_zero zero
  rw [normalize_eq points zNonzero]
  apply List.map_congr_left
  intro point present
  exact SourceJacobian.affine_eq point (valid point present)

end PQSBImprove.Curve.SourceBatchInverse
