/- Kernel-checked order of the standard secp256k1 generator. -/
module
public import PQSBImprove.Curve.Point
public import PQSBImprove.ECDSA.Primality
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
namespace PQSBImprove.Curve
open Encoding

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem generator_nsmul : scalarOrder • generator = 0 := by
  decide +kernel

theorem generator_order : addOrderOf generator = scalarOrder :=
  addOrderOf_eq_prime generator_nsmul generator_ne_zero

end PQSBImprove.Curve
