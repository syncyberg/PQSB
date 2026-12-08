/- A kernel-checked Lucas certificate for the concrete secp256k1 scalar order.
The witnesses only guide proof construction; their arithmetic and recursive
prime-factor claims are checked by Lean through Mathlib's Lucas theorem. -/
module
public import PQSBImprove.ECDSA.Scalars
public import Mathlib.Tactic.Primality

@[expose] public section
namespace PQSBImprove.ECDSA
open Encoding

theorem scalarOrder_prime : scalarOrder.Prime := by
  unfold scalarOrder
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors :=
      [2, 3, 149, 631, 107361793816595537, 174723607534414371449,
       341948486974166000522343609283189] },
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    .lucas { root := 3, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

instance scalarOrder_primeFact : Fact scalarOrder.Prime := ⟨scalarOrder_prime⟩

theorem secpQ_prime : PQSB.secpQ.Prime := scalarOrder_eq_secpQ ▸ scalarOrder_prime

end PQSBImprove.ECDSA
