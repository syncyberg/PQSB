/- The concrete secp256k1 coordinate field, with kernel-checked primality. -/
module
public import PQSBImprove.ECDSA.Primality

@[expose] public section
namespace PQSBImprove.Curve

def fieldPrime : Nat := PQSB.secpP

theorem fieldPrime_prime : fieldPrime.Prime := by
  unfold fieldPrime PQSB.secpP
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 22149492674086928081353] },
    .lucas { root := 5, primeFactors := [2, 3, 5323, 173378833005251801] },
    .lucas { root := 5, primeFactors := [2, 3, 887] },
    .lucas { root := 6, primeFactors := [2, 5, 2621, 24809, 13331831] },
    .lucas { root := 2, primeFactors := [2, 5, 131] },
    .lucas { root := 6, primeFactors := [2, 7, 443] },
    .lucas { root := 13, primeFactors := [2, 5, 971, 1373] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001] },
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    .lucas { root := 3, primeFactors := [2, 83] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 67] },
    .lucas { root := 3, primeFactors := [2, 5, 103] },
    .lucas { root := 2, primeFactors := [2, 101, 239] },
    .lucas { root := 3, primeFactors := [2, 3, 1206781] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 20113] },
    .lucas { root := 10, primeFactors := [2, 3, 419] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 29, 53] }])

instance fieldPrime_primeFact : Fact fieldPrime.Prime := ⟨fieldPrime_prime⟩

abbrev Fp := ZMod fieldPrime

theorem fieldPrime_eq : fieldPrime = 2 ^ 256 - 2 ^ 32 - 977 := PQSB.secpP_eq

theorem fieldPrime_mod_four : fieldPrime % 4 = 3 := by decide +kernel

theorem fieldPrime_gt_seven : 7 < fieldPrime := by decide +kernel

theorem secpP_prime : PQSB.secpP.Prime := fieldPrime_prime

end PQSBImprove.Curve
