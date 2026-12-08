import Introspection.ClaimThree
import Introspection.ClaimTwo
import Introspection.ClaimFour

namespace Introspection
open OracleComp OracleSpec Protocol RowClient Security Sampled Collision BaseGame
open scoped ENNReal

/-- The paper's simplified one-time security inequality for a finite-domain
    classical random oracle, a capped randomized signer and an adaptive client.
    The signing request can time out, and the client can continue afterwards. -/
theorem theorem_five {K P M N S : Type} {k B D : Nat} [NeZero k] [NeZero D]
    [Fintype K] [Fintype M] [Fintype N] [Fintype S] [SampleableType N]
    [Nonempty M] [Nonempty S] [DecidableEq M] [DecidableEq N] [DecidableEq S]
    (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (q ell : Nat) (hB : 0 < B) (hN : Fintype.card N = 2^ell)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      Pr{let w ← Sampled.experiment scheme client B D}[w.realWin scheme.verify] ≤
        (q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
          (k*D : Nat)/(2 : ℝ≥0∞)^ell := by
  classical
  let fallback : N × S := Classical.arbitrary _
  let attack := embedded scheme.verify (ClaimThree.setup scheme client B D fallback)
  have hcoll := ClaimTwo.sampled_bound (D := D) scheme client hB
  rw [hN,Nat.cast_pow,Nat.cast_ofNat,ENNReal.inv_pow] at hcoll
  obtain ⟨best,_,bound⟩ := Security.compose scheme (Sampled.experiment scheme client B D)
    q D ell NeZero.one_le NeZero.one_le attack (prepared_correct scheme client)
    (ClaimFour.sampled_bound scheme client B q (NeZero.pos k) hq)
    (ClaimThree.sampled_bound scheme client fallback) hcoll
  exact ⟨best,bound⟩

end Introspection
