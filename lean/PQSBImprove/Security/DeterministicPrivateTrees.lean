/- Extracting private randomness from a client with no private draws returns
exactly that original client. The result is an equality of complete oracle
programs, retaining every continuation and repeated query. -/
import PQSBImprove.Security.BytePrivateCompletion

namespace PQSBImprove.Security.DeterministicPrivateTrees
open OracleComp OracleSpec

universe u v

theorem pure_family {Index : Type} [Fintype Index] {Value : Type u}
    {M : Type u → Type v} [Monad M] [LawfulMonad M] (values : Index → Value) :
    Fintype.mPi (fun index => (pure (values index) : M Value)) = pure values := by
  simp only [Fintype.mPi, Fin.mOfFn_pure, map_pure]
  congr 1
  funext index
  simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]

theorem trees_lift {Input Value Result : Type} [Fintype Value]
    (client : OracleComp (Input →ₒ Value) Result) :
    PrivateQueryBound.trees (BytePrivateCompletion.lift client) = pure client := by
  induction client using OracleComp.inductionOn with
  | pure result => simp only [BytePrivateCompletion.lift_pure, PrivateQueryBound.trees_pure]
  | query_bind input next ih =>
      rw [BytePrivateCompletion.lift_query, PrivateQueryBound.trees_flat]
      simp only [ih, pure_family, pure_bind]

theorem lift_bind {Input Value A B : Type} (client : OracleComp (Input →ₒ Value) A)
    (next : A → OracleComp (Input →ₒ Value) B) :
    BytePrivateCompletion.lift (client >>= next) =
      BytePrivateCompletion.lift client >>= fun result => BytePrivateCompletion.lift (next result) := by
  simp only [BytePrivateCompletion.lift, simulateQ_bind]

theorem lift_map {Input Value A B : Type} (client : OracleComp (Input →ₒ Value) A)
    (mapResult : A → B) :
    BytePrivateCompletion.lift (mapResult <$> client) = mapResult <$> BytePrivateCompletion.lift client := by
  simp only [BytePrivateCompletion.lift, simulateQ_map]

/-- Loading deterministic setup and retaining its replies introduces no
private random choice into the extracted tree. -/
theorem trees_tagged {Input Value A B : Type} [Fintype Value]
    (load : OracleComp (Input →ₒ Value) A) (next : A → OracleComp (Input →ₒ Value) B) :
    PrivateQueryBound.trees
      (BytePrivateCompletion.lift load >>= fun replies =>
        (fun result => (replies, result)) <$> BytePrivateCompletion.lift (next replies)) =
      pure (load >>= fun replies => (fun result => (replies, result)) <$> next replies) := by
  rw [← trees_lift]
  congr 1
  rw [lift_bind]
  apply bind_congr
  intro replies
  rw [lift_map]

end PQSBImprove.Security.DeterministicPrivateTrees
