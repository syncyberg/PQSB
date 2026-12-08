/- Sampling private randomness into a deterministic oracle tree preserves
the literal generated-root prefix. The continuation is chosen separately
for every complete answer list; unvisited answer branches are not identified
with one preselected private tree. A reply-dependent output encoding retains
the actual root list used to construct a dynamic public pool. -/
import PQSBImprove.Security.BytePrivateCompletion
import PQSBImprove.Security.GeneratedRecovered

namespace PQSBImprove.Security.GeneratedPrivateTrees
open OracleComp OracleSpec
open TypedHashChain ByteDoubleHash Generator
open PrivateQueryBound BytePrivateCompletion

section Maps
variable {Input Value Result Final : Type} [Fintype Value]

/-- Every sampled tree of a mapped private client has the same output map.
Only existence of its underlying tree is asserted. -/
theorem map_factor (encode : Result → Final)
    (client : OracleComp (Mixed Input Value) Result)
    (tree : OracleComp (Spec Input Value) Final)
    (sampled : tree ∈ support (trees (encode <$> client))) :
    ∃ original : OracleComp (Spec Input Value) Result, tree = encode <$> original := by
  induction client using OracleComp.inductionOn generalizing tree with
  | pure result =>
    simp only [map_pure, trees_pure, mem_support_pure_iff] at sampled
    exact ⟨pure result, by simpa only [map_pure] using sampled⟩
  | query_bind query next ih =>
    simp only [map_bind] at sampled
    cases query with
    | inl coin =>
      rw [trees_coin] at sampled
      obtain ⟨value, _, member⟩ := mem_support_bind_peel _ _ sampled
      exact ih value tree member
    | inr input =>
      rw [trees_flat] at sampled
      obtain ⟨family, supported, member⟩ := mem_support_bind_peel _ _ sampled
      simp only [mem_support_pure_iff] at member
      subst tree
      have factors : ∀ value, ∃ original : OracleComp (Spec Input Value) Result,
          family value = encode <$> original :=
        fun value => ih value (family value) (mem_support_mPi _ _ supported value)
      choose originals equal using factors
      refine ⟨(do let value ← (Spec Input Value).query input; originals value), ?_⟩
      simp only [map_bind]
      congr 1
      funext value
      exact equal value

end Maps

section Prefix
variable {bound : Nat} {Result Final : Type}

/-- Output encoding may depend on every actual root answer. Keeping the full
answer list makes different oracle paths distinguishable, including repeats. -/
theorem rawScan_factor (inputs : List (Input bound))
    (encode : List Middle → Result → Final)
    (continuation : List Middle → OracleComp (Mixed (Input bound) Middle) Result)
    (tree : OracleComp (byteSpec bound) Final)
    (sampled : tree ∈ support (trees
      (lift (GeneratedPool.rawScan inputs) >>= fun values => encode values <$> continuation values))) :
    ∃ next : List Middle → OracleComp (byteSpec bound) Result,
      tree = GeneratedPool.rawScan inputs >>= fun values => encode values <$> next values := by
  induction inputs generalizing encode continuation tree with
  | nil =>
    simp only [GeneratedPool.rawScan, lift_pure, pure_bind] at sampled ⊢
    obtain ⟨original, equal⟩ := map_factor (encode []) (continuation []) tree sampled
    exact ⟨fun _ => original, equal⟩
  | cons input rest ih =>
    simp only [GeneratedPool.rawScan, lift, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, BytePrivateCompletion.route, bind_assoc, pure_bind] at sampled
    rw [trees_flat] at sampled
    obtain ⟨family, supported, member⟩ := mem_support_bind_peel _ _ sampled
    simp only [mem_support_pure_iff] at member
    subst tree
    have factors : ∀ value, ∃ next : List Middle → OracleComp (byteSpec bound) Result,
        family value = GeneratedPool.rawScan rest >>= fun values => encode (value :: values) <$> next values := by
      intro value
      exact ih (fun values => encode (value :: values))
        (fun values => continuation (value :: values)) (family value)
        (mem_support_mPi _ _ supported value)
    choose next equal using factors
    refine ⟨fun values => match values with
      | [] => next (fun _ => 0) []
      | value :: values => next value values, ?_⟩
    simp only [GeneratedPool.rawScan, bind_assoc, pure_bind]
    congr 1
    funext value
    exact equal value

/-- Plain prefix factorization is proved before specializing the concrete
generated list, so no enumeration of its answer space is needed. -/
theorem rawScan_plain_factor (inputs : List (Input bound))
    (continuation : List Middle → OracleComp (Mixed (Input bound) Middle) Result)
    (tree : OracleComp (byteSpec bound) Result)
    (sampled : tree ∈ support (trees (lift (GeneratedPool.rawScan inputs) >>= continuation))) :
    ∃ next : List Middle → OracleComp (byteSpec bound) Result,
      tree = GeneratedPool.rawScan inputs >>= next := by
  have encoded : tree ∈ support (trees
      (lift (GeneratedPool.rawScan inputs) >>= fun values => id <$> continuation values)) := by
    simpa only [id_map] using sampled
  simpa only [id_map] using rawScan_factor inputs (fun _ => id) continuation tree encoded

/-- The original generated setup remains the first 113 physical SHA queries
in every supported independently sampled deterministic tree. -/
theorem generated_factor (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (Mixed (Input bound) Middle) Result)
    (tree : OracleComp (byteSpec bound) Result)
    (sampled : tree ∈ support (trees
      (lift (GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val))
        >>= continuation))) :
    ∃ next : List Middle → OracleComp (byteSpec bound) Result,
      tree = GeneratedRecovered.client enough cells offsets next := by
  exact rawScan_plain_factor _ continuation tree sampled

/-- The returned root list is the actual prefix reply list, not an unrelated
metadata field chosen after the private randomness is sampled. -/
theorem generated_tagged (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (Mixed (Input bound) Middle) Result)
    (tree : OracleComp (byteSpec bound) (List Middle × Result))
    (sampled : tree ∈ support (trees
      (lift (GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val))
        >>= fun values => (fun result => (values, result)) <$> continuation values))) :
    ∃ next : List Middle → OracleComp (byteSpec bound) Result,
      tree = GeneratedRecovered.client enough cells offsets
        (fun values => (fun result => (values, result)) <$> next values) := by
  exact rawScan_factor _ (fun values result => (values, result)) continuation tree sampled

end Prefix
end PQSBImprove.Security.GeneratedPrivateTrees
