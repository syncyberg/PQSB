/- Root-valued transcript entries in the actual full-byte base game come
from the honest root vector. This holds for every public tree and repeated
request abort path, without assuming a precomputed honest transcript. -/
import PQSBImprove.Security.BaseClassifierReads

namespace PQSBImprove.Security.BaseClassifierRequests
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction

variable {bound : Nat}

def RootReplies (roots : Fin 113 → Item) (prior : Transcript) : Prop :=
  ∀ position entry root, prior position = some (entry, Sum.inl root) → ∃ index, root = roots index

theorem empty (roots : Fin 113 → Item) : RootReplies roots Requests.empty := by
  intro position entry root replied
  cases replied

theorem sign_root (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (position : Fin 11)
    (entry : Selections) (root : Item)
    (replied : (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).sign oracle key position entry = .inl root) :
    ∃ index, root = key.1 index := by
  rw [FullSourceSimulation.full_sign] at replied
  rcases entry with ⟨index, depth⟩
  fin_cases depth
  · exact ⟨index, (Sum.inl.inj replied).symm⟩
  · cases replied

theorem run_roots (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (tree : BaseTree bound)
    (prior : Transcript) (priorRoots : RootReplies key.1 prior)
    (selections : Fin 11 → Selections) (values : Fin 11 → Values) (updated : Transcript)
    (returned : run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree prior =
      some (selections, values, updated)) : RootReplies key.1 updated := by
  induction tree generalizing prior with
  | done chosen emitted =>
    have equal := Option.some.inj returned
    cases equal
    exact priorRoots
  | query input next ih => exact ih (oracle input) prior priorRoots returned
  | request asked entry next ih =>
    simp only [run] at returned
    split at returned
    · apply ih _ _ ?_ returned
      intro position selected root answered
      by_cases same : position = asked
      · subst position
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at answered
        exact sign_root enough secrets oracle key asked entry root answered.2
      · rw [Function.update_of_ne same] at answered
        exact priorRoots position selected root answered
    · cases returned

theorem run_empty (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (tree : BaseTree bound)
    (selections : Fin 11 → Selections) (values : Fin 11 → Values) (updated : Transcript)
    (returned : run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree Requests.empty =
      some (selections, values, updated)) : RootReplies key.1 updated :=
  run_roots enough secrets oracle key tree Requests.empty (empty key.1) selections values updated returned

end PQSBImprove.Security.BaseClassifierRequests
