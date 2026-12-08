/- The complete cache at an actual raw-query boundary is determined by
the ordered raw receipts. Replaying the receipts retains repeated accesses,
owner assignments and failure flags; it does not resample any answers. -/
import PQSBImprove.Security.ExternalPrefix

namespace PQSBImprove.Security.PrefixCache
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat ExternalPrefix

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def update (cache : Cache Outer Middle) (entry : Sigma (spec Outer Middle)) : Cache Outer Middle :=
  match entry.1 with
  | .inl outer =>
    match cache.first outer with
    | some _ => cache
    | none => recordFirst cache outer entry.2
  | .inr middle =>
    match cache.owner middle with
    | none =>
      match cache.second middle with
      | some _ => cache
      | none => recordSecond cache middle entry.2
    | some outer =>
      match cache.flat outer with
      | some _ => cache
      | none => recordSecond cache middle entry.2

def replay (cache : Cache Outer Middle) (log : QueryLog (spec Outer Middle)) : Cache Outer Middle :=
  log.foldl update cache

theorem replay_append (cache : Cache Outer Middle) (left right : QueryLog (spec Outer Middle)) :
    replay cache (left ++ right) = replay (replay cache left) right := by
  exact List.foldl_append

variable [SampleableType Middle]

theorem step_update (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle)
    (present : result ∈ support ((external query).run cache)) :
    result.2 = update cache ⟨query, result.1⟩ := by
  cases query with
  | inl outer =>
    change result ∈ support (externalFirst outer cache) at present
    cases found : cache.first outer with
    | some value =>
      simp only [externalFirst, found, mem_support_pure_iff] at present
      subst result
      simp only [update, found]
    | none =>
      simp only [externalFirst, found, support_map, Set.mem_image] at present
      obtain ⟨value, _, rfl⟩ := present
      simp only [update, found]
  | inr middle =>
    change result ∈ support (externalSecond middle cache) at present
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at present
        subst result
        simp only [update, owner, found]
      | none =>
        simp only [externalSecond, owner, found, support_map, Set.mem_image] at present
        obtain ⟨value, _, rfl⟩ := present
        simp only [update, owner, found]
    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at present
        subst result
        simp only [update, owner, found]
      | none =>
        simp only [externalSecond, owner, found, support_map, Set.mem_image] at present
        obtain ⟨value, _, rfl⟩ := present
        simp only [update, owner, found]

/-- External logs may differ, but the cache is fixed by the same ordered
raw receipts and the same initial cache. No good-run premise is needed. -/
theorem steps_replay (cache final : Cache Outer Middle)
    (raw : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps cache raw log final) : final = replay cache raw := by
  induction steps with
  | nil cache => rfl
  | cons cache query value next head raw rest final step tail ih =>
    have equal := step_update query cache (value, next) (FlatQueryLog.logged_projection _ _ step)
    simpa only [replay, List.foldl_cons, ← equal] using ih

theorem steps_unique (cache left right : Cache Outer Middle)
    (raw : QueryLog (spec Outer Middle))
    (firstLog secondLog : QueryLog (externalSpec Outer Middle))
    (first : Steps cache raw firstLog left) (second : Steps cache raw secondLog right) : left = right :=
  (steps_replay cache left raw firstLog first).trans (steps_replay cache right raw secondLog second).symm

theorem boundary_replay (boundary : Cache Outer Middle)
    (before : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps (empty Outer Middle) before log boundary) :
    boundary = replay (empty Outer Middle) before :=
  steps_replay _ _ _ _ steps

end PQSBImprove.Security.PrefixCache
