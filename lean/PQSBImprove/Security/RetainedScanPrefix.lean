/- A fixed occurrence mask retains every outer SHA request and selected
inner requests of a label-only scan. The routing state still follows every
request. Selecting a strict canonical prefix from the retained history is
stable under changing that canonical block, without assigning any property
to deleted replies or transferring no-prediction through deletion. -/
import PQSBImprove.Security.VirtualScanPrefix
import PQSBImprove.Security.ReleasedScanAnnotations

namespace PQSBImprove.Security.RetainedScanPrefix
open OracleComp OracleSpec LazyDoubleHash PostRouting PrivateBlockPrefix

section Raw
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Occurrence annotations are fixed before the scan replies are evaluated. -/
def KeepsOuter (marks : List (Bool × (Outer ⊕ Middle))) : Prop :=
  ∀ mark ∈ marks, ∀ outer, mark.2 = .inl outer → mark.1 = true

/-- Execute every fixed label, retain only the marked receipts, and retain
all receipts of the actual adaptive post program. -/
def observe (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) :
    List (Bool × (Outer ⊕ Middle)) → State Outer Middle →
      (Result × QueryLog (spec Outer Middle)) × State Outer Middle
  | [], routing => RoutingPrefix.observe alpha beta flat post routing
  | (keep, query) :: marks, routing =>
    let value := response alpha beta flat routing query
    let rest := observe alpha beta flat post marks (advance alpha routing query)
    ((rest.1.1, if keep then ⟨query, value⟩ :: rest.1.2 else rest.1.2), rest.2)

/-- Only the retained log differs. The actual post value and final routing
state are exactly those of the full-label replay. -/
theorem result_state (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (routing : State Outer Middle) :
    let actual := observe alpha beta flat post marks routing
    let later := RoutingPrefix.observe alpha beta flat post (replay alpha routing (marks.map Prod.snd))
    (actual.1.1, actual.2) = (later.1.1, later.2) := by
  induction marks generalizing routing with
  | nil => rfl
  | cons mark marks ih => exact ih _

def prior (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (post : OracleComp (spec Outer Middle) Result)
    (marks : List (Bool × (Outer ⊕ Middle))) (routing : State Outer Middle) :
    QueryLog (spec Outer Middle) :=
  PrefixCounting.before mask (observe alpha beta flat post marks routing).1.2

/-- A protected outer receipt cannot be deleted. Before it, all answers
are equal by the actual owner map, including inner requests with a prior
owner. No condition is imposed on deleted answers after this boundary. -/
theorem prefix_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : KeepsOuter marks) (routing : State Outer Middle)
    (owners : RoutingPrefix.NoOwners mask routing) :
    prior mask alpha beta left post marks routing = prior mask alpha beta right post marks routing := by
  induction marks generalizing routing with
  | nil => exact RoutingPrefix.prior_same mask alpha beta left right agree post routing owners
  | cons mark marks ih =>
    rcases mark with ⟨keep, query⟩
    have tail : KeepsOuter marks := fun mark member => retained mark (List.mem_cons_of_mem _ member)
    by_cases selected : protectedQuery mask query = true
    · have kept : keep = true := by
        cases query with
        | inl outer => exact retained _ List.mem_cons_self outer rfl
        | inr inner => simp [protectedQuery] at selected
      simp only [prior, observe, kept, ite_true, PrefixCounting.before, List.takeWhile_cons,
        selected, Bool.not_true, Bool.false_eq_true, ite_false]
    · have free : protectedQuery mask query = false := Bool.eq_false_iff.mpr selected
      have later := ih tail (advance alpha routing query)
        (RoutingPrefix.advance_no_owners mask alpha routing query owners free)
      have replied := RoutingPrefix.response_same mask alpha beta left right agree routing owners query
      cases keep with
      | false => exact later
      | true =>
        simp only [prior, observe, ite_true, PrefixCounting.before, List.takeWhile_cons,
          free, Bool.not_false, ite_true]
        rw [replied]
        exact congrArg (List.cons _) later

/-- A generic fixed annotation list can be interpreted under one source
without supplying any hidden replies. This is just a receipt constructor. -/
def interpret (source : Outer ⊕ Middle → Middle) (marks : List (Bool × (Outer ⊕ Middle))) :
    List (Bool × Sigma (spec Outer Middle)) :=
  marks.map (fun mark => (mark.1, ⟨mark.2, source mark.2⟩))

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem interpret_labels (entries : List (Bool × Sigma (spec Outer Middle)))
    (source : Outer ⊕ Middle → Middle)
    (consistent : ∀ entry ∈ entries, source entry.2.1 = entry.2.2) :
    interpret source (entries.map (fun entry => (entry.1, entry.2.1))) = entries := by
  rw [interpret, List.map_map]
  conv_rhs => rw [← List.map_id entries]
  apply List.map_congr_left
  rintro ⟨mark, query, value⟩ member
  simp only [Function.comp_apply, id_eq]
  exact congrArg (fun answer => (mark, Sigma.mk query answer)) (consistent _ member)

end Raw

section Source
open Selection Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open SourceScanOrder SourceComponentLocality CausalErasure
variable {bound : Nat}

/-- The pinned source-shaped scan keeps every canonical first query,
irrespective of its hidden second replies. -/
theorem candidate_keeps_outer (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) :
    KeepsOuter ((MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden).map
      (fun entry => (entry.1, entry.2.1))) := by
  intro mark member outer selected
  obtain ⟨⟨keep, entry⟩, present, rfl⟩ := List.mem_map.mp member
  cases keep with
  | true => rfl
  | false =>
    obtain ⟨gate, same⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits alpha outside
      context values nonce hidden entry present
    rw [same] at selected
    cases selected

theorem reveal_keeps_outer {Index : Type} [DecidableEq Index]
    (released : Option Index) (index : Index) (entries : List (Bool × Sigma (splitSpec bound)))
    (retained : KeepsOuter (entries.map (fun entry => (entry.1, entry.2.1)))) :
    KeepsOuter ((ReleasedScanAnnotations.reveal released index entries).map (fun entry => (entry.1, entry.2.1))) := by
  intro mark member outer selected
  obtain ⟨⟨keep, entry⟩, present, same⟩ := List.mem_map.mp member
  subst mark
  cases keep with
  | true => rfl
  | false =>
    have original := (ReleasedScanAnnotations.reveal_deleted released index entries entry present).2
    exact retained _ (List.mem_map.mpr ⟨(false, entry), original, rfl⟩) outer selected

theorem flatMap_keeps_outer {Index : Type} (indices : List Index)
    (entries : Index → List (Bool × (Outside32 bound ⊕ Middle)))
    (retained : ∀ index ∈ indices, KeepsOuter (entries index)) :
    KeepsOuter (indices.flatMap entries) := by
  intro mark member
  obtain ⟨index, visited, present⟩ := List.mem_flatMap.mp member
  exact retained index visited mark present

end Source
end PQSBImprove.Security.RetainedScanPrefix
