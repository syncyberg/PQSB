/- A proof scan keeps every source H1 ownership assignment and the two
sequence-component calls, but omits the nine hidden canonical H2 replies.
Erasing those inner labels preserves the thin post routing state exactly.
The complete source labels remain necessary for failure-flag reconstruction;
this module does not replace that safety replay or assert response equality
between real rejected words and a virtual canonical table. -/
import PQSBImprove.Security.SourceScanOrder
import PQSBImprove.Security.RoutingPrefix

namespace PQSBImprove.Security.MinimalScan
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open PostRouting SourceScanOrder

section Generic
variable {Outer Middle Index : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- An inner call changes no thin routing state, regardless of its reply. -/
theorem replay_pairs (alpha : Outer → Middle) (routing : State Outer Middle) (inputs : List Outer) :
    replay alpha routing (inputs.flatMap (fun input => [Sum.inl input, Sum.inr (alpha input)])) =
      replay alpha routing (inputs.map Sum.inl) := by
  induction inputs generalizing routing with
  | nil => rfl
  | cons input rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    change replay alpha (advance alpha routing (.inl input))
      (rest.flatMap (fun input => [Sum.inl input, Sum.inr (alpha input)])) =
      replay alpha (advance alpha routing (.inl input)) (rest.map Sum.inl)
    exact ih _

theorem replay_flatMap_congr (alpha : Outer → Middle) (routing : State Outer Middle)
    (indices : List Index) (left right : Index → List (Outer ⊕ Middle))
    (same : ∀ index ∈ indices, ∀ initial, replay alpha initial (left index) = replay alpha initial (right index)) :
    replay alpha routing (indices.flatMap left) = replay alpha routing (indices.flatMap right) := by
  induction indices generalizing routing with
  | nil => rfl
  | cons index rest ih =>
    simp only [List.flatMap_cons, replay_append]
    rw [same index List.mem_cons_self]
    exact ih _ (fun index member => same index (List.mem_cons_of_mem _ member))

end Generic

variable {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Sighash.Context) (values : Middle × Middle)

noncomputable def candidate (nonce : SourceByteBounds.Nonce) : List (Outside32 bound ⊕ Middle) :=
  [.inl (sequenceInput enough nonce.1), .inr (alpha (sequenceInput enough nonce.1))] ++
    List.ofFn (fun gate : Fin 9 => Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values nonce, gate)))

theorem candidate_length (nonce : SourceByteBounds.Nonce) :
    (candidate enough pool first pub fits alpha outside context values nonce).length = 11 := by
  simp [candidate]

/-- None of the hidden canonical digest replies is requested by this scan.
Its only inner label belongs to the four-byte sequence component. -/
theorem candidate_inner (nonce : SourceByteBounds.Nonce) (middle : Middle)
    (present : Sum.inr middle ∈ candidate enough pool first pub fits alpha outside context values nonce) :
    middle = alpha (sequenceInput enough nonce.1) := by
  simpa [candidate] using present

theorem candidate_replay (nonce : SourceByteBounds.Nonce) (routing : State (Outside32 bound) Middle) :
    replay alpha routing (candidate enough pool first pub fits alpha outside context values nonce) =
      replay alpha routing (candidateLabels enough pool first pub fits alpha outside context values nonce) := by
  simp only [candidate, candidateLabels, replay_append]
  have pairs := replay_pairs alpha
    (replay alpha routing [.inl (sequenceInput enough nonce.1), .inr (alpha (sequenceInput enough nonce.1))])
    (List.ofFn (fun gate : Fin 9 => CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values nonce, gate)))
  simpa only [List.flatMap, List.map_ofFn, Function.comp_def] using pairs.symm

/-- Success includes its accepted attempt, and exhaustion includes the
whole bounded schedule. Both retain exactly the source's final owner map. -/
theorem consumed_replay {count : Nat} {Payload Value : Type}
    (nonces : Fin count → SourceByteBounds.Nonce)
    (released : SigningPostGame.Outcome count Payload Value) (routing : State (Outside32 bound) Middle) :
    replay alpha routing (SourcePostRouting.consumed
      (fun index => candidate enough pool first pub fits alpha outside context values (nonces index)) released) =
    replay alpha routing (SourcePostRouting.consumed
      (fun index => candidateLabels enough pool first pub fits alpha outside context values (nonces index)) released) := by
  cases released with
  | none =>
    have same := replay_flatMap_congr alpha routing (List.ofFn (id : Fin count → Fin count))
      (fun index => candidate enough pool first pub fits alpha outside context values (nonces index))
      (fun index => candidateLabels enough pool first pub fits alpha outside context values (nonces index))
      (fun index _ initial => candidate_replay enough pool first pub fits alpha outside context values (nonces index) initial)
    simpa only [SourcePostRouting.consumed, List.flatMap, List.map_ofFn, Function.comp_def, id_eq] using same
  | some result =>
    have same := replay_flatMap_congr alpha routing ((List.ofFn (id : Fin count → Fin count)).take (result.1.val + 1))
      (fun index => candidate enough pool first pub fits alpha outside context values (nonces index))
      (fun index => candidateLabels enough pool first pub fits alpha outside context values (nonces index))
      (fun index _ initial => candidate_replay enough pool first pub fits alpha outside context values (nonces index) initial)
    simpa only [SourcePostRouting.consumed, List.flatMap, List.map_take, List.map_ofFn, Function.comp_def, id_eq] using same

/-- Post output, every post raw receipt and final routing state remain
identical. The erased scan does not appear in the actual post query budget. -/
theorem post_observation {count : Nat} {Payload Value Result : Type}
    (nonces : Fin count → SourceByteBounds.Nonce)
    (released : SigningPostGame.Outcome count Payload Value)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (post : OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle) :
    RoutingPrefix.observe alpha beta flat post (replay alpha routing (SourcePostRouting.consumed
      (fun index => candidate enough pool first pub fits alpha outside context values (nonces index)) released)) =
    RoutingPrefix.observe alpha beta flat post (SourcePostRouting.releasedRouting alpha routing
      (fun index => candidateLabels enough pool first pub fits alpha outside context values (nonces index)) released) := by
  rw [consumed_replay]
  rfl

end PQSBImprove.Security.MinimalScan
