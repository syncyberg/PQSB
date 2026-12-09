/- Close the public decoder's equal-tag exception at the actual recovered
original source. Generated root replies are derived from its complete good
execution. Visible collision safety supplies the distinct-length exclusion;
no comparison with a globally equal hash oracle is assumed. -/
import PQSBImprove.Security.RetainedTagDisjoint
import PQSBImprove.Security.PatchedWitnessDecoder
import PQSBImprove.Security.PublicPatchRouting

namespace PQSBImprove.Security.RecoveredTagDisjoint
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Generator Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash CausalByteHistory LazyDoubleHash

attribute [local irreducible] PrefixCounting.observation GeneratedRecovered.client
  GeneratedPool.rawScan GeneratedPool.root ByteDoubleHash.compile

variable {bound : Nat}

/-- The actual recovered byte source supplies every honest first hash. -/
theorem generated_values {Result : Type} (enough : 520 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (empty _ _)).2.failed = false)
    (index : Fin 113) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (empty _ _)
    (PatchedWitnessDecoder.typed (CompletionExecution.byteSource (by omega) result.2, terminal)).1
      (OracleDisclosure.secrets (ReferenceKeys.references cells offsets) index) =
      GeneratedPool.tags (by omega) cells offsets alpha index := by
  change (OraclePrimitives.algorithms (CompletionExecution.byteSource (by omega)
    (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (empty _ _)).2,
    terminal)).sha256 (ReferenceKeys.references cells offsets index).bytes = _
  rw [GeneratedRecovered.algorithms_eq]
  exact GeneratedRecovered.recovered_sha (by omega) cells offsets alpha beta flat
    (GeneratedRecovered.terminalBytes terminal) continuation good index

/-- The decoder's private exceptional equality is excluded from public
receipt inequalities. The branch selector itself remains unchanged. -/
theorem of_values (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (tables : FullTables bound) (output : WitnessBaseReduction.Output) (roots : Fin 113 → Item)
    (tags : Fin 113 → Middle) (same : ∀ index, (PatchedWitnessDecoder.typed tables).1 (roots index) = tags index)
    (different : ∀ gate index, CanonicalBlocks.responseEquiv.symm (patch.words gate) ≠ tags index) :
    ¬ PatchedWitnessDecoder.EqualTag enough patch tables output roots := by
  rintro ⟨_, gate, index, _, equal⟩
  exact different gate index (equal.trans (same index))

/-- The original full source and the visible prefix may have different
continuations. Both are literal generated executions with the same alpha;
only visible receipts enter the collision-safety event. -/
theorem visible {Nonce Before Result : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (selected : Nonce) (visited : selected ∈ attempted) (words : FixedQueries.AllWords)
    (addresses : Fin 9 → Outside32 bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (client : List Middle → OracleComp (byteSpec bound) Result)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets client)) (empty _ _)).2.failed = false)
    (post : QueryLog (splitSpec bound)) (output : WitnessBaseReduction.Output) :
    let pre := (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets before)) (empty _ _)).1.2
    let scan := SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words
    let actual := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets client)) (empty _ _)
    ¬ ObservedCompletion.RawCollision (unlabel (by omega) (pre ++ scan ++ post)) →
      ¬ PatchedWitnessDecoder.EqualTag enough (PublicPatchRouting.patch alpha addresses words)
        (CompletionExecution.byteSource (by omega) actual.2, terminal) output
        (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) := by
  dsimp only
  intro safe
  apply of_values enough (PublicPatchRouting.patch alpha addresses words) _ output _
    (GeneratedPool.tags (by omega) cells offsets alpha)
  · exact generated_values enough cells offsets client alpha beta flat terminal good
  · exact RetainedTagDisjoint.disjoint enough pool first pub fits outside context values nonces attempted selected visited words
      cells offsets before alpha beta flat post safe

end PQSBImprove.Security.RecoveredTagDisjoint
