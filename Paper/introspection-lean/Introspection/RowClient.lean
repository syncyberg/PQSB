import Introspection.Protocol
import Introspection.Rows

namespace Introspection.RowClient
open OracleComp OracleSpec Protocol Rows
open scoped ENNReal

variable {M N S : Type} {k D : Nat} [NeZero D]

/-- A row supplies the independent hash digits for the marked signatures.
    All remaining (independent) oracle coordinates can be fixed arbitrarily. -/
def bit (column : S → Option (Fin k)) (other : M × S → Bool)
    (x : M × S) (row : Row k D) : Bool :=
  match column x.2 with
  | none => other x
  | some i => decide (row i = 0)

def compileBits (answer : X → Row k D → Bool) (key : X → M) :
    ClientTree X A → OracleComp (unifSpec + Spec M k D) A
  | .done z => pure z
  | .ask x next => do
    let row ← (unifSpec + Spec M k D).query (.inr (key x))
    compileBits answer key (next (answer x row))

/-- Depth bound allowing adversarial stopping and answer-dependent branching. -/
def DepthBound (t : ClientTree X A) (b : Nat) : Prop :=
  match t,b with
  | .done _,_ => True
  | .ask _ _,0 => False
  | .ask _ next,q+1 => ∀ ans, DepthBound (next ans) q

omit [NeZero D] in
theorem compileBits_budget (t : ClientTree X A) (q : Nat) (h : DepthBound t q)
    (answer : X → Row k D → Bool) (key : X → M) :
    (compileBits answer key t).IsQueryBoundP (fun tag => tag.isRight = true) q := by
  induction t generalizing q with
  | done z => simp [compileBits]
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [compileBits,isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (by omega), fun row => by simpa using ih (answer x row) q (h _)⟩

omit [NeZero D] in
/-- The compiler applies exactly the same sequence of binary oracle answers. -/
theorem compileBits_correct (t : ClientTree X A) (answer : X → Row k D → Bool) (key : X → M)
    (privateImpl : QueryImpl unifSpec Id) (rows : M → Row k D) :
    simulateQ (privateImpl + QueryImpl.ofFn (spec := Spec M k D) rows) (compileBits answer key t) =
      (observe t (fun x => answer x (rows (key x)))).1 := by
  induction t with
  | done z => rfl
  | ask x next ih =>
    simp only [compileBits,simulateQ_bind,simulateQ_spec_query,QueryImpl.add_apply_inr,observe]
    exact ih (answer x (rows (key x)))

/-- Project a complete simulated one-signature client to its final row label.
    Programming the signed row changes the disclosed bits without reading
    additional rows. An abort passes the public value none to the continuation. -/
def compile [DecidableEq M] [DecidableEq S] (column : S → Option (Fin k))
    (other : M × S → Bool) (reply : Reply N S) (adv : Adversary M N S) : Rows.Client M k D := do
  let pre ← compileBits (bit column other) Prod.fst adv
  match pre with
  | .finish c => return c.1
  | .request m next =>
    let answer := fun x row =>
      if x.1 = m ∧ disclosed reply x.2 then true else bit column other x row
    let out ← compileBits answer Prod.fst (next reply)
    return out.1

/-- One joint budget across the signing request. A public signing failure
    can leave the entire unused budget available to the continuation. -/
def Within (reply : Reply N S) (tree : Adversary M N S) (q : Nat) : Prop :=
  match tree,q with
  | .done (.finish _),_ => True
  | .done (.request _ next),n => DepthBound (next reply) n
  | .ask _ _,0 => False
  | .ask _ next,n+1 => ∀ b, Within reply (next b) n

theorem compile_budget [DecidableEq M] [DecidableEq S] (column : S → Option (Fin k))
    (other : M × S → Bool) (reply : Reply N S) (adv : Adversary M N S)
    (q : Nat) (h : Within reply adv q) :
    (compile (D := D) column other reply adv).IsQueryBoundP (fun tag => tag.isRight = true) q := by
  induction adv generalizing q with
  | done step =>
    cases step with
    | finish c => simp [compile,compileBits]
    | request m next =>
      simp only [compile,compileBits,pure_bind]
      apply isQueryBoundP_bind_le (m := 0) (compileBits_budget _ q h _ _) _ (by omega)
      intro x _
      simp
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [compile,compileBits,bind_assoc,isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (by omega),fun row => ih (bit column other x row) q (h _)⟩

theorem compiled_row_bound [DecidableEq M] [DecidableEq S] (column : S → Option (Fin k))
    (other : M × S → Bool) (reply : Reply N S) (adv : Adversary M N S)
    (q : Nat) (h : Within reply adv q) :
    Pr{let z ← (simulateQ (unifFwdImpl (Spec M k D) + (Spec M k D).randomOracle)
      (checkOutput (compile column other reply adv))).run ∅}[z.2 z.1 = some (fun _ => (0 : Fin D))] ≤
      (q+1 : ℝ≥0∞) / (D : ℝ≥0∞)^k :=
  adaptive_row_search _ q (compile_budget _ _ _ _ q h)

/-- Deterministic semantics of the compiled program on a complete underlying
    row table. All independent coordinates outside the marked columns are fixed. -/
theorem compile_correct [DecidableEq M] [DecidableEq S] (column : S → Option (Fin k))
    (other : M × S → Bool) (reply : Reply N S) (adv : Adversary M N S)
    (privateImpl : QueryImpl unifSpec Id) (rows : M → Row k D) :
    let o : M × S → Bool := fun x => bit column other x (rows x.1)
    simulateQ (privateImpl + QueryImpl.ofFn (spec := Spec M k D) rows) (compile column other reply adv) =
      match (observe adv o).1 with
      | .finish c => c.1
      | .request m next => (observe (next reply) (overlay o m reply)).1.1 := by
  dsimp only
  unfold compile
  rw [simulateQ_bind,compileBits_correct]
  cases hp : (observe adv (fun x => bit column other x (rows x.1))).1 with
  | finish c =>
    change simulateQ _ (pure c.1) = _
    rfl
  | request m next =>
    change simulateQ _ (_ >>= _) = _
    rw [simulateQ_bind,compileBits_correct]
    rfl

/-- Pairwise distinct marked signatures admit a column decoder. -/
theorem exists_column (sig : Fin k → S) (h : Function.Injective sig) :
    ∃ col : S → Option (Fin k), ∀ i, col (sig i) = some i := by
  classical
  let col : S → Option (Fin k) := fun s =>
    if hx : ∃ i, sig i = s then some hx.choose else none
  refine ⟨col,fun i => ?_⟩
  have hx : ∃ j, sig j = sig i := ⟨i,rfl⟩
  simp only [col,dite_eq_left hx,Option.some.injEq]
  exact h hx.choose_spec

/-- If a fresh accepted forgery reuses all marked signatures, its underlying
    row consists entirely of zeros. An adaptive choice of signing message and
    the programmed row never enter the independence argument. -/
theorem reused_implies_zero [DecidableEq M] [DecidableEq S]
    (verify : K → N → S → Bool) (keys : List K) (m : M) (reply : Reply N S)
    (c : Candidate M N S) (rows : M → Row k D)
    (column : S → Option (Fin k)) (other : M × S → Bool)
    (covers : ∀ i : Fin k, ∃ p ∈ c.2, column p.2 = some i)
    (hw : wins verify keys (some m)
      (overlay (fun x => bit column other x (rows x.1)) m reply) c = true) :
    rows c.1 = fun _ => 0 := by
  simp only [wins,Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  have fresh : c.1 ≠ m := fun h => hw.1.1 (by simp [h])
  funext i
  obtain ⟨p,hp,hi⟩ := covers i
  have := hw.2 p hp
  simpa [overlay,bit,hi,fresh] using this

end Introspection.RowClient
