/- Public challenge programs inside the literal base-game reduction. A
challenge is computed by an oracle program, not supplied by a hidden full
oracle table. The same base oracle answers direct and challenge queries.
The released-label patch is implemented as a local constant response, while
all other labels execute their original public program.

These are exact deterministic run and query-budget refinements. They do not
assert that the real signer can replace exposed challenge cells by fresh
ones; that coupling and its cache-exposure costs remain separate. -/
import PQSBImprove.Security.SharedBaseQueries
import Introspection.Script.Step2
import Introspection.Script.Queries

namespace PQSBImprove.Security.SharedChallengeReduction
open OracleComp OracleSpec Introspection.Script

variable {X V K P N S M R W G L A : Type} {t : Nat}
abbrev BaseTree (X V N S : Type) (t : Nat) := Introspection.Malleable.Tree X V N S t
abbrev Program (X V A : Type) := OracleComp (X →ₒ V) A

/-- Execute a public oracle program and continue inside the actual pinned
base tree. No key, oracle table, or response is available at construction. -/
def append (program : Program X V A) (next : A → BaseTree X V N S t) : BaseTree X V N S t :=
  OracleComp.construct (C := fun _ => BaseTree X V N S t) next
    (fun input _ rest => .query input rest) program

@[simp] theorem append_pure (value : A) (next : A → BaseTree X V N S t) :
    append (pure value) next = next value := rfl

@[simp] theorem append_query (input : X) (continuation : V → Program X V A)
    (next : A → BaseTree X V N S t) :
    append (liftM ((X →ₒ V).query input) >>= continuation) next =
      .query input (fun value => append (continuation value) next) := rfl

theorem run_append (scheme : Introspection.Malleable.Scheme X V K P N S t)
    (oracle : X → V) (key : K) (program : Program X V A) (next : A → BaseTree X V N S t)
    (requests : Introspection.Malleable.Requests N S t) :
    Introspection.Malleable.run scheme oracle key (append program next) requests =
      Introspection.Malleable.run scheme oracle key
        (next (evalWithAnswerFn (QueryImpl.ofFn oracle) program)) requests := by
  induction program using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input continuation ih =>
    simpa only [append_query, Introspection.Malleable.run, evalWithAnswerFn_bind,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply] using ih (oracle input)

theorem append_within (program : Program X V A) (next : A → BaseTree X V N S t)
    (queries extra : Nat) (bounded : IsTotalQueryBound program queries)
    (continuation : ∀ value, (next value).Within extra) : (append program next).Within (queries + extra) := by
  induction program using OracleComp.inductionOn generalizing queries with
  | pure value =>
    simpa only [append_pure, Nat.add_comm] using tree_within_add (next value) extra (continuation value) queries
  | query_bind input child ih =>
    obtain ⟨positive, remaining⟩ := isTotalQueryBound_query_bind_iff.mp bounded
    have result := Introspection.Malleable.Tree.Within.query input _ (queries - 1 + extra)
      (fun value => ih value (queries - 1) (remaining value))
    have count : queries - 1 + extra + 1 = queries + extra := by omega
    simpa only [append_query, count] using result

def table (challenge : L → Program X V W) (oracle : X → V) : L → W :=
  fun label => evalWithAnswerFn (QueryImpl.ofFn oracle) (challenge label)

def toBase (challenge : L → Program X V W) (next : A → BaseTree X V N S t) :
    Strategy X V L W A → BaseTree X V N S t
  | .done output => next output
  | .chal label continuation => append (challenge label)
      (fun word => toBase challenge next (continuation word))
  | .hash input continuation => .query input (fun value => toBase challenge next (continuation value))

theorem run_toBase (scheme : Introspection.Malleable.Scheme X V K P N S t)
    (oracle : X → V) (key : K) (challenge : L → Program X V W)
    (next : A → BaseTree X V N S t) (strategy : Strategy X V L W A)
    (requests : Introspection.Malleable.Requests N S t) :
    Introspection.Malleable.run scheme oracle key (toBase challenge next strategy) requests =
      Introspection.Malleable.run scheme oracle key (next (strategy.run oracle (table challenge oracle))) requests := by
  induction strategy with
  | done output => rfl
  | chal label continuation ih =>
    rw [toBase, run_append]
    exact ih _
  | hash input continuation ih => exact ih _

theorem run_toBase_eq (scheme : Introspection.Malleable.Scheme X V K P N S t)
    (oracle : X → V) (key : K) (challenge : L → Program X V W)
    (next : A → BaseTree X V N S t) (strategy : Strategy X V L W A)
    (requests : Introspection.Malleable.Requests N S t) :
    Introspection.Malleable.run scheme oracle key (toBase challenge next strategy) requests =
      Introspection.Malleable.run scheme oracle key (strategy.toBase (table challenge oracle) next) requests := by
  rw [run_toBase, Strategy.run_toBase]

/-- Original hash and challenge budgets are counted together, including
unused budget passed to the continuation after the first phase. -/
theorem toBase_within (challenge : L → Program X V W) (cost : Nat)
    (challengeBound : ∀ label, IsTotalQueryBound (challenge label) cost)
    (next : A → BaseTree X V N S t) (hashLeaf challengeLeaf : A → Nat → Prop) (extra : Nat)
    (nextBound : ∀ output hashes challenges, hashLeaf output hashes → challengeLeaf output challenges →
      (next output).Within (hashes + cost * challenges + extra))
    (strategy : Strategy X V L W A) (hashes challenges : Nat)
    (hashBound : strategy.HashWithin hashLeaf hashes)
    (chalBound : strategy.Within challengeLeaf challenges) :
    (toBase challenge next strategy).Within (hashes + cost * challenges + extra) := by
  induction hashBound generalizing challenges with
  | done output hashes leaf =>
    cases chalBound with
    | done _ _ cleaf => exact nextBound _ _ _ leaf cleaf
  | chal label continuation hashes children ih =>
    cases chalBound with
    | chal _ _ challenges remaining =>
      have result := append_within (challenge label) _ cost (hashes + cost * challenges + extra)
        (challengeBound label) (fun value => ih value challenges (remaining value))
      have count : cost + (hashes + cost * challenges + extra) = hashes + cost * (challenges + 1) + extra := by
        simp only [Nat.mul_add, Nat.mul_one]
        omega
      simpa only [toBase, count] using result
  | hash input continuation hashes children ih =>
    cases chalBound with
    | hash _ _ challenges remaining =>
      have result := Introspection.Malleable.Tree.Within.query input _ (hashes + cost * challenges + extra)
        (fun value => ih value challenges (remaining value))
      have count : hashes + cost * challenges + extra + 1 = hashes + 1 + cost * challenges + extra := by omega
      simpa only [toBase, count] using result

def patched [DecidableEq L] (challenge : L → Program X V W) (label : L) (value : W) : L → Program X V W :=
  Function.update challenge label (pure value)

theorem table_patched [DecidableEq L] (challenge : L → Program X V W) (oracle : X → V)
    (label : L) (value : W) :
    table (patched challenge label value) oracle = Function.update (table challenge oracle) label value := by
  funext other
  by_cases same : other = label
  · subst other
    simp [table, patched]
  · simp only [table, patched, Function.update_of_ne same]

theorem patched_bound [DecidableEq L] (challenge : L → Program X V W) (cost : Nat)
    (bounded : ∀ label, IsTotalQueryBound (challenge label) cost) (label : L) (value : W) :
    ∀ other, IsTotalQueryBound (patched challenge label value other) cost := by
  intro other
  by_cases same : other = label
  · subst other
    simp only [patched, Function.update_self]
    trivial
  · simpa only [patched, Function.update_of_ne same] using bounded other

variable (construction : Construction X V K P N S t W G)

def simTree [DecidableEq M] [DecidableEq R] (challenge : M × R → Program X V W)
    (nonce : R) (simulator : SimTree X V N S t (G × W)) (adversary : Tree X V M R W G) :
    BaseTree X V N S t :=
  toBase challenge (fun
    | .output message other payload => construction.outTree (message, other, payload)
    | .request message next => simulator.toBase (fun output =>
        toBase (patched challenge (message, nonce) output.2) construction.outTree
          (next (some (nonce, output.1))))) adversary

def botTree (challenge : M × R → Program X V W) (adversary : Tree X V M R W G) : BaseTree X V N S t :=
  toBase challenge (fun
    | .output message nonce payload => construction.outTree (message, nonce, payload)
    | .request _ next => toBase challenge construction.outTree (next none)) adversary

/-- The exact run includes the full actual signing-request transcript. The
only local challenge patch is the original released `(message, nonce)`. -/
theorem run_simTree [DecidableEq M] [DecidableEq R] (challenge : M × R → Program X V W)
    (oracle : X → V) (key : K) (nonce : R) (simulator : SimTree X V N S t (G × W))
    (adversary : Tree X V M R W G) (requests : Introspection.Malleable.Requests N S t) :
    Introspection.Malleable.run construction.base oracle key
      (simTree construction challenge nonce simulator adversary) requests =
      Introspection.Malleable.run construction.base oracle key
        (construction.simTree (table challenge oracle) nonce simulator adversary) requests := by
  rw [simTree, Construction.simTree, run_toBase, Strategy.run_toBase]
  cases adversary.run oracle (table challenge oracle) with
  | output message other payload => rfl
  | request message next =>
    rw [SimTree.run_toBase, SimTree.run_toBase]
    cases simulator.run construction.base oracle key requests with
    | none => rfl
    | some output =>
      simp only [Option.bind_some]
      rw [run_toBase_eq, table_patched]

theorem run_botTree (challenge : M × R → Program X V W) (oracle : X → V) (key : K)
    (adversary : Tree X V M R W G) (requests : Introspection.Malleable.Requests N S t) :
    Introspection.Malleable.run construction.base oracle key (botTree construction challenge adversary) requests =
      Introspection.Malleable.run construction.base oracle key
        (construction.botTree (table challenge oracle) adversary) requests := by
  rw [botTree, Construction.botTree, run_toBase, Strategy.run_toBase]
  cases adversary.run oracle (table challenge oracle) with
  | output message nonce payload => rfl
  | request message next => exact run_toBase_eq _ _ _ _ _ _ _

theorem wins_simTree [DecidableEq M] [DecidableEq R] (challenge : M × R → Program X V W)
    (oracle : X → V) (key : K) (nonce : R) (simulator : SimTree X V N S t (G × W))
    (adversary : Tree X V M R W G) :
    Introspection.Malleable.wins construction.base oracle key
      (simTree construction challenge nonce simulator adversary) ↔
      Introspection.Malleable.wins construction.base oracle key
        (construction.simTree (table challenge oracle) nonce simulator adversary) := by
  simp only [Introspection.Malleable.wins, run_simTree]

theorem wins_botTree (challenge : M × R → Program X V W) (oracle : X → V) (key : K)
    (adversary : Tree X V M R W G) :
    Introspection.Malleable.wins construction.base oracle key (botTree construction challenge adversary) ↔
      Introspection.Malleable.wins construction.base oracle key
        (construction.botTree (table challenge oracle) adversary) := by
  simp only [Introspection.Malleable.wins, run_botTree]

/-- Public challenge evaluation costs are charged on both adversary phases;
the patched label uses fewer queries and needs no additional budget. -/
theorem simTree_within [DecidableEq M] [DecidableEq R]
    (challenge : M × R → Program X V W) (cost : Nat)
    (challengeBound : ∀ label, IsTotalQueryBound (challenge label) cost)
    (nonce : R) (simulator : SimTree X V N S t (G × W)) (adversary : Tree X V M R W G)
    (hashes challenges simulatorQueries : Nat) (hashBound : adversary.HashWithin hashes)
    (chalBound : adversary.Within challenges) (simulatorBound : simulator.Within simulatorQueries) :
    (simTree construction challenge nonce simulator adversary).Within
      (hashes + cost * challenges + simulatorQueries) := by
  refine toBase_within challenge cost challengeBound _ Move.HashWithin Move.Within simulatorQueries ?_
    adversary hashes challenges hashBound chalBound
  intro output remainingHashes remainingChallenges hhash hchal
  cases output with
  | output message other payload => exact .done _ _ _
  | request message next =>
    have count : remainingHashes + cost * remainingChallenges + simulatorQueries =
        simulatorQueries + (remainingHashes + cost * remainingChallenges) := by omega
    rw [count]
    refine SimTree.toBase_within _ (remainingHashes + cost * remainingChallenges) (fun output => ?_)
      simulator simulatorQueries simulatorBound
    simpa only [Nat.add_zero] using
        toBase_within (patched challenge (message, nonce) output.2) cost
          (patched_bound challenge cost challengeBound (message, nonce) output.2)
          construction.outTree (fun _ _ => True) (fun _ _ => True) 0
          (fun _ _ _ _ _ => .done _ _ _) (next (some (nonce, output.1)))
          remainingHashes remainingChallenges (hhash _) (hchal _)

theorem botTree_within (challenge : M × R → Program X V W) (cost : Nat)
    (challengeBound : ∀ label, IsTotalQueryBound (challenge label) cost)
    (adversary : Tree X V M R W G) (hashes challenges : Nat)
    (hashBound : adversary.HashWithin hashes) (chalBound : adversary.Within challenges) :
    (botTree construction challenge adversary).Within (hashes + cost * challenges) := by
  simpa only [botTree, Nat.add_zero] using
    toBase_within challenge cost challengeBound _ Move.HashWithin Move.Within 0
      (fun output remainingHashes remainingChallenges hhash hchal => by
        cases output with
        | output message nonce payload => exact .done _ _ _
        | request message next =>
          exact toBase_within challenge cost challengeBound construction.outTree
            (fun _ _ => True) (fun _ _ => True) 0 (fun _ _ _ _ _ => .done _ _ _)
            (next none) remainingHashes remainingChallenges (hhash _) (hchal _))
      adversary hashes challenges hashBound chalBound

/-- Every input is public: a public challenge program, the public-key
adversary sampler, and a public offered nonce/request-tree sampler. A missing
offered tree uses the actual all-failed base reduction. -/
def simReduction [DecidableEq M] [DecidableEq R]
    (challenge : P → M × R → Program X V W)
    (offered : P → ProbComp (Option (R × SimTree X V N S t (G × W))))
    (adversary : Introspection.Script.Adversary X V P M R W G) :
    Introspection.Malleable.Adversary X V P N S t := fun publicKey => do
  let tree ← adversary publicKey
  let selected ← offered publicKey
  pure (match selected with
    | none => botTree construction (challenge publicKey) tree
    | some (nonce, simulator) => simTree construction (challenge publicKey) nonce simulator tree)

def botReduction (challenge : P → M × R → Program X V W)
    (adversary : Introspection.Script.Adversary X V P M R W G) :
    Introspection.Malleable.Adversary X V P N S t := fun publicKey =>
  botTree construction (challenge publicKey) <$> adversary publicKey

theorem simReduction_within [DecidableEq M] [DecidableEq R]
    (challenge : P → M × R → Program X V W)
    (offered : P → ProbComp (Option (R × SimTree X V N S t (G × W))))
    (adversary : Introspection.Script.Adversary X V P M R W G)
    (cost hashes challenges simulatorQueries : Nat)
    (challengeBound : ∀ publicKey label, IsTotalQueryBound (challenge publicKey label) cost)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges)
    (simulatorBound : ∀ publicKey nonce simulator,
      some (nonce, simulator) ∈ support (offered publicKey) → simulator.Within simulatorQueries) :
    ∀ publicKey, ∀ tree ∈ support (simReduction construction challenge offered adversary publicKey),
      tree.Within (hashes + cost * challenges + simulatorQueries) := by
  intro publicKey tree supported
  obtain ⟨original, originalPresent, selected⟩ := mem_support_bind_peel (adversary publicKey) _ supported
  obtain ⟨choice, choicePresent, returned⟩ := mem_support_bind_peel (offered publicKey) _ selected
  simp only [mem_support_pure_iff] at returned
  subst tree
  cases choice with
  | none =>
    exact tree_within_add _ _ (botTree_within construction (challenge publicKey) cost
      (challengeBound publicKey) original hashes challenges
      (hashBound publicKey original originalPresent) (chalBound publicKey original originalPresent)) simulatorQueries
  | some pair =>
    exact simTree_within construction (challenge publicKey) cost (challengeBound publicKey) pair.1 pair.2
      original hashes challenges simulatorQueries (hashBound publicKey original originalPresent)
      (chalBound publicKey original originalPresent) (simulatorBound publicKey pair.1 pair.2 choicePresent)

theorem botReduction_within (challenge : P → M × R → Program X V W)
    (adversary : Introspection.Script.Adversary X V P M R W G) (cost hashes challenges : Nat)
    (challengeBound : ∀ publicKey label, IsTotalQueryBound (challenge publicKey label) cost)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    ∀ publicKey, ∀ tree ∈ support (botReduction construction challenge adversary publicKey),
      tree.Within (hashes + cost * challenges) := by
  intro publicKey tree present
  simp only [botReduction, support_map] at present
  obtain ⟨original, supported, rfl⟩ := (Set.mem_image _ _ _).mp present
  exact botTree_within construction (challenge publicKey) cost (challengeBound publicKey) original
    hashes challenges (hashBound publicKey original supported) (chalBound publicKey original supported)

/-- The original literal successful-reply base event is bounded by the
public compiled adversary. The empty offer has zero mass on the left; its
chosen all-failed fallback can only add winning mass on the right. -/
theorem offered_event_le [DecidableEq M] [DecidableEq R]
    (challenge : P → M × R → Program X V W)
    (offered : P → ProbComp (Option (R × SimTree X V N S t (G × W))))
    (adversary : Introspection.Script.Adversary X V P M R W G)
    (oracle : X → V) (key : K) :
    Pr{let tree ← adversary (construction.base.pk key);
       let selected ← offered (construction.base.pk key)}[
      match selected with
      | none => False
      | some (nonce, simulator) => Introspection.Malleable.wins construction.base oracle key
          (construction.simTree (table (challenge (construction.base.pk key)) oracle) nonce simulator tree)] ≤
    Pr{let tree ← simReduction construction challenge offered adversary (construction.base.pk key)}[
      Introspection.Malleable.wins construction.base oracle key tree] := by
  simp only [simReduction, prEvent_norm]
  apply Introspection.Malleable.CommitReveal.prEvent_bind_mono
  intro tree _
  apply prEvent_mono
  intro selected wins
  cases selected with
  | none => exact False.elim wins
  | some pair => exact (wins_simTree construction _ _ _ _ _ _).mpr wins

open TypedHashChain ByteOracleDomains
open scoped ENNReal

/-- The public program-valued simulator reduction is a valid adversary in
the original uniform full-byte game. This statement neither conditions on
lazy private tables nor gives the reduction a precomputed table of H. -/
theorem sim_advantage_le {bound t : Nat} (enough : 520 ≤ bound)
    (allowed : (Fin t → Option (Introspection.Malleable.HashChain.Sel 113 1)) →
      Fin t → Introspection.Malleable.HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → Introspection.Malleable.HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (construction : Construction (FullInput bound) Item ByteChainSecurity.Key (Fin 113 → Item)
      (Introspection.Malleable.HashChain.Sel 113 1) (Introspection.Malleable.HashChain.Val Item Item) t W G)
    (baseEq : construction.base = fullScheme bound enough
      (ByteChainSecurity.honestScheme allowed permutations admissible positive))
    [DecidableEq M] [DecidableEq R]
    (challenge : (Fin 113 → Item) → M × R → Program (FullInput bound) Item W)
    (offered : (Fin 113 → Item) → ProbComp (Option (R × SimTree (FullInput bound) Item
      (Introspection.Malleable.HashChain.Sel 113 1) (Introspection.Malleable.HashChain.Val Item Item) t (G × W))))
    (adversary : Introspection.Script.Adversary (FullInput bound) Item (Fin 113 → Item) M R W G)
    (cost hashes challenges simulatorQueries : Nat)
    (challengeBound : ∀ publicKey label, IsTotalQueryBound (challenge publicKey label) cost)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges)
    (simulatorBound : ∀ publicKey nonce simulator,
      some (nonce, simulator) ∈ support (offered publicKey) → simulator.Within simulatorQueries) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← construction.base.keygen (liftFull tables);
       let tree ← simReduction construction challenge offered adversary (construction.base.pk key)}[
      Introspection.Malleable.wins construction.base (liftFull tables) key tree] ≤
      ByteChainSecurity.securityBound (hashes + cost * challenges + simulatorQueries) := by
  have bounded := simReduction_within construction challenge offered adversary cost hashes challenges
    simulatorQueries challengeBound hashBound chalBound simulatorBound
  rw [baseEq]
  exact ByteChainSecurity.full_advantage_le bound enough allowed permutations admissible positive
    (simReduction construction challenge offered adversary) _ bounded

theorem bot_advantage_le {bound t : Nat} (enough : 520 ≤ bound)
    (allowed : (Fin t → Option (Introspection.Malleable.HashChain.Sel 113 1)) →
      Fin t → Introspection.Malleable.HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → Introspection.Malleable.HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (construction : Construction (FullInput bound) Item ByteChainSecurity.Key (Fin 113 → Item)
      (Introspection.Malleable.HashChain.Sel 113 1) (Introspection.Malleable.HashChain.Val Item Item) t W G)
    (baseEq : construction.base = fullScheme bound enough
      (ByteChainSecurity.honestScheme allowed permutations admissible positive))
    (challenge : (Fin 113 → Item) → M × R → Program (FullInput bound) Item W)
    (adversary : Introspection.Script.Adversary (FullInput bound) Item (Fin 113 → Item) M R W G)
    (cost hashes challenges : Nat)
    (challengeBound : ∀ publicKey label, IsTotalQueryBound (challenge publicKey label) cost)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashes)
    (chalBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within challenges) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← construction.base.keygen (liftFull tables);
       let tree ← botReduction construction challenge adversary (construction.base.pk key)}[
      Introspection.Malleable.wins construction.base (liftFull tables) key tree] ≤
      ByteChainSecurity.securityBound (hashes + cost * challenges) := by
  have bounded := botReduction_within construction challenge adversary cost hashes challenges
    challengeBound hashBound chalBound
  rw [baseEq]
  exact ByteChainSecurity.full_advantage_le bound enough allowed permutations admissible positive
    (botReduction construction challenge adversary) _ bounded

end PQSBImprove.Security.SharedChallengeReduction
