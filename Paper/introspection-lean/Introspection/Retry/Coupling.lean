import Introspection.Retry.Game

/-! Deterministic part of Corollary 1. On an execution in which the nonces of
    the executed rounds are distinct, were not queried before the signing
    request, and the nonces of the failed rounds are not queried afterwards, the
    retry game is the single-round game of the round at which the signer stops. -/
namespace Introspection.Retry
open RowClient

section observe
variable {M₀ R N S : Type}

theorem observe_reduce (ρ : R) (adv : Adversary M₀ R N S) (o : (M₀ × R) × S → Bool) :
    observe (reduce ρ adv) o = (lift ρ (observe adv o).1,(observe adv o).2) := by
  induction adv with
  | done c => rfl
  | ask x next ih => simp only [reduce,observe,ih]

theorem depth_length {X A : Type} (t : ClientTree X A) (q : Nat) (h : DepthBound t q)
    (o : X → Bool) : (observe t o).2.length ≤ q := by
  induction t generalizing q with
  | done a => simp [observe]
  | ask x next ih =>
    cases q with
    | zero => exact (h : False).elim
    | succ q =>
      simp only [observe,List.length_cons]
      exact Nat.succ_le_succ (ih _ q (h _))

/-- The budget bounds the number of queries before the request plus the number
    after it, whatever table the continuation reads. -/
theorem within_length (adv : Adversary M₀ R N S) (q : Nat) (base : (M₀ × R) × S → Bool)
    (reply : Reply R N S) (hq : Within reply adv q) :
    match (observe adv base).1 with
    | .finish _ => (observe adv base).2.length ≤ q
    | .request _ next =>
        ∀ o, (observe adv base).2.length + (observe (next reply) o).2.length ≤ q := by
  induction adv generalizing q with
  | done c =>
    cases c with
    | finish c => simp [observe]
    | request m next =>
      intro o
      simpa [observe] using depth_length _ q hq o
  | ask x next ih =>
    cases q with
    | zero => exact (hq : False).elim
    | succ q =>
      have h := ih (base x) q (hq _)
      simp only [observe]
      cases hp : (observe (next (base x)) base).1 with
      | finish c =>
        simp only [hp] at h
        simpa using h
      | request m nxt =>
        simp only [hp] at h
        intro o
        have := h o
        simp only [List.length_cons]
        omega

/-- The reduction keeps the query budget, for every reply of the single round. -/
theorem reduce_within (ρ : R) (adv : Adversary M₀ R N S) (q : Nat)
    (reply : Protocol.Reply N S) (hq : Within (reply.map (fun ps => (ρ,ps))) adv q) :
    RowClient.Within reply (reduce ρ adv) q := by
  induction adv generalizing q with
  | done c =>
    cases c with
    | finish c => trivial
    | request m next => exact hq
  | ask x next ih =>
    cases q with
    | zero => exact (hq : False).elim
    | succ q => exact fun b => ih b q (hq b)

end observe

section signer
variable {R N S : Type} [DecidableEq R] [DecidableEq S]

/-- The retry signer on rows that are unread and distinct. If the rounds before
    `j` fail on a fresh row and round `j` succeeds on a fresh row or is the last
    one, the signer stops at round `j`: its reply and the cache of that row are
    those of round `j` alone, and rows of other nonces are unchanged. -/
theorem retrySign_stop {T : Nat} (rounds : Fin T → R × List (List (Attempt N S)))
    (c : R → Cache S) (j : Fin T)
    (hfail : ∀ i, i < j → roundOk (rounds i).2 = false)
    (hstop : roundOk (rounds j).2 = true ∨ j.val + 1 = T)
    (hfresh : ∀ i, i ≤ j → c (rounds i).1 = fun _ => none)
    (hdist : ∀ i i', i < i' → i' ≤ j → (rounds i).1 ≠ (rounds i').1) :
    (retrySign T rounds c).1 =
        ((sign (rounds j).2).real (fun _ => none)).1.map (fun ps => ((rounds j).1,ps)) ∧
      (retrySign T rounds c).2 (rounds j).1 = ((sign (rounds j).2).real (fun _ => none)).2 ∧
      ∀ ρ, (∀ i, i ≤ j → ρ ≠ (rounds i).1) → (retrySign T rounds c).2 ρ = c ρ := by
  induction T generalizing c with
  | zero => exact Fin.elim0 j
  | succ T ih =>
    cases j using Fin.cases with
    | zero =>
      have h0 := hfresh 0 le_rfl
      cases hr : ((sign (rounds 0).2).real (fun _ => none)).1 with
      | some pairs =>
        simp only [retrySign,h0,hr,Option.map_some,Function.update_self,true_and]
        intro ρ hρ
        exact Function.update_of_ne (hρ 0 le_rfl) _ _
      | none =>
        have hT : T = 0 := by
          rcases hstop with h | h
          · simp [roundOk,hr] at h
          · simpa using h
        subst hT
        simp only [retrySign,h0,hr,Option.map_none,Function.update_self,true_and]
        intro ρ hρ
        exact Function.update_of_ne (hρ 0 le_rfl) _ _
    | succ j =>
      have h0 := hfresh 0 (Fin.zero_le _)
      have hr : ((sign (rounds 0).2).real (fun _ => none)).1 = none := by
        have := hfail 0 (Fin.succ_pos j)
        simpa [roundOk] using this
      have hne (i : Fin T) (hi : i ≤ j) : (rounds i.succ).1 ≠ (rounds 0).1 :=
        (hdist 0 i.succ (Fin.succ_pos i) (Fin.succ_le_succ_iff.mpr hi)).symm
      obtain ⟨h1,h2,h3⟩ := ih (fun i => rounds i.succ)
        (Function.update c (rounds 0).1 ((sign (rounds 0).2).real (fun _ => none)).2) j
        (fun i hi => hfail i.succ (Fin.succ_lt_succ_iff.mpr hi))
        (hstop.imp_right (fun h => by simpa using h))
        (fun i hi => by
          rw [Function.update_of_ne (hne i hi)]
          exact hfresh i.succ (Fin.succ_le_succ_iff.mpr hi))
        (fun i i' hlt hle => hdist i.succ i'.succ (Fin.succ_lt_succ_iff.mpr hlt)
          (Fin.succ_le_succ_iff.mpr hle))
      simp only [retrySign,h0,hr]
      refine ⟨h1,h2,?_⟩
      intro ρ hρ
      rw [h3 ρ (fun i hi => hρ i.succ (Fin.succ_le_succ_iff.mpr hi))]
      exact Function.update_of_ne (hρ 0 (Fin.zero_le _)) _ _

end signer

section game
variable {K M₀ R N S : Type} [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

/-- The nonce components of the client's puzzle queries before its final move. -/
def preNonces (base : (M₀ × R) × S → Bool) (adv : Adversary M₀ R N S) : List R :=
  (observe adv base).2.map (fun x => x.1.2)

/-- The nonce components of the puzzle queries that a single-round client makes
    after its signing request in the real single-round game. -/
def postNonces (base : (M₀ × R) × S → Bool) (slots : List (List (Attempt N S)))
    (adv : Protocol.Adversary (M₀ × R) N S) : List R :=
  match (observe adv base).1 with
  | .finish _ => []
  | .request m next =>
    let run := (sign slots).real (preCache base m (observe adv base).2)
    (observe (next run.1) (cached base m run.2)).2.map (fun x => x.1.2)

/-- The nonce events of Corollary 1 for a signer that stops at round `j`. One
    of the nonces of the rounds up to `j` was queried by the client before the
    signing request, or two of them coincide, or the nonce of a failed round
    before `j` is queried afterwards, in the single-round game of round `j`. -/
def nonceBad {T : Nat} (base : (M₀ × R) × S → Bool)
    (rounds : Fin T → R × List (List (Attempt N S))) (adv : Adversary M₀ R N S)
    (j : Fin T) : Prop :=
  (∃ i, i ≤ j ∧ (rounds i).1 ∈ preNonces base adv) ∨
  (∃ i i', i < i' ∧ i' ≤ j ∧ (rounds i).1 = (rounds i').1) ∨
  (∃ i, i < j ∧ (rounds i).1 ∈ postNonces base (rounds j).2 (reduce (rounds j).1 adv))

/-- Outside the nonce events, a win in the retry game is a win of the reduction
    in the single-round game of the round `j` at which the signer stops. -/
theorem game_le_round {T : Nat} (verify : K → N → S → Bool) (keys : List K)
    (base : (M₀ × R) × S → Bool) (rounds : Fin T → R × List (List (Attempt N S)))
    (adv : Adversary M₀ R N S) (j : Fin T)
    (hfail : ∀ i, i < j → roundOk (rounds i).2 = false)
    (hstop : roundOk (rounds j).2 = true ∨ j.val + 1 = T)
    (hgood : ¬ nonceBad base rounds adv j)
    (hwin : game verify keys base rounds adv = true) :
    Protocol.realGame verify keys base (rounds j).2 (reduce (rounds j).1 adv) = true := by
  unfold nonceBad preNonces postNonces at hgood
  unfold game at hwin
  unfold Protocol.realGame
  simp only [observe_reduce] at hgood ⊢
  cases hp : (observe adv base).1 with
  | finish c =>
    simp only [hp] at hwin
    simpa [lift,wins,Protocol.wins] using hwin
  | request m next =>
    simp only [hp,lift] at hwin hgood ⊢
    have hpre (i : Fin T) (hi : i ≤ j) :
        preCache base (m,(rounds i).1) (observe adv base).2 = fun _ => none := by
      funext s
      have : ((m,(rounds i).1),s) ∉ (observe adv base).2 := fun hin =>
        hgood (Or.inl ⟨i,hi,List.mem_map.mpr ⟨_,hin,rfl⟩⟩)
      simp [preCache,this]
    obtain ⟨h1,h2,h3⟩ := retrySign_stop rounds
      (fun ρ => preCache base (m,ρ) (observe adv base).2) j hfail hstop hpre
      (fun i i' hlt hle he => hgood (Or.inr (Or.inl ⟨i,i',hlt,hle,he⟩)))
    rw [hpre j le_rfl] at hgood ⊢
    set single := (sign (rounds j).2).real (fun _ => none) with hsingle
    set run := retrySign T rounds (fun ρ => preCache base (m,ρ) (observe adv base).2) with hrun
    set o := cachedAll base m run.2 with ho
    set o' := cached base (m,(rounds j).1) single.2 with ho'
    rw [h1] at hwin
    have hobs : observe (next (single.1.map fun ps => ((rounds j).1,ps))) o' =
        observe (next (single.1.map fun ps => ((rounds j).1,ps))) o := by
      apply observe_congr
      intro x hx
      rcases x with ⟨⟨msg,ρ⟩,s⟩
      by_cases hm : msg = m
      · subst msg
        by_cases hρ : ρ = (rounds j).1
        · subst ρ
          simp [ho,ho',cachedAll,cached,h2]
        · have hother : ∀ i, i ≤ j → ρ ≠ (rounds i).1 := by
            intro i hi he
            rcases lt_or_eq_of_le hi with hlt | heq
            · exact hgood (Or.inr (Or.inr ⟨i,hlt,List.mem_map.mpr ⟨_,hx,he⟩⟩))
            · exact hρ (heq ▸ he)
          have hfst : ((m,ρ) : M₀ × R) ≠ (m,(rounds j).1) := fun he => hρ (congrArg Prod.snd he)
          simp only [ho,ho',cachedAll,cached,hfst,ite_false,ite_true,h3 ρ hother,preCache]
          split <;> rfl
      · have hfst : ((msg,ρ) : M₀ × R) ≠ (m,(rounds j).1) := fun he => hm (congrArg Prod.fst he)
        simp [ho,ho',cachedAll,cached,hm,hfst]
    rw [hobs]
    set out := (observe (next (single.1.map fun ps => ((rounds j).1,ps))) o).1 with hout
    simp only [wins,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hwin
    obtain ⟨⟨hfresh,hver⟩,hall⟩ := hwin
    have hne : out.1.1 ≠ m := fun he => hfresh (by rw [he])
    have hne' : out.1 ≠ (m,(rounds j).1) := fun he => hne (congrArg Prod.fst he)
    simp only [Protocol.wins,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨fun he => hne' (Option.some.inj he).symm,hver⟩,?_⟩
    intro p hp'
    have := hall p hp'
    simpa [ho,ho',cachedAll,cached,hne,hne'] using this

end game

section stop

/-- The index of the round at which the signer stops when every round runs on
    a fresh message: the first round that succeeds, or the last round. -/
def stopIndex : (T : Nat) → (Fin (T+1) → Bool) → Fin (T+1)
  | 0,_ => 0
  | T+1,ok => if ok 0 then 0 else (stopIndex T (fun j => ok j.succ)).succ

theorem stopIndex_spec (T : Nat) (ok : Fin (T+1) → Bool) :
    (∀ i, i < stopIndex T ok → ok i = false) ∧
      (ok (stopIndex T ok) = true ∨ (stopIndex T ok).val + 1 = T + 1) := by
  induction T with
  | zero => exact ⟨fun i hi => absurd hi (by simp [stopIndex]),Or.inr rfl⟩
  | succ T ih =>
    by_cases h0 : ok 0 = true
    · simp only [stopIndex,h0,ite_true]
      exact ⟨fun i hi => absurd hi (Fin.not_lt_zero i),Or.inl trivial⟩
    · obtain ⟨hf,hs⟩ := ih (fun j => ok j.succ)
      simp only [stopIndex,h0]
      refine ⟨?_,?_⟩
      · intro i hi
        cases i using Fin.cases with
        | zero => simpa using h0
        | succ i => exact hf i (Fin.succ_lt_succ_iff.mp hi)
      · rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (by simpa using hs)

end stop

namespace Execution
variable {P M₀ R N S : Type} {k T : Nat}
variable [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

/-- Round `j` of the execution succeeds on a fresh message. -/
def ok (w : Execution P M₀ R N S k T) (j : Fin T) : Bool :=
  roundOk (List.ofFn (w.attempts j))

variable (w : Execution P M₀ R N S k (T+1))

/-- The round at which the signer stops if every round runs on a fresh message.
    The number of rounds `T_ρ` of the ideal signing execution is `w.stop + 1`. -/
def stop : Fin (T+1) := stopIndex T w.ok

/-- The nonce events of the execution, for the rounds up to `w.stop`. -/
def bad : Prop := nonceBad w.background w.rounds w.adv w.stop

/-- Deterministic form of Corollary 1. A winning execution of the retry game
    has a nonce event, or the reduction wins the single-round game of the round
    at which the signer stops, and all earlier rounds fail on a fresh message. -/
theorem win_cover (verify : P → N → S → Bool) (h : w.win verify) :
    (∃ j, (∀ i, i < j → w.ok i = false) ∧ (w.round j).realWin verify) ∨ w.bad := by
  by_cases hb : w.bad
  · exact Or.inr hb
  · obtain ⟨hf,hs⟩ := stopIndex_spec T w.ok
    exact Or.inl ⟨w.stop,hf,game_le_round verify _ _ w.rounds w.adv w.stop hf hs hb h⟩

end Execution
end Introspection.Retry
