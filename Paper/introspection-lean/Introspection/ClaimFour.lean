import Introspection.Sampled
import Introspection.Released
import Introspection.Table
import Mathlib.Data.List.Nodup

namespace Introspection.ClaimFour
open Protocol Security Sampled Collision RowClient OracleComp OracleSpec
open scoped ENNReal
variable {P M N S : Type} {k D : Nat} [NeZero D] [DecidableEq M] [DecidableEq S]

private def world (keys : Fin k → P) (slots : Fin k → List (Attempt N S))
    (a : Adversary M N S) (g : M → S → Fin D) : Execution P M N S k :=
  ⟨keys,slots,fun x => Table.rawBit x (g x.1),a⟩

private theorem output_passes (keys : Fin k → P) (slots : Fin k → List (Attempt N S))
    (a : Adversary M N S) (g : M → S → Fin D) (v : P → N → S → Bool)
    (hw : (world keys slots a g).simWin v) :
    let w := world keys slots a g
    ∀ p ∈ w.trace.output.2, g (Table.label (sign w.data).virtualRun.1 a g) p.2 = 0 := by
  dsimp only
  unfold Execution.simWin simulatedGame at hw
  unfold Execution.trace Transcript.run Table.label
  simp only [world] at hw ⊢
  cases hp : (observe a (fun x => Table.rawBit x (g x.1))).1 with
  | finish c =>
    simp only [hp,wins,Bool.and_eq_true,List.all_eq_true] at hw
    simpa only [hp,Table.rawBit,decide_eq_true_eq] using hw.2
  | request m next =>
    simp only [hp,wins,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
    simp only [hp]
    let r := (sign (List.ofFn slots)).virtualRun.1
    let o : M × S → Bool := fun x => Table.rawBit x (g x.1)
    let c := (observe (next r) (overlay o m r)).1
    have fresh : c.1 ≠ m := fun h => hw.1.1 (by change some m = some c.1; rw [h])
    intro p h
    change g c.1 p.2 = 0
    simpa only [overlay,fresh,false_and,ite_false,o,Table.rawBit,decide_eq_true_eq]
      using (show overlay o m r (c.1,p.2) = true from hw.2 p h)

theorem fixed_tapes [Fintype M] [Fintype S] (v : P → N → S → Bool) (keys : Fin k → P)
    (slots : Fin k → List (Attempt N S)) (a : Adversary M N S) (q : Nat) (hk : 0 < k)
    (hq : Within (sign (List.ofFn slots)).virtualRun.1 a q) :
    Pr{let g ← $ᵗ (M → S → Fin D)}[(world keys slots a g).reused v] ≤ (q+1 : ℝ≥0∞)/D^k := by
  classical
  by_cases h : ∃ g : M → S → Fin D, (world keys slots a g).reused v
  · obtain ⟨g,hg⟩ := h
    obtain ⟨ps,hr,_,_,hn⟩ := Released.output_issued _ v hg hk
    have hl : (ps.map Prod.snd).length = k := by
      simpa [world,Execution.data] using Released.length _ _ hr
    let s (i : Fin k) := (ps.map Prod.snd).get (i.cast hl.symm)
    have hinj : Function.Injective s := hn.injective_get.comp (Fin.cast_injective _)
    apply le_trans ?_ (Table.candidate_bound s hinj (sign (List.ofFn slots)).virtualRun.1 a q hq)
    apply prEvent_mono
    intro g' hw i
    obtain ⟨ps',hr',_,hout,_⟩ := Released.output_issued _ v hw hk
    have he : ps' = ps := Option.some.inj (hr'.symm.trans hr)
    have hout' := hout.trans he
    have mem : s i ∈ ps.map Prod.snd := List.get_mem _ _
    obtain ⟨p,hp,hs⟩ := List.mem_map.mp mem
    rw [← hs]
    exact output_passes keys slots a g' v hw.1 p (by rw [hout']; exact hp)
  · rw [(SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr (fun g hg => h ⟨g,hg⟩)]
    exact zero_le

/-- Claim 4, averaged over key generation, base signing randomness, the
    finite stopped tapes, and the randomized adversary in the reference game. -/
theorem sampled_bound [Fintype M] [Fintype S] [Nonempty M] [Nonempty S] [SampleableType N]
    (scheme : Scheme K P N S) (client : AdversaryGen P M N S k) (B q : Nat) (hk : 0 < k)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ r, Within r a q) :
    Pr{let w ← Sampled.experiment scheme client B D}[w.reused scheme.verify] ≤ (q+1 : ℝ≥0∞)/D^k := by
  unfold Sampled.experiment
  apply prEvent_bind_le_of_forall_le
  intro marks
  apply prEvent_bind_le_of_forall_le
  intro b
  apply prEvent_bind_le_of_forall_le_of_support
  intro a ha
  simp only [← map_eq_pure_bind,prEvent_map]
  apply fixed_tapes scheme.verify _ _ a q hk
  exact hq _ _ ha _

end Introspection.ClaimFour
