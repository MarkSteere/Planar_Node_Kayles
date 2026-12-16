import Lax366914Proofs.Pairs
import Lax366914Proofs.StageTwo
import Lax366914Proofs.AfterFork
import Lax366914Proofs.FanHubs
import Lax366914Proofs.HomeMatching

/-! Joining the stages. An opposite-pair operation does not introduce any new
edge at a transition or reply hub belonging to a three-segment fork. In
particular the first hub still has exactly the three neighbors that are
needed for the later wedge insertion. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes Lax68.Planar
open scoped Classical

variable {G : Input} {h : Home G} {x y : Slot G} {v : Fin G.n}

private theorem local_ne (hl : LocalAt G v x y) : x ≠ y := by
  rcases hl with ⟨e,_,f,_,_,hef,rfl,rfl⟩ | ⟨i,_,o,_,rfl,rfl|rfl⟩ |
    ⟨e,_,_,_,rfl,rfl⟩
  · simpa [A] using hef
  all_goals intro he; cases he

private theorem pair_keep (F : SimpleGraph (Slot G)) (he : F.Adj x y)
    (hx : ¬ PairTouch G (PairEnd G) x) (hy : ¬ PairTouch G (PairEnd G) y) :
    (pairGraph (G := G) F).Adj x y := ⟨he.ne, .inl ⟨he,hx,hy⟩⟩

private theorem untouched (F : SimpleGraph (Slot G))
    (hx : ¬ PairTouch G (PairEnd G) x) (ha : ∀ e, x ≠ A (G := G) e)
    (he : (pairGraph (G := G) F).Adj x y) : F.Adj x y := by
  rcases he.2 with ⟨hold,_,_⟩|⟨v,hv,hl|hl⟩
  · exact hold
  · rcases hl with ⟨a,_,_,_,_,_,heq,_⟩|⟨i,hi,o,_,heq,_⟩|⟨e,_,_,_,heq,_⟩
    · exact (ha a heq).elim
    · have hv' : PairEnd G i.2 := (mem_incoming.mp hi).2.symm ▸ hv
      exact (hx (.inr (.inl ⟨i,o,hv',heq⟩))).elim
    · exact (hx (.inr (.inr ⟨v,hv,heq⟩))).elim
  · rcases hl with ⟨_,_,a,_,_,_,_,heq⟩|⟨i,_,o,_,_,heq|heq⟩|⟨e,_,_,_,_,heq⟩
    all_goals exact (ha _ heq).elim

private theorem Fork.safe (b : Fork h) {z} (hz : z ∈ incident G b.v) :
    ¬ PairTouch G (PairEnd G) (A (G := G) z) :=
  Patches.action_outside (S := PairEnd G) (fun e he _ => ⟨e.1,he.2,he.1⟩) b.plain hz

private theorem Fork.safe_mid (b : Fork h) {z} (hz : z = b.g ∨ z = b.f) :
    ¬ PairTouch G (PairEnd G) (b.mid z) := by
  obtain ⟨i,o,he,hv⟩ := b.mid_tag hz
  rw [he]
  rintro (⟨_,_,_,h₁⟩|⟨a,c,hp,h₂⟩|⟨_,_,h₃⟩)
  · cases h₁
  · simp only [T,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h₂
    have heq : a.2 = b.v := (congrArg Prod.snd h₂.1.1.symm).trans hv
    exact b.plain (heq ▸ hp)
  · cases h₃

private theorem Fork.safe_reply (b : Fork h) :
    ¬ PairTouch G (PairEnd G) (R (G := G) b.v) := by
  rintro (⟨_,_,_,h₁⟩|⟨_,_,_,h₂⟩|⟨u,hu,h₃⟩)
  · cases h₁
  · cases h₂
  · have he : b.v = u := by simpa [R] using h₃
    exact b.plain (he.symm ▸ hu)

private theorem Fork.third_hub (hG : Valid G) (b : Fork h) (z : Slot G) :
    (pairGraph (G := G) (second h)).Adj b.hub z ↔
      z = A (G := G) b.g ∨ z = A (G := G) b.f ∨ z = A (G := G) b.e := by
  refine ⟨fun he => (b.hub_adj_iff hG z).mp (untouched _ (b.safe_mid (.inr rfl))
    b.hub_ne_A he), ?_⟩
  intro hz
  refine pair_keep _ ((b.hub_adj_iff hG z).mpr hz) (b.safe_mid (.inr rfl)) ?_
  rcases hz with rfl|rfl|rfl
  · exact b.safe b.g_mem
  · exact b.safe b.f_mem
  · exact b.safe b.e_mem

private theorem old_local (hG : Valid G) (h : Home G)
    (hn : ¬ ∃ b : Fork h, b.v = v) (hl : LocalAt G v x y) :
    (pairGraph (G := G) (second h)).Adj x y := by
  by_cases hp : PairEnd G v
  · exact ⟨local_ne hl,.inr ⟨v,hp,.inl hl⟩⟩
  obtain ⟨he,hx,hy⟩ := skeleton_local hG h hp hn hl
  exact pair_keep _ (skeleton_le h he) hx hy

/-- Stages 1–4 supply the conflict edges and all attachments at two-action
hubs. The remaining hubs and the optional balancing vertex are pendants. -/
theorem hubs_drawn (hG : Valid G) (c : Fin G.n → Bool) (a : Arc G) (ha : StartArc G a) :
    IsPlanar (hubNetwork G c a) := by
  obtain ⟨h⟩ := exists_home hG
  have hp := pairGraph_planar hG h (second h) (second_planar hG h)
    (skeleton_le h) (second_old h)
  obtain ⟨F,hF,hcov⟩ := after_fork hG h _ hp
    (fun b => pair_keep _ (skeleton_le h (b.skeleton_gf hG)) (b.safe b.g_mem) (b.safe b.f_mem))
    (fun b => pair_keep _ (skeleton_le h (b.skeleton_ge hG)) (b.safe b.g_mem) (b.safe b.e_mem))
    (Fork.third_hub hG)
    (fun b z he => b.nextHub_isolated hG z
      (untouched _ (b.safe_mid (.inl rfl)) (b.mid_ne_A _) he))
    (fun b z he => b.reply_isolated hG z
      (untouched _ b.safe_reply (fun _ hf => by cases hf) he))
    (fun _ _ _ => old_local hG h)
  exact hubs_planar hG c a ha F hF hcov

end Lax366914Proofs.Build
