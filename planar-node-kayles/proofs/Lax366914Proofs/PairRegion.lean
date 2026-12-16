import Lax366914Proofs.PairNeighbors
import Lax366914Proofs.PairTemplates

/-! Bookkeeping for processing an opposite pair. A set of processed
vertices contains either both ends or neither end of each pair. -/
namespace Lax366914Proofs.Build.Patches

open Lax366914 Geography Construction Homes Lax68.Planar
open scoped Classical

variable {G : Input} {v u w : Fin G.n} {S U : Set (Fin G.n)} {e : Arc G}
  {x y : Slot G} {F H : SimpleGraph (Slot G)}

theorem touch_mono (h : S ⊆ U) (hx : PairTouch G S x) : PairTouch G U x := by
  rcases hx with ⟨a,hp,hv,rfl⟩|⟨a,b,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact .inl ⟨a,hp,h hv,rfl⟩
  · exact .inr (.inl ⟨a,b,h hv,rfl⟩)
  · exact .inr (.inr ⟨v,h hv,rfl⟩)

theorem no_local_touch
    (hS : PairClosed G S)
    (hv : v ∉ S) (h : LocalAt G v x y) :
    ¬ PairTouch G S x ∧ ¬ PairTouch G S y := by
  rcases h with ⟨e,he,f,hf,_,_,rfl,rfl⟩ | ⟨i,hi,o,ho,rfl,hy⟩ | ⟨e,he,_,_,rfl,rfl⟩
  · exact ⟨action_outside hS hv (choices_subset G v he),
      action_outside hS hv (choices_subset G v hf)⟩
  · constructor
    · rintro (⟨_,_,_,heq⟩ | ⟨a,b,hv',heq⟩ | ⟨_,_,heq⟩)
      · cases heq
      · have hh : i = a := (Prod.mk.inj (Sum.inl.inj
          ((Prod.mk.inj (Sum.inr.inj (Sum.inl.inj heq))).1))).1
        subst a
        exact hv ((mem_incoming.mp hi).2 ▸ hv')
      · cases heq
    · rcases hy with rfl|rfl
      · exact action_outside hS hv (Finset.mem_union.mpr (.inl hi))
      · exact action_outside hS hv (Finset.mem_union.mpr (.inr ho))
  · refine ⟨?_,action_outside hS hv (Finset.mem_union.mpr (.inr he))⟩
    rintro (⟨_,_,_,heq⟩ | ⟨_,_,_,heq⟩ | ⟨a,hv',heq⟩)
    · cases heq
    · cases heq
    · have hh : v = a := Sum.inl.inj (Sum.inr.inj
        ((Prod.mk.inj (Sum.inr.inj (Sum.inl.inj heq))).1))
      exact hv (hh.symm ▸ hv')

theorem pair_unique (hG : Valid G) (h₁ : Paired G (v,u)) (h₂ : Paired G (v,w)) :
    u = w := by
  by_contra hne
  have hi : 2 ≤ indegree G v := by
    rw [← card_incoming]
    have h : {(u,v),(w,v)} ⊆ incoming G v := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact mem_incoming.mpr ⟨h₁.2,rfl⟩
      · exact mem_incoming.mpr ⟨h₂.2,rfl⟩
    simpa [hne] using Finset.card_le_card h
  have ho : 2 ≤ outdegree G v := by
    rw [← card_outgoing]
    have h : {(v,u),(v,w)} ⊆ outgoing G v := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact mem_outgoing.mpr ⟨h₁.1,rfl⟩
      · exact mem_outgoing.mpr ⟨h₂.1,rfl⟩
    simpa [hne] using Finset.card_le_card h
  have ht := hG.1.2.2 v
  omega

theorem closed_two (hG : Valid G) (hp : Paired G (u,w)) :
    ∀ e : Arc G, Paired G e → e.1 ∈ ({u,w} : Set _) → e.2 ∈ ({u,w} : Set _) := by
  rintro ⟨v,b⟩ h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (rfl|rfl)
  · exact .inr (pair_unique hG h hp)
  · exact .inl (pair_unique hG h ⟨hp.2,hp.1⟩)

theorem pair_join {vs : List (Slot G)} (hG : Valid G)
    (hp : Paired G (u,w)) (hu : u ∉ S) (hw : w ∉ S)
    (ph : IsPlanar H)
    (hkeep : preserves (pairPartial (G := G) F S) H vs)
    (ht : ∀ x ∈ vs, PairTouch G {u,w} x)
    (hu' : ∀ ⦃a b⦄, LocalAt G u a b → H.Adj a b)
    (hw' : ∀ ⦃a b⦄, LocalAt G w a b → H.Adj a b) :
    IsPlanar (pairPartial (G := G) F (S ∪ {u,w})) := by
  have hb : ∀ ⦃a b⦄, (pairPartial (G := G) F S).Adj a b →
      ¬PairTouch G {u,w} a → ¬PairTouch G {u,w} b → H.Adj a b := by
    intro a b hab ha hb
    exact hkeep hab (fun hx => ha (ht _ hx)) (fun hx => hb (ht _ hx))
  apply Geo.mono ph
  intro a b hab
  rcases hab.2 with ⟨h,ha,hb'⟩ | ⟨v,hv,h⟩
  · exact hb ⟨hab.ne,.inl ⟨h,fun hx => ha (touch_mono Set.subset_union_left hx),
      fun hx => hb' (touch_mono Set.subset_union_left hx)⟩⟩
      (fun hx => ha (touch_mono Set.subset_union_right hx))
      (fun hx => hb' (touch_mono Set.subset_union_right hx))
  · rcases hv with hv|hv
    · have hn : v ∉ ({u,w} : Set _) := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl|rfl)
        · exact hu hv
        · exact hw hv
      apply hb ⟨hab.ne,.inr ⟨v,hv,h⟩⟩
      · rcases h with h|h
        · exact (no_local_touch (closed_two hG hp) hn h).1
        · exact (no_local_touch (closed_two hG hp) hn h).2
      · rcases h with h|h
        · exact (no_local_touch (closed_two hG hp) hn h).2
        · exact (no_local_touch (closed_two hG hp) hn h).1
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl
      · exact h.elim (fun h' => hu' h') (fun h' => (hu' h').symm)
      · exact h.elim (fun h' => hw' h') (fun h' => (hw' h').symm)

end Lax366914Proofs.Build.Patches
