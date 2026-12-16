import Lax366914Proofs.PairRegion
import Lax366914Proofs.PairSides

/-! Stage 3. Expand an unprocessed opposite pair using its home pattern.
Delete the temporary edges with an endpoint in that pair, leaving exactly
the incidences of its two ends. The pairs may be expanded in any order. -/
namespace Lax366914Proofs.Build
open Lax366914 Geography Construction Homes Lax68.Planar
open scoped Classical

variable {G : Input} {u w : Fin G.n} {α k : Arc G}
  {F : SimpleGraph (Slot G)} {S : Set (Fin G.n)}

namespace Patches

private theorem wing_touch (d : PairSide G u w α k) (hu : u ∈ S) :
    PairTouch G S (wing G u α k) := by
  right
  left
  unfold wing
  split
  next he => exact ⟨α.swap,k,show α.1 ∈ S from he.symm ▸ hu,rfl⟩
  next he =>
    have hi : k ∈ incoming G u := by
      rcases d.dirs with h|h
      · exact (he h.2.2.1).elim
      · rw [h.1]; simp
    exact ⟨k,α.swap,(mem_incoming.mp hi).2.symm ▸ hu,rfl⟩

private theorem only_two {V : Type*} {F : SimpleGraph V} {x y z : V}
    (hx : ∀ a, F.Adj x a ↔ a = y ∨ a = z) : onlyThree F x y z z :=
  fun a ha => ((hx a).mp ha).imp id (fun e => .inl e)

theorem add_pair (hG : Valid G) (h : Home G)
    (hsk : skeleton h ≤ F)
    (hnew : ∀ (e : Arc G), Paired G e → ∀ y, F.Adj (A (G := G) e) y →
      (skeleton h).Adj (A (G := G) e) y)
    (hS : PairClosed G S) (hu : u ∉ S) (hw : w ∉ S)
    (d : PairSide G u w α k) (hm : h.home u = α)
    (other : (¬Conflict G w ∧ incoming G w = {(u,w)} ∧ outgoing G w = {(w,u)}) ∨
      (∃ l, PairSide G w u α.swap l ∧ h.home w = α.swap) ∨
      (∃ l, PairSide G w u α l ∧ h.home w = l))
    (hp : IsPlanar (pairPartial (G := G) F S)) :
    IsPlanar (pairPartial (G := G) F (S ∪ {u,w})) := by
  have hpair : Paired G (u,w) := by
    have hd := d.pair
    rcases d.ends with rfl|rfl
    · exact hd
    · exact ⟨hd.2,hd.1⟩
  have h₁ : u ∈ ({u,w} : Set _) := .inl rfl
  have h₂ : w ∈ ({u,w} : Set _) := .inr rfl
  have ha : α.1 ∈ ({u,w} : Set _) := by
    rcases d.ends with rfl|rfl
    · exact h₁
    · exact h₂
  have hb : α.2 ∈ ({u,w} : Set _) := closed_two hG hpair α d.pair ha
  have ta : PairTouch G {u,w} (A (G := G) α) := .inl ⟨_,d.pair,ha,rfl⟩
  have tb : PairTouch G {u,w} (A (G := G) α.swap) :=
    .inl ⟨α.swap,⟨d.pair.2,d.pair.1⟩,hb,rfl⟩
  have tp : PairTouch G {u,w} (T (G := G) α α.swap) := .inr (.inl ⟨α,α.swap,hb,rfl⟩)
  have tq : PairTouch G {u,w} (T (G := G) α.swap α) := .inr (.inl ⟨α.swap,α,ha,rfl⟩)
  have tr : PairTouch G {u,w} (R (G := G) u) := .inr (.inr ⟨u,h₁,rfl⟩)
  have ts : PairTouch G {u,w} (R (G := G) w) := .inr (.inr ⟨w,h₂,rfl⟩)
  rcases other with bare | ⟨l,d',hm'⟩ | ⟨l,d',hm'⟩
  · -- P2. Only one end carries a third arc.
    have nx := paired_adj hG h hsk hnew hS hu hw d hm (l := α.swap) (.inr ⟨bare.1,rfl⟩)
    obtain ⟨J,hJ,hkeep,ht,hs⟩ := p2 hp _ _ _ _ _ _ _ (outdegree G u = 2)
      (nodup_p2 hG d) ((nx _).mpr (.inl rfl)) ((nx _).mpr (.inr rfl)) (only_two nx)
    refine pair_join hG hpair hu hw hJ hkeep ?_
      (fun {_ _} => cover_side hG d ht hs) (fun {_ _} => cover_bare hG d bare ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ta
    · exact tb
    · exact tp
    · exact tq
    · exact wing_touch d h₁
    · exact tr
  · -- P34. Both actions are placed at the ends of the source segment.
    have nx := paired_adj hG h hsk hnew hS hu hw d hm (.inl ⟨d'.conflict,hm'⟩)
    have ny := paired_adj hG h hsk hnew hS hw hu d' hm' (.inl ⟨d.conflict,hm⟩)
    obtain ⟨J,hJ,hkeep,ht,hs,hs'⟩ :=
      p34 hp _ _ _ _ _ _ _ _ _ _ (outdegree G u = 2) (outdegree G w = 2)
        (nodup_p34 hG d d') ((nx _).mpr (.inl rfl)) ((nx _).mpr (.inr rfl))
        ((ny _).mpr (.inr rfl)) (only_two nx) (only_two ny)
    refine pair_join hG hpair hu hw hJ hkeep ?_
      (fun {_ _} => cover_side hG d ht hs)
      (fun {_ _} => cover_side hG d' ⟨⟨ht.2.2,ht.2.1⟩,⟨ht.1.2,ht.1.1⟩⟩ hs')
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ta
    · exact tb
    · exact tp
    · exact tq
    · exact wing_touch d h₁
    · exact tr
    · exact wing_touch d' h₂
    · exact ts
  · -- P5. Both conflicts involve the same member of the pair.
    have nx := paired_adj hG h hsk hnew hS hu hw d hm (.inl ⟨d'.conflict,hm'⟩)
    obtain ⟨J,hJ,hkeep,ht,hs,hs'⟩ :=
      p5 hp _ _ _ _ _ _ _ _ _ _ (outdegree G u = 2) (outdegree G w = 2)
        (nodup_p5 hG d d') ((nx _).mpr (.inl rfl)) ((nx _).mpr (.inr rfl)) (only_two nx)
    refine pair_join hG hpair hu hw hJ hkeep ?_
      (fun {_ _} => cover_side hG d ht hs) (fun {_ _} => cover_side hG d' ht hs')
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ta
    · exact tb
    · exact tp
    · exact tq
    · exact wing_touch d h₁
    · exact tr
    · exact wing_touch d' h₂
    · exact ts

end Patches

open Patches

private theorem pairPartial_planar (hG : Valid G) (h : Home G)
    (hp : IsPlanar F) (hsk : skeleton h ≤ F)
    (hnew : ∀ (e : Arc G), Paired G e → ∀ y, F.Adj (A (G := G) e) y →
      (skeleton h).Adj (A (G := G) e) y)
    (U : Finset (Fin G.n)) (he : ∀ v ∈ U, PairEnd G v)
    (hc : PairClosed G ↑U) : IsPlanar (pairPartial (G := G) F ↑U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hem | ⟨v,hv⟩
    · subst U
      apply Geo.mono hp
      intro a b hab
      rcases hab.2 with h | ⟨v,hv,_⟩
      · exact h.1
      · exact (Finset.notMem_empty v hv).elim
    obtain ⟨z,hvz⟩ := he v hv
    have hz : z ∈ U := hc (v,z) hvz hv
    obtain ⟨u,w,α,k,hd,d,hm,other⟩ := classify_pair hG h hvz
    have had : u ∈ U ∧ w ∈ U ∧ Paired G (u,w) := by
      rcases hd with hd | hd <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
      · exact ⟨hv,hz,hvz⟩
      · exact ⟨hz,hv,hvz.2,hvz.1⟩
    obtain ⟨hu,hw,huw⟩ := had
    let D := U \ {u,w}
    have hd : ∀ b, b ∈ D ↔ b ∈ U ∧ b ∉ ({u,w} : Set _) := by
      intro b
      simp only [D,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
        Set.mem_insert_iff,Set.mem_singleton_iff]
    have hdu : u ∉ D := fun hb => ((hd u).mp hb).2 (.inl rfl)
    have hdw : w ∉ D := fun hb => ((hd w).mp hb).2 (.inr rfl)
    have hdsub : D ⊆ U := fun _ hb => ((hd _).mp hb).1
    have hss : D ⊂ U := ⟨hdsub,fun hback => hdu (hback hu)⟩
    have hcD : PairClosed G ↑D := by
      intro e hpe hb
      obtain ⟨hb,hn⟩ := (hd _).mp hb
      exact (hd _).mpr ⟨hc e hpe hb, fun hce =>
        hn (closed_two hG huw e.swap ⟨hpe.2,hpe.1⟩ hce)⟩
    have hD := ih D hss (fun b hb => he b (hdsub hb)) hcD
    have heq : (↑U : Set (Fin G.n)) = ↑D ∪ {u,w} := by
      ext b
      change b ∈ U ↔ b ∈ D ∨ b ∈ ({u,w} : Set _)
      rw [hd]
      constructor
      · intro hb
        by_cases hmem : b ∈ ({u,w} : Set _)
        · exact .inr hmem
        · exact .inl ⟨hb,hmem⟩
      · rintro (⟨hb,_⟩ | hb)
        · exact hb
        · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
          rcases hb with rfl|rfl
          · exact hu
          · exact hw
    rw [heq]
    exact add_pair hG h hsk hnew hcD hdu hdw d hm other hD

theorem pairGraph_planar (hG : Valid G) (h : Home G) (F : SimpleGraph (Slot G))
    (hp : IsPlanar F) (hsk : skeleton h ≤ F)
    (hnew : ∀ (e : Arc G), Paired G e → ∀ y, F.Adj (A (G := G) e) y →
      (skeleton h).Adj (A (G := G) e) y) :
    IsPlanar (pairGraph (G := G) F) := by
  let U := Finset.univ.filter (PairEnd G)
  have hU : ∀ v, v ∈ U ↔ PairEnd G v := by simp [U]
  have hcl : PairClosed G ↑U := fun e he _ => (hU e.2).mpr ⟨e.1,he.2,he.1⟩
  have hset : (↑U : Set (Fin G.n)) = PairEnd G := Set.ext hU
  unfold pairGraph
  rw [← hset]
  exact pairPartial_planar hG h hp hsk hnew U (fun v => (hU v).mp) hcl

end Lax366914Proofs.Build
