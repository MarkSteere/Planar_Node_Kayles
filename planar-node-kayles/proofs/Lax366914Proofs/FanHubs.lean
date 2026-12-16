import Lax366914Proofs.FanBase
import Lax366914Proofs.PairBase
import Lax366914Proofs.Insert

/-!
Stage 5. Once every conflict and every two-attachment hub is available,
keep only these edges. First add the optional balancing vertex at the
designated start action. Every remaining hub has a single attachment.
-/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Lax68.Planar Homes
open scoped Classical

namespace Hubs

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G}

private def primary (G : Input) : Vertex G → Prop
  | .inl (some _) => True
  | .inr (.inl _, _) => True
  | .inr (.inr (.inl v), _) => outdegree G v = 2
  | _ => False

private noncomputable def stage (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (S : Finset (Vertex G)) : SimpleGraph (Vertex G) where
  Adj x y := (hubNetwork G c a).Adj x y ∧ (primary G x ∨ x ∈ S) ∧ (primary G y ∨ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem conflict (hG : Valid G) {e f : Arc G}
    (he : G.arc e.1 e.2) (hf : G.arc f.1 f.2) (hne : e ≠ f)
    (h : e.1 = f.1 ∨ e.2 = f.2) :
    ∃ v, LocalAt G v (A (G := G) e) (A (G := G) f) := by
  rcases h with h | h
  · have h₁ : e ∈ outgoing G e.1 := mem_outgoing.mpr ⟨he,rfl⟩
    have h₂ : f ∈ outgoing G e.1 := mem_outgoing.mpr ⟨hf,h.symm⟩
    have hd : outdegree G e.1 = 2 := by
      have hle := (hG.2.2.1 e.1).2
      by_contra hn
      have hcard : (outgoing G e.1).card ≤ 1 := by rw [card_outgoing]; omega
      exact hne (Finset.card_le_one_iff.mp hcard h₁ h₂)
    have hc : choices G e.1 = outgoing G e.1 := if_pos hd
    exact ⟨e.1,.inl ⟨e,hc.symm ▸ h₁,f,hc.symm ▸ h₂,.inr hd,hne,rfl,rfl⟩⟩
  · have h₁ : e ∈ incoming G e.2 := mem_incoming.mpr ⟨he,rfl⟩
    have h₂ : f ∈ incoming G e.2 := mem_incoming.mpr ⟨hf,h.symm⟩
    have hd : indegree G e.2 = 2 := by
      have hle := (hG.2.2.1 e.2).1
      by_contra hn
      have hcard : (incoming G e.2).card ≤ 1 := by rw [card_incoming]; omega
      exact hne (Finset.card_le_one_iff.mp hcard h₁ h₂)
    have ho : outdegree G e.2 ≠ 2 := by have := hG.1.2.2 e.2; omega
    have hc : choices G e.2 = incoming G e.2 := if_neg ho
    exact ⟨e.2,.inl ⟨e,hc.symm ▸ h₁,f,hc.symm ▸ h₂,.inl hd,hne,rfl,rfl⟩⟩

private theorem zero {i : Construction.Path G} {k : Fin 68}
    (h : isHub G (.inr (i,k))) : k = 0 := by
  change k.val ≤ 0 at h
  omega

private theorem local_link (hG : Valid G) {x y : Vertex G}
    (hx : primary G x) (hy : primary G y) (h₀ : isHub G x) (h₁ : isHub G y)
    (hxy : x ≠ y) (hu : inUse G c x) (hv : inUse G c y) (h : link G a x y) :
    ∃ v, LocalAt G v (.inl x) (.inl y) := by
  rcases x with (_ | e) | ⟨i,k⟩
  · contradiction
  · rcases y with (_ | f) | q
    · contradiction
    · exact conflict hG hu hv (fun he => hxy (by rw [he])) h
    · contradiction
  · obtain rfl := zero h₀
    rcases y with (_ | f) | ⟨j,l⟩
    · contradiction
    · rcases i with ⟨u,v⟩ | w | p | b
      · change present G c (.inl (u,v)) ∧ _ at hu
        have hi : u ∈ incoming G u.2 := mem_incoming.mpr ⟨hu.1.1,rfl⟩
        have ho : v ∈ outgoing G u.2 := mem_outgoing.mpr ⟨hu.1.2.1,hu.1.2.2.symm⟩
        refine ⟨u.2,.inr (.inl ⟨u,hi,v,ho,rfl,?_⟩)⟩
        rcases h with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · have hi : ∃ u, G.arc u w := hu.1.1
        obtain ⟨u,huw⟩ := hi
        have ho : f ∈ outgoing G w := mem_outgoing.mpr ⟨hv,h⟩
        exact ⟨w,.inr (.inr ⟨f,ho,hx,⟨(u,w),mem_incoming.mpr ⟨huw,rfl⟩⟩,rfl,rfl⟩)⟩
      · contradiction
      · contradiction
    · obtain rfl := zero h₁
      exact False.elim ((show (0:ℕ) + 1 ≠ 0 by decide) h.2)

/-- The initial reduction to primary vertices only needs coverage of
the local edges. All auxiliary edges can be deleted. -/
private theorem initial (hG : Valid G)
    (F : SimpleGraph (Slot G)) (hf : IsPlanar F)
    (hcov : ∀ v x y, LocalAt G v x y → F.Adj x y) :
    IsPlanar (stage G c a ∅) := by
  refine Geo.pull hf Sum.inl Sum.inl_injective ?_
  intro x y h
  have hx := h.2.1.resolve_right (Finset.notMem_empty _)
  have hy := h.2.2.resolve_right (Finset.notMem_empty _)
  obtain ⟨hadj,hx₀,hy₀⟩ := (hubNetwork_adj G).mp h.1
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨hne, hu | hu⟩
  · obtain ⟨v,hv⟩ := local_link hG hx hy hx₀ hy₀ hne hu.1 hu.2.1 hu.2.2
    exact hcov v _ _ hv
  · obtain ⟨v,hv⟩ := local_link hG hy hx hy₀ hx₀ hne.symm hu.1 hu.2.1 hu.2.2
    exact (hcov v _ _ hv).symm

private theorem old {S : Finset (Vertex G)} {u v y : Vertex G}
    (h : (stage G c a (insert y S)).Adj u v) (hu : u ≠ y) (hv : v ≠ y) :
    (stage G c a S).Adj u v := by
  exact ⟨h.1, h.2.1.imp_right (fun h' => (Finset.mem_insert.mp h').resolve_left hu),
    h.2.2.imp_right (fun h' => (Finset.mem_insert.mp h').resolve_left hv)⟩

private theorem add_extra (hp : IsPlanar (stage G c a ∅)) :
    IsPlanar (stage G c a (insert (.inl none) ∅)) := by
  refine Geo.pendant (x := .inl (some a)) (y := .inl none) hp (by simp) old ?_
  intro z hz
  have hz' : primary G z := by
    apply hz.2.2.resolve_right
    simpa using hz.ne.symm
  obtain ⟨hadj,_,_⟩ := (hubNetwork_adj G).mp hz.1
  obtain ⟨_,hl⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
  rcases z with (_ | e) | ⟨i,k⟩
  · contradiction
  · rcases hl with h | h
    · exact congrArg (fun f : Arc G => (Sum.inl (some f) : Vertex G)) h.2.2
    · cases h.2.2
  · rcases hl with h | h
    · cases h.2.2
    · have ha : attached G i none := h.2.2
      rcases i with t | v | q | b <;> contradiction

private theorem unique_anchor (hG : Valid G) {i : Construction.Path G} {k : Fin 68}
    (hi : ¬ primary G (.inr (i,k)))
    {t u : Option (Arc G)} (ht : inUse G c (.inl t)) (hu : inUse G c (.inl u))
    (hat : attached G i t) (hau : attached G i u) : t = u := by
  rcases i with q | v | ⟨e,b⟩ | b
  · exact (hi trivial).elim
  · have hdeg : (outgoing G v).card ≤ 1 := by
      change outdegree G v ≠ 2 at hi
      have := (hG.2.2.1 v).2
      rw [card_outgoing]
      omega
    rcases t with _ | f <;> rcases u with _ | g <;> try contradiction
    exact congrArg some (Finset.card_le_one_iff.mp hdeg
      (mem_outgoing.mpr ⟨ht,hat⟩) (mem_outgoing.mpr ⟨hu,hau⟩))
  · rcases t with _ | f <;> rcases u with _ | g <;> try contradiction
    exact congrArg some ((show f = e from hat).trans (show g = e from hau).symm)
  · rcases t with _ | f <;> rcases u with _ | g <;> first | contradiction | rfl

private theorem hub_neighbor {i : Construction.Path G} {k : Fin 68} {z : Vertex G}
    (h : (hubNetwork G c a).Adj (.inr (i,k)) z) :
    ∃ t, z = .inl t ∧ inUse G c (.inl t) ∧ attached G i t := by
  obtain ⟨hadj,hx,hy⟩ := (hubNetwork_adj G).mp h
  obtain rfl := zero hx
  rcases z with t | ⟨j,l⟩
  · refine ⟨t,rfl,?_⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨_,h'|h'⟩
    · exact ⟨h'.2.1,h'.2.2⟩
    · rcases t with _ | e <;> cases h'.2.2
  · obtain rfl := zero hy
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨_,h'|h'⟩ <;>
      exact False.elim ((show (0:ℕ) + 1 ≠ 0 by decide) h'.2.2.2)

/-- Insert all remaining one-attachment hubs, in arbitrary order. -/
private theorem complete (hG : Valid G) (S : Finset (Vertex G))
    (hp : IsPlanar (stage G c a (insert (.inl none) ∅))) :
    IsPlanar (stage G c a (insert (.inl none) S)) := by
  induction S using Finset.induction_on with
  | empty => exact hp
  | @insert y S _ ih =>
    rw [Finset.insert_comm]
    by_cases h : primary G y ∨ y = .inl none
    · have hv (z : Vertex G) (hz : primary G z ∨ z ∈ insert y (insert (.inl none) S)) :
          primary G z ∨ z ∈ insert (.inl none) S := by
        rcases hz with hz | hz
        · exact .inl hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact h.imp_right fun he => Finset.mem_insert.mpr (.inl he)
        · exact .inr hz
      exact Geo.mono ih fun _ _ he => ⟨he.1,hv _ he.2.1,hv _ he.2.2⟩
    by_cases he : ∃ z, (hubNetwork G c a).Adj y z
    · obtain ⟨x,hx⟩ := he
      refine Geo.pendant ih hx.ne.symm old ?_
      intro z hz
      rcases y with (_|e) | ⟨i,k⟩
      · exact (h (.inr rfl)).elim
      · exact (h (.inl trivial)).elim
      obtain ⟨t,rfl,ht,hat⟩ := hub_neighbor hz.1
      obtain ⟨u,rfl,hu,hau⟩ := hub_neighbor hx
      exact congrArg Sum.inl (unique_anchor hG (fun hp => h (.inl hp)) ht hu hat hau)
    · refine Geo.mono ih ?_
      intro u v huv
      exact old huv (fun h => he ⟨v, h ▸ huv.1⟩) (fun h => he ⟨u,h ▸ huv.1.symm⟩)

end Hubs

/-- Finish Stage 5 from the local edges constructed at the earlier stages. -/
theorem hubs_planar {G : Input} (hG : Valid G) (c : Fin G.n → Bool) (a : Arc G)
    (_ha : StartArc G a) (F : SimpleGraph (Slot G)) (hf : IsPlanar F)
    (hcov : ∀ v x y, LocalAt G v x y → F.Adj x y) :
    IsPlanar (hubNetwork G c a) := by
  have h := Hubs.complete (c := c) (a := a) hG Finset.univ
    (Hubs.add_extra (Hubs.initial hG F hf hcov))
  exact Geo.mono h fun _ _ he => ⟨he, .inr (by simp), .inr (by simp)⟩

end Lax366914Proofs.Build
