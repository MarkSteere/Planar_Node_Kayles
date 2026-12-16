import Lax366914Proofs.Slots

/-!
Stage 1. A single arc is split if it has no home. For an opposite pair,
only the P2 pattern needs a split, at the action of the unassigned arc.
The set in `partialSkeleton` records the subdivisions already performed.
-/

namespace Lax366914Proofs.Build

open Lax366914 Lax366914.Geography Lax366914.Construction Lax366914Proofs.Homes
open scoped Classical

variable {G : Input}

def Middle (h : Home G) (e : Arc G) : Prop :=
  G.arc e.1 e.2 ∧ ¬ h.Used e ∧ (¬ G.arc e.2 e.1 ∨ ¬ Conflict G e.1 ∨ ¬ Conflict G e.2)

def partialSkeleton (h : Home G) (s : Finset (Arc G)) : SimpleGraph (Slot G) where
  Adj x y := x ≠ y ∧
    ((∃ u v, (underlying G).Adj u v ∧ (u,v) ∉ s ∧ (v,u) ∉ s ∧ x = X h u ∧ y = X h v) ∨
      (∃ e ∈ s, x = A (G := G) e ∧ (y = X h e.1 ∨ y = X h e.2)) ∨
      (∃ e ∈ s, y = A (G := G) e ∧ (x = X h e.1 ∨ x = X h e.2)))
  symm := by
    constructor
    rintro x y ⟨hne,hedge⟩
    refine ⟨hne.symm, ?_⟩
    rcases hedge with ⟨u,v,hUV,h1,h2,hx,hy⟩ | hx | hy
    · exact .inl ⟨v,u,hUV.symm,h2,h1,hy,hx⟩
    · exact .inr (.inr hx)
    · exact .inr (.inl hy)
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def skeleton (h : Home G) : SimpleGraph (Slot G) :=
  partialSkeleton h (Finset.univ.filter (Middle h))

theorem skeleton_adj_iff (h : Home G) {x y : Slot G} :
    (skeleton h).Adj x y ↔ x ≠ y ∧
    ((∃ u v, (underlying G).Adj u v ∧ ¬ Middle h (u,v) ∧ ¬ Middle h (v,u) ∧
      x = X h u ∧ y = X h v) ∨
      (∃ e, Middle h e ∧ x = A (G := G) e ∧ (y = X h e.1 ∨ y = X h e.2)) ∨
      (∃ e, Middle h e ∧ y = A (G := G) e ∧ (x = X h e.1 ∨ x = X h e.2))) := by
  simp only [skeleton, partialSkeleton, Finset.mem_filter, Finset.mem_univ, true_and]

theorem skeleton_free (h : Home G) {x : Slot G} (hx : ∀ u, x ≠ X h u)
    (ha : ∀ e, x ≠ A (G := G) e) : ∀ y, ¬ (skeleton h).Adj x y := by
  intro y had
  rcases ((skeleton_adj_iff h).mp had).2 with ⟨u,_,_,_,_,hx',_⟩ | ⟨e,_,he,_⟩ |
      ⟨e,_,_,h1 | h2⟩
  · exact hx u hx'
  · exact ha e he
  · exact hx _ h1
  · exact hx _ h2

end Lax366914Proofs.Build

namespace Lax366914Proofs.Build

open Lax366914 Lax366914.Geography Lax366914.Construction Lax366914Proofs.Homes
open scoped Classical

variable {G : Input} {h : Home G} {e : Arc G}

theorem Middle.disjoint (hm : Middle h e) (v : Fin G.n) :
    X h v ≠ A (G := G) e := by
  intro eq
  obtain ⟨hv,he⟩ := (X_action h).mp eq
  exact hm.2.1 ⟨v,hv,he⟩

theorem Middle.no_swap (hG : Valid G) (hm : Middle h e) : ¬ Middle h e.swap := by
  intro hs
  exact (paired_some_home hG h (e := e) ⟨hm.1,hs.1⟩).elim hm.2.1 hs.2.1

theorem skeleton_middle (hm : Middle h e) {u} (hu : e.1 = u ∨ e.2 = u) :
    (skeleton h).Adj (X h u) (A (G := G) e) := by
  refine (skeleton_adj_iff h).mpr ⟨hm.disjoint u, .inr (.inr ⟨e,hm,rfl,?_⟩)⟩
  exact hu.imp (fun he => congrArg (X h) he.symm) (fun he => congrArg (X h) he.symm)

theorem skeleton_direct (hG : Valid G) (h : Home G) {u w}
    (hw : (underlying G).Adj u w) (hn : ¬ Middle h (u,w)) (hn' : ¬ Middle h (w,u)) :
    (skeleton h).Adj (X h u) (X h w) :=
  (skeleton_adj_iff h).mpr ⟨(X_injective hG h).ne hw.ne, .inl ⟨u,w,hw,hn,hn',rfl,rfl⟩⟩

end Lax366914Proofs.Build
