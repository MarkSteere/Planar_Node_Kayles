import Lax366914.Structure

namespace Lax366914Proofs.Connected

open Lax366914 Lax366914.Geography Lax366914.Construction
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a e f : Arc G}

private def point (c : Fin G.n → Bool) (x : Vertex G) (hx : inUse G c x) :
    {z : Vertex G // z ∈ live G c} :=
  ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

private theorem linked {x y : Vertex G} (hx : inUse G c x) (hy : inUse G c y)
    (h : link G a x y) :
    (inducedNetwork G c a).Reachable (point c x hx) (point c y hy) := by
  by_cases hxy : x = y
  · subst y
    exact .refl _
  apply SimpleGraph.Adj.reachable
  exact ⟨hxy, .inl ⟨hx,hy,h⟩⟩

private def act (c : Fin G.n → Bool) (e : Arc G) (he : G.arc e.1 e.2) :=
  point c (.inl (some e)) he

private theorem transition (he : G.arc e.1 e.2) (hf : G.arc f.1 f.2) (h : e.2 = f.1) :
    (inducedNetwork G c a).Reachable (act c e he) (act c f hf) := by
  have hp : inUse G c (.inr (.inl (e,f),0)) := by
    refine ⟨⟨he,hf,h⟩,?_⟩
    unfold lengthOf
    split <;> decide
  have left : link G a (.inr (.inl (e,f),0)) (.inl (some e)) := Or.inl rfl
  have right : link G a (.inr (.inl (e,f),0)) (.inl (some f)) := Or.inr rfl
  exact (linked (y := .inl (some e)) hp he left).symm.trans (linked (y := .inl (some f)) hp hf right)

private def incident (v : Fin G.n) (e : Arc G) := e.1 = v ∨ e.2 = v

private theorem shared {v : Fin G.n} (he : G.arc e.1 e.2) (hf : G.arc f.1 f.2)
    (ie : incident v e) (jf : incident v f) :
    (inducedNetwork G c a).Reachable (act c e he) (act c f hf) := by
  rcases ie with ie | ie <;> rcases jf with jf | jf
  · exact linked (x := .inl (some e)) (y := .inl (some f)) he hf (.inl (ie.trans jf.symm))
  · exact (transition hf he (jf.trans ie.symm)).symm
  · exact transition he hf (ie.trans jf.symm)
  · exact linked (x := .inl (some e)) (y := .inl (some f)) he hf (.inr (ie.trans jf.symm))

private theorem follow {u v : Fin G.n} (p : (underlying G).Walk u v)
    (he : G.arc e.1 e.2) (hf : G.arc f.1 f.2)
    (ie : incident u e) (jf : incident v f) :
    (inducedNetwork G c a).Reachable (act c e he) (act c f hf) := by
  induction p generalizing e with
  | nil => exact shared he hf ie jf
  | @cons u w v h _ ih =>
    have step (g : Arc G) (hg : G.arc g.1 g.2) (iu : incident u g) (iw : incident w g) :
        (inducedNetwork G c a).Reachable (act c e he) (act c f hf) :=
      (shared he hg ie iu).trans (ih hg iw jf)
    rcases h.2 with huw | hwu
    · exact step (u,w) huw (.inl rfl) (.inr rfl)
    · exact step (w,u) hwu (.inr rfl) (.inl rfl)

private theorem anchor {i : Path G} (hi : present G c i) :
    ∃ t, inUse G c (.inl t) ∧ attached G i t := by
  rcases i with ⟨e,f⟩ | v | ⟨e,b⟩ | b
  · exact ⟨some e,hi.1,Or.inl rfl⟩
  · obtain ⟨w,hw⟩ := hi.2
    exact ⟨some (v,w),hw,rfl⟩
  · exact ⟨some e,hi.1,rfl⟩
  · refine ⟨none,?_,trivial⟩
    change imbalance G c ≠ 0
    change hasBit (imbalance G c) b at hi
    intro h
    simp [hasBit,h] at hi

private theorem hub (valid : Valid G) (ha : StartArc G a)
    (x : Vertex G) (hx : inUse G c x) :
    (inducedNetwork G c a).Reachable (point c x hx) (act c a ha.1) := by
  have left (t : Option (Arc G)) (ht : inUse G c (.inl t)) :
      (inducedNetwork G c a).Reachable (point c (.inl t) ht) (act c a ha.1) := by
    cases t with
    | none => exact linked (y := .inl (some a)) ht ha.1 rfl
    | some e =>
      obtain ⟨p⟩ := valid.2.1.preconnected e.1 a.1
      exact follow (e := e) (f := a) p ht ha.1 (.inl rfl) (.inl rfl)
  rcases x with t | ⟨i,k⟩
  · exact left t hx
  · obtain ⟨t,ht,hat⟩ := anchor (i := i) (G := G) (c := c) hx.1
    exact (linked hx ht hat).trans (left t ht)

/--
---
conclusion: Lax366914.Structure.connected
---
Two incident arcs meet by a conflict or through the first vertex of a transition
path. Walking in the underlying graph therefore connects every action to the
designated start action. Each path vertex has an attachment, and the optional
balancing vertex is adjacent to that same start action.
-/
theorem connected (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    Valid G → Bipartition G c → StartArc G a →
    (inducedNetwork G c a).Connected := by
  intro valid _ ha
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨act c a ha.1⟩⟩
  intro x y
  have hx : inUse G c x.val := (Finset.mem_filter.mp x.property).2
  have hy : inUse G c y.val := (Finset.mem_filter.mp y.property).2
  exact (hub valid ha _ hx).trans (hub valid ha _ hy).symm

end Lax366914Proofs.Connected
