import Lax366914Proofs.Fork
import Lax366914Proofs.SkeletonRays

/-! Edges already present at source vertices with neither an opposite
pair nor a three-way fork. Subdividing a temporary edge at a fork
cannot remove any required local edge. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes
open scoped Classical

variable {G : Input} {v : Fin G.n} {e f : Arc G}

private theorem action_safe (hp : ¬ PairEnd G v) (he : e ∈ incident G v) :
    ¬ PairTouch G (PairEnd G) (A (G := G) e) := by
  rintro (⟨i,hi,_,ha⟩ | ⟨i,o,_,ht⟩ | ⟨w,_,hr⟩)
  · have heq : e = i := by simpa [A] using ha
    subst i
    exact plain_iff.mp hp e he hi.2
  · cases ht
  · cases hr

private theorem transition_safe (hp : ¬ PairEnd G v) (hi : e ∈ incoming G v) :
    ¬ PairTouch G (PairEnd G) (T (G := G) e f) := by
  rintro (⟨i,_,_,ha⟩ | ⟨i,o,hi',ht⟩ | ⟨w,_,hr⟩)
  · cases ha
  · have heq : e = i := by
      simp only [T, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at ht
      exact ht.1.1
    subst i
    exact hp (by rw [← (mem_incoming.mp hi).2]; exact hi')
  · cases hr

private theorem conflict_at_home (h : Home G) (hc : Conflict G v)
    (he : e ∈ choices G v) (hf : f ∈ choices G v) (hef : e ≠ f) :
    h.home v = e ∨ h.home v = f := by
  have hs : ({e,f} : Finset (Arc G)) ⊆ choices G v := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h'
    · exact he
    · exact (Finset.mem_singleton.mp h').symm ▸ hf
  have heq := Finset.eq_of_subset_of_card_le hs (by rw [card_choices hc,Finset.card_pair hef])
  have hm := h.mem hc
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm

private theorem ordinary_action (hG : Valid G) (h : Home G)
    (hp : ¬ PairEnd G v) (he : e ∈ incident G v) (hxe : X h v ≠ A (G := G) e) :
    (skeleton h).Adj (X h v) (A (G := G) e) :=
  skeleton_ray hG h he (plain_iff.mp hp e he) hxe

/-- Two exits alone or two entrances alone leave their conflict edge.
One entrance and one exit leave their hub and its two attachments.
A local reply with two exits would require a fork. -/
theorem skeleton_local (hG : Valid G) (h : Home G) {v : Fin G.n}
    (hp : ¬ PairEnd G v) (hn : ¬ ∃ b : Fork h, b.v = v) {x y : Slot G}
    (hl : LocalAt G v x y) :
    (skeleton h).Adj x y ∧ ¬ PairTouch G (PairEnd G) x ∧ ¬ PairTouch G (PairEnd G) y := by
  rcases hl with ⟨e,he,f,hf,hc,hef,rfl,rfl⟩ | ⟨i,hi,o,ho,rfl,hact⟩ |
    ⟨o,ho,hd,hi,_,_⟩
  · have he' := choices_subset G v he
    have hf' := choices_subset G v hf
    refine ⟨?_,action_safe hp he',action_safe hp hf'⟩
    rcases conflict_at_home h hc he hf hef with hm|hm
    · have hxe := (X_action h).mpr ⟨hc,hm⟩
      rw [← hxe]
      exact ordinary_action hG h hp hf' (fun hx => hef (hm.symm.trans ((X_action h).mp hx).2))
    · have hxf := (X_action h).mpr ⟨hc,hm⟩
      rw [← hxf]
      exact (ordinary_action hG h hp he' (fun hx => hef (((X_action h).mp hx).2.symm.trans hm))).symm
  · have hnc : ¬ Conflict G v := fun hc => hn (exists_fork hG h hp hc ⟨i,hi⟩ ⟨o,ho⟩)
    have hi' : i ∈ incident G v := Finset.mem_union.mpr (.inl hi)
    have ho' : o ∈ incident G v := Finset.mem_union.mpr (.inr ho)
    have hno : i ≠ o.swap := by
      intro he
      apply plain_iff.mp hp i hi'
      rw [he]
      exact (mem_outgoing.mp ho).1
    have hxt := X_ordinary hG h hnc hi ho hno
    have hact' : ∀ e ∈ incident G v, (skeleton h).Adj (T (G := G) i o) (A (G := G) e) := by
      intro e he
      rw [← hxt]
      exact ordinary_action hG h hp he (fun hx => hnc ((X_action h).mp hx).1)
    rcases hact with rfl | rfl
    · exact ⟨hact' i hi',transition_safe hp hi,action_safe hp hi'⟩
    · exact ⟨hact' o ho',transition_safe hp hi,action_safe hp ho'⟩
  · exact (hn (exists_fork hG h hp (.inr hd) hi ⟨o,ho⟩)).elim

private theorem endpoints_differ (hG : Valid G) (hi : e ∈ incoming G v) (ho : f ∈ outgoing G v) :
    e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
  obtain ⟨ha,he⟩ := mem_incoming.mp hi
  obtain ⟨hb,hf⟩ := mem_outgoing.mp ho
  exact ⟨fun h => ends_ne hG ha (h.trans (hf.trans he.symm)),
    fun h => ends_ne hG hb (hf.trans (he.symm.trans h))⟩

private theorem fork_ends_differ (hG : Valid G) {h : Home G} (b : Fork h) :
    b.g.1 ≠ b.e.1 ∧ b.g.2 ≠ b.e.2 := by
  rcases b.shape with ⟨hi,ho⟩ | ⟨hi,ho⟩
  · have he : b.e ∈ incoming G b.v := by rw [hi]; simp
    have hg : b.g ∈ outgoing G b.v := by rw [ho]; exact Finset.mem_insert_self ..
    obtain ⟨h₁,h₂⟩ := endpoints_differ hG he hg
    exact ⟨h₁.symm,h₂.symm⟩
  · have hg : b.g ∈ incoming G b.v := by rw [hi]; exact Finset.mem_insert_self ..
    have he : b.e ∈ outgoing G b.v := by rw [ho]; simp
    exact endpoints_differ hG hg he

private theorem same_side (he : e ∈ choices G v) (hf : f ∈ choices G v) :
    e.1 = f.1 ∨ e.2 = f.2 := by
  unfold choices at he hf
  split at he
  next hd =>
    rw [if_pos hd] at hf
    exact .inl ((mem_outgoing.mp he).2.trans (mem_outgoing.mp hf).2.symm)
  next hd =>
    rw [if_neg hd] at hf
    exact .inr ((mem_incoming.mp he).2.trans (mem_incoming.mp hf).2.symm)

/-- Only conflicts can force a required edge between two actions.
A fork's home and third arc enter and leave its vertex in opposite
directions, so neither orientation is a required conflict edge. -/
theorem protect (hG : Valid G) (h : Home G) {v : Fin G.n} {x y : Slot G}
    (hl : LocalAt G v x y) (b : Fork h) :
    (x = A (G := G) b.g → y ≠ A (G := G) b.e) ∧
    (x = A (G := G) b.e → y ≠ A (G := G) b.g) := by
  obtain ⟨h₁,h₂⟩ := fork_ends_differ hG b
  rcases hl with ⟨e,he,f,hf,_,_,rfl,rfl⟩ | ⟨i,_,o,_,rfl,_⟩ | ⟨o,_,_,_,rfl,_⟩
  · have hh := same_side he hf
    constructor <;> intro ha hb <;> simp only [A, Sum.inl.injEq, Option.some.injEq] at ha hb <;>
      rw [ha,hb] at hh
    · exact hh.elim h₁ h₂
    · exact hh.elim h₁.symm h₂.symm
  · constructor <;> intro hx <;> cases hx
  · constructor <;> intro hx <;> cases hx


/-- Two forks cannot request subdivision of the same edge in opposite
orders. Distinct source vertices would need both directions between
them, excluded for a fork. -/
theorem fork_edges_distinct (hG : Valid G) {h : Home G} (b c : Fork h) :
    A (G := G) b.g = A (G := G) c.e → A (G := G) b.e = A (G := G) c.g → False := by
  intro hx hy
  simp only [A, Sum.inl.injEq, Option.some.injEq] at hx hy
  by_cases hbc : b = c
  · subst c
    exact b.ge hx
  have hne := (Fork.v_injective h).ne hbc
  have joins {a : Arc G} (h₁ : a ∈ incident G b.v) (h₂ : a ∈ incident G c.v) :
      a = (b.v,c.v) ∨ a = (c.v,b.v) := by
    rcases (mem_incident.mp h₁).2 with h₁|h₁ <;> rcases (mem_incident.mp h₂).2 with h₂|h₂
    · exact (hne (h₁.symm.trans h₂)).elim
    · exact .inl (Prod.ext h₁ h₂)
    · exact .inr (Prod.ext h₂ h₁)
    · exact (hne (h₁.symm.trans h₂)).elim
  have hg := joins b.g_mem (hx.symm ▸ c.e_mem)
  have he := joins b.e_mem (hy.symm ▸ c.g_mem)
  have hbe := (mem_incident.mp b.e_mem).1
  have hsingle := b.g_single
  have hdiff := fork_ends_differ hG b
  rcases hg with hg|hg <;> rcases he with he|he
  · exact hdiff.1 (congrArg Prod.fst (hg.trans he.symm))
  · rw [hg] at hsingle
    rw [he] at hbe
    exact hsingle hbe
  · rw [hg] at hsingle
    rw [he] at hbe
    exact hsingle hbe
  · exact hdiff.1 (congrArg Prod.fst (hg.trans he.symm))

end Lax366914Proofs.Build
