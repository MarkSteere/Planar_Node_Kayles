import Lax366914Proofs.HomeMatching

/-! The opposite-pair alternatives. The owner of the first action names the
first endpoint. The other endpoint then determines one of P2, P34 and P5. -/

namespace Lax366914Proofs.Homes

open Lax366914 Geography Construction
open scoped Classical

/-- The conflict side of an opposite pair. At u, the pair action α and
the third arc k form the conflict. The unique remaining arc is α.swap. -/
structure PairSide (G : Input) (u w : Fin G.n) (α k : Arc G) : Prop where
  conflict : Conflict G u
  pair : Paired G α
  single : ¬Paired G k
  choices_eq : choices G u = {α,k}
  dirs : (incoming G u = {α.swap} ∧ outgoing G u = {α,k} ∧ α.1 = u ∧ α.2 = w) ∨
    (incoming G u = {α,k} ∧ outgoing G u = {α.swap} ∧ α.1 = w ∧ α.2 = u)

variable {G : Input} {u w : Fin G.n} {α k : Arc G}

theorem PairSide.ends (d : PairSide G u w α k) : α = (u,w) ∨ α = (w,u) := by
  rcases d.dirs with h|h
  · exact .inl (Prod.ext h.2.2.1 h.2.2.2)
  · exact .inr (Prod.ext h.2.2.1 h.2.2.2)

theorem PairSide.distinct (d : PairSide G u w α k) : α ≠ k :=
  fun he => d.single (he ▸ d.pair)

theorem PairSide.third_incident (d : PairSide G u w α k) : k ∈ incident G u := by
  apply choices_subset
  rw [d.choices_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem PairSide.third_arc (d : PairSide G u w α k) : G.arc k.1 k.2 :=
  (mem_incident.mp d.third_incident).1

theorem PairSide.ne (d : PairSide G u w α k) (hG : Valid G) : u ≠ w := by
  have h := ends_ne hG d.pair.1
  rcases d.ends with rfl|rfl
  · exact h
  · exact h.symm

theorem PairSide.alpha_mem (d : PairSide G u w α k) : α ∈ choices G u := by
  rw [d.choices_eq]
  exact Finset.mem_insert_self _ _

theorem PairSide.home_cases (d : PairSide G u w α k) (h : Home G) :
    h.home u = α ∨ h.home u = k := by
  have hm := h.mem d.conflict
  rwa [d.choices_eq, Finset.mem_insert, Finset.mem_singleton] at hm

theorem two_of_mem {A : Type*} [DecidableEq A] {S : Finset A} {e : A}
    (h : S.card = 2) (he : e ∈ S) : ∃ f, e ≠ f ∧ S = {e,f} := by
  obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp h
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact ⟨_,hne,rfl⟩
  · exact ⟨_,hne.symm,Finset.pair_comm _ _⟩

theorem one_of_mem {A : Type*} [DecidableEq A] {S : Finset A} {e : A}
    (h : S.card ≤ 1) (he : e ∈ S) : S = {e} := by
  ext x
  rw [Finset.mem_singleton]
  exact ⟨fun hx => Finset.card_le_one_iff.mp h hx he, by rintro rfl; exact he⟩

theorem side_exists (hG : Valid G) (hu : Conflict G u) (h₁ : G.arc u w) (h₂ : G.arc w u) :
    ∃ α k, PairSide G u w α k := by
  have hdeg := hG.1.2.2 u
  have hi : (w,u) ∈ incoming G u := mem_incoming.mpr ⟨h₂,rfl⟩
  have ho : (u,w) ∈ outgoing G u := mem_outgoing.mpr ⟨h₁,rfl⟩
  by_cases h : outdegree G u = 2
  · have hc : choices G u = outgoing G u := if_pos h
    have hsmall : incoming G u = {(w,u)} :=
      one_of_mem (by rw [card_incoming]; omega) hi
    obtain ⟨k,hk,hpair⟩ := two_of_mem ((card_outgoing G u).trans h) ho
    refine ⟨(u,w),k,hu,⟨h₁,h₂⟩,?_,hc.trans hpair,.inl ⟨hsmall,hpair,rfl,rfl⟩⟩
    intro hp
    have hm : k ∈ choices G u := by rw [hc, hpair]; simp
    exact hk (unique_paired_choice hG hu (hc.symm ▸ ho) hm h₂ hp.2)
  · have hc : choices G u = incoming G u := if_neg h
    have h' : indegree G u = 2 := Or.resolve_right hu h
    have hsmall : outgoing G u = {(u,w)} :=
      one_of_mem (by rw [card_outgoing]; omega) ho
    obtain ⟨k,hk,hpair⟩ := two_of_mem ((card_incoming G u).trans h') hi
    refine ⟨(w,u),k,hu,⟨h₂,h₁⟩,?_,hc.trans hpair,.inr ⟨hpair,hsmall,rfl,rfl⟩⟩
    intro hp
    have hm : k ∈ choices G u := by rw [hc, hpair]; simp
    exact hk (unique_paired_choice hG hu (hc.symm ▸ hi) hm h₁ hp.2)

/-- At the second endpoint, the same eligible pair arc is already taken.
If its eligible arc is the other direction, property (H) forces it home there. -/
private theorem second_end (hG : Valid G) (h : Home G)
    (d : PairSide G u w α k) (ha : h.home u = α)
    (h₁ : G.arc u w) (h₂ : G.arc w u) :
    (¬Conflict G w ∧ incoming G w = {(u,w)} ∧ outgoing G w = {(w,u)}) ∨
      (∃ l, PairSide G w u α.swap l ∧ h.home w = α.swap) ∨
      (∃ l, PairSide G w u α l ∧ h.home w = l) := by
  by_cases hw : Conflict G w
  · obtain ⟨β,l,db⟩ := side_exists hG hw h₂ h₁
    by_cases hab : β = α
    · subst β
      have hn : h.home w ≠ α := fun he =>
        d.ne hG (h.inj d.conflict hw (ha.trans he.symm))
      exact .inr (.inr ⟨l,db,(db.home_cases h).resolve_left hn⟩)
    · have swap : β = α.swap := by
        rcases db.ends with h'|h' <;> rcases d.ends with h''|h'' <;>
          rw [h',h''] <;> first | rfl | exact (hab (h'.trans h''.symm)).elim
      have owner := h.paired hw db.alpha_mem db.pair.2
      have not_u : h.home u ≠ β := fun hh => hab (hh.symm.trans ha)
      obtain ⟨z,hz,hz'⟩ := owner
      have hend := h.endpoint hz
      rw [hz'] at hend
      have hz_w : z = w := by
        rcases db.ends with ee|ee <;> rw [ee] at hend <;> rcases hend with h₃|h₃
        · exact h₃.symm
        · exact (not_u ((congrArg h.home h₃).trans hz')).elim
        · exact (not_u ((congrArg h.home h₃).trans hz')).elim
        · exact h₃.symm
      subst z
      rw [swap] at db hz'
      exact .inr (.inl ⟨l,db,hz'⟩)
  · exact .inl ⟨hw,incoming_outgoing_singletons hG hw h₁ h₂⟩

private theorem first_end (hG : Valid G) (h : Home G)
    (hu : Conflict G u) (h₁ : G.arc u w) (h₂ : G.arc w u)
    (hmem : h.home u = (u,w) ∨ h.home u = (w,u)) :
    ∃ k, PairSide G u w (h.home u) k := by
  obtain ⟨α,k,d⟩ := side_exists hG hu h₁ h₂
  have hp : Paired G (h.home u) := by
    rcases hmem with ha|ha
    · rw [ha]; exact ⟨h₁,h₂⟩
    · rw [ha]; exact ⟨h₂,h₁⟩
  rcases d.home_cases h with ha|ha
  · rw [ha]; exact ⟨k,d⟩
  · exact (d.single (ha ▸ hp)).elim

theorem classify_pair (hG : Valid G) (h : Home G) {e : Arc G} (he : Paired G e) :
    ∃ u w α k, (e = (u,w) ∨ e = (w,u)) ∧ PairSide G u w α k ∧ h.home u = α ∧
      ((¬Conflict G w ∧ incoming G w = {(u,w)} ∧ outgoing G w = {(w,u)}) ∨
      (∃ l, PairSide G w u α.swap l ∧ h.home w = α.swap) ∨
      (∃ l, PairSide G w u α l ∧ h.home w = l)) := by
  have found : (Conflict G e.1 ∧ (h.home e.1 = e ∨ h.home e.1 = e.swap)) ∨
      (Conflict G e.2 ∧ (h.home e.2 = e ∨ h.home e.2 = e.swap)) := by
    rcases paired_some_home hG h he with ha|ha
    · rcases h.used_iff.mp ha with ⟨hu,h₁⟩|⟨hw,h₁⟩
      · exact .inl ⟨hu,.inl h₁⟩
      · exact .inr ⟨hw,.inl h₁⟩
    · rcases h.used_iff.mp ha with ⟨hw,h₁⟩|⟨hu,h₁⟩
      · exact .inr ⟨hw,.inr h₁⟩
      · exact .inl ⟨hu,.inr h₁⟩
  rcases found with ⟨hu,hh⟩|⟨hw,hh⟩
  · obtain ⟨k,d⟩ := first_end hG h hu he.1 he.2 hh
    exact ⟨e.1,e.2,h.home e.1,k,.inl rfl,d,rfl,second_end hG h d rfl he.1 he.2⟩
  · obtain ⟨k,d⟩ := first_end hG h hw he.2 he.1 hh.symm
    exact ⟨e.2,e.1,h.home e.2,k,.inr rfl,d,rfl,second_end hG h d rfl he.2 he.1⟩

end Lax366914Proofs.Homes
