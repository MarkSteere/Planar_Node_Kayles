import Lax366914Proofs.PairBase
import Lax366914Proofs.HomeCases

/-! Stage 2 works at conflict vertices with three distinct underlying segments.
The home at v and the incoming and outgoing sets determine all the data. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes
open scoped Classical

variable {G : Input}

/-- The other conflict arc f and the opposite-direction arc e, together with
the endpoint w at the far end of the home segment. -/
structure Fork (h : Home G) where
  v : Fin G.n
  f : Arc G
  e : Arc G
  w : Fin G.n
  conf : Conflict G v
  plain : ¬ PairEnd G v
  home : h.home v = (v,w) ∨ h.home v = (w,v)
  shape : (incoming G v = {e} ∧ outgoing G v = {h.home v,f}) ∨
    (incoming G v = {h.home v,f} ∧ outgoing G v = {e})
  gf : h.home v ≠ f
  ge : h.home v ≠ e
  fe : f ≠ e

variable {h : Home G} {v : Fin G.n}

abbrev Fork.g (b : Fork h) := h.home b.v

theorem plain_iff : ¬ PairEnd G v ↔ ∀ e ∈ incident G v, ¬ G.arc e.2 e.1 := by
  constructor
  · intro hp a ha hr
    obtain ⟨he,hv⟩ := mem_incident.mp ha
    rcases hv with rfl | rfl
    · exact hp ⟨a.2,he,hr⟩
    · exact hp ⟨a.1,hr,he⟩
  · rintro hn ⟨w,hw⟩
    exact hn (v,w) (mem_incident.mpr ⟨hw.1,.inl rfl⟩) hw.2

theorem Fork.v_injective (h : Home G) : Function.Injective (Fork.v (h := h)) := by
  rintro ⟨v,f,e,w,_,_,ha,sa,gf,_,_⟩ ⟨v',f',e',w',_,_,hb,sb,gf',_,_⟩ hv
  change v = v' at hv
  subst v'
  have weq : w = w' := by
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      have he := ha.symm.trans hb <;> rw [Prod.mk.injEq] at he <;> grind
  have feq : f = f' ∧ e = e' := by
    rcases sa with ⟨hi,ho⟩|⟨hi,ho⟩ <;> rcases sb with ⟨hi',ho'⟩|⟨hi',ho'⟩ <;>
      have h₁ := hi.symm.trans hi' <;> have h₂ := ho.symm.trans ho' <;>
      simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ <;>
      have he₁ := h₁ e <;> have he₂ := h₂ e <;> have hf₁ := h₁ f <;> have hf₂ := h₂ f <;>
      have hg := h₁ (h.home v) <;> grind only
  obtain ⟨rfl,rfl⟩ := feq
  subst w'
  rfl

instance (h : Home G) : Finite (Fork h) :=
  Finite.of_injective _ (Fork.v_injective h)

theorem Fork.incident_eq (b : Fork h) : incident G b.v = {b.g,b.f,b.e} := by
  rcases b.shape with ⟨hi,ho⟩|⟨hi,ho⟩ <;> rw [incident, hi, ho] <;>
    ext z <;> simp only [Fork.g, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> grind

theorem Fork.g_mem (b : Fork h) : b.g ∈ incident G b.v := h.incident b.conf

theorem Fork.f_mem (b : Fork h) : b.f ∈ incident G b.v := by
  rw [b.incident_eq]
  simp

theorem Fork.e_mem (b : Fork h) : b.e ∈ incident G b.v := by
  rw [b.incident_eq]
  simp

theorem Fork.g_single (b : Fork h) : ¬ G.arc b.g.2 b.g.1 :=
  plain_iff.mp b.plain b.g b.g_mem

theorem Fork.f_single (b : Fork h) : ¬ G.arc b.f.2 b.f.1 :=
  plain_iff.mp b.plain b.f b.f_mem

theorem Fork.e_single (b : Fork h) : ¬ G.arc b.e.2 b.e.1 :=
  plain_iff.mp b.plain b.e b.e_mem

theorem Fork.choices_eq (b : Fork h) : choices G b.v = {b.g,b.f} := by
  rcases b.shape with ⟨_,ho⟩|⟨hi,ho⟩
  · have h₂ : outdegree G b.v = 2 := by
      rw [← card_outgoing, ho, Finset.card_pair b.gf]
    rw [choices, if_pos h₂]
    exact ho
  · have h₁ : outdegree G b.v = 1 := by
      rw [← card_outgoing, ho, Finset.card_singleton]
    rw [choices, if_neg (show outdegree G b.v ≠ 2 by omega)]
    exact hi

private theorem diff_direction (hG : Valid G) {i o : Arc G}
    (hi : i ∈ incoming G v) (ho : o ∈ outgoing G v) : i ≠ o := by
  intro hei
  subst o
  have hend := mem_incoming.mp hi
  exact ends_ne hG hend.1 ((mem_outgoing.mp ho).2.trans hend.2.symm)

theorem exists_fork (hG : Valid G) (h : Home G) {v : Fin G.n}
    (hp : ¬PairEnd G v) (hc : Conflict G v)
    (hi : ∃ i, i ∈ incoming G v) (ho : ∃ o, o ∈ outgoing G v) :
    ∃ b : Fork h, b.v = v := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨o,ho⟩ := ho
  have hd := hG.1.2.2 v
  have far : ∃ w, h.home v = (v,w) ∨ h.home v = (w,v) := by
    rcases h.endpoint hc with he|he
    · exact ⟨_,.inl (Prod.ext he rfl)⟩
    · exact ⟨_,.inr (Prod.ext rfl he)⟩
  obtain ⟨w,hw⟩ := far
  obtain ⟨f,gf,hpair⟩ := two_of_mem (card_choices hc) (h.mem hc)
  by_cases hout : outdegree G v = 2
  · rw [choices,if_pos hout] at hpair
    have hsmall : incoming G v = {i} := one_of_mem (by rw [card_incoming]; omega) hi
    have hg : h.home v ∈ outgoing G v := by rw [hpair]; simp
    have hf : f ∈ outgoing G v := by rw [hpair]; simp
    exact ⟨⟨v,f,i,w,hc,hp,hw,.inl ⟨hsmall,hpair⟩,gf,
      (diff_direction hG hi hg).symm,(diff_direction hG hi hf).symm⟩,rfl⟩
  · rw [choices,if_neg hout] at hpair
    have hin : indegree G v = 2 := Or.resolve_right hc hout
    have hsmall : outgoing G v = {o} := one_of_mem (by rw [card_outgoing]; omega) ho
    have hg : h.home v ∈ incoming G v := by rw [hpair]; simp
    have hf : f ∈ incoming G v := by rw [hpair]; simp
    exact ⟨⟨v,f,o,w,hc,hp,hw,.inr ⟨hpair,hsmall⟩,gf,
      diff_direction hG hg ho,diff_direction hG hf ho⟩,rfl⟩

end Lax366914Proofs.Build
