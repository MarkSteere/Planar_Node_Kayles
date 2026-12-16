import Lax366914Proofs.SkeletonBase

/-! Identify the available rays, in particular the initial neighbors at
a base of a wedge in either stage 2 or stage 3. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes
open scoped Classical

variable {G : Input} {h : Home G} {v u w : Fin G.n} {e k : Arc G} {y : Slot G}

/-- An ordinary edge joins its action to either end that does not host the
action itself. This includes the case where the other end hosts the action. -/
theorem skeleton_ray (hG : Valid G) (h : Home G)
    (he : e ∈ incident G v) (hn : ¬ G.arc e.2 e.1) (hne : X h v ≠ A (G := G) e) :
    (skeleton h).Adj (X h v) (A (G := G) e) := by
  obtain ⟨ha,hv⟩ := mem_incident.mp he
  by_cases hu : h.Used e
  · have direct : (skeleton h).Adj (X h e.1) (X h e.2) :=
      skeleton_direct hG h ⟨ends_ne hG ha,.inl ha⟩ (fun m => m.2.1 hu) (fun m => hn m.1)
    rcases (h.used_iff.mp hu).imp (X_action h).mpr (X_action h).mpr with hx|hx
    · rcases hv with rfl | rfl
      · exact (hne hx).elim
      · exact hx ▸ direct.symm
    · rcases hv with rfl | rfl
      · exact hx ▸ direct
      · exact (hne hx).elim
  · exact skeleton_middle (h := h) ⟨ha,hu,.inl hn⟩ hv

theorem skeleton_home (hG : Valid G) (h : Home G)
    (hu : Conflict G u) (hm : h.home u = (u,w) ∨ h.home u = (w,u))
    (hn : ¬ G.arc (h.home u).2 (h.home u).1) :
    (skeleton h).Adj (X h u) (X h w) := by
  have ha := h.arc hu
  have hb : ¬ Middle h (h.home u) := fun hh => hh.2.1 ⟨u,hu,rfl⟩
  rcases hm with hm|hm <;> rw [hm] at ha hb hn
  · exact skeleton_direct hG h ⟨ends_ne hG ha, .inl ha⟩ hb (fun m => hn m.1)
  · exact (skeleton_direct hG h ⟨ends_ne hG ha, .inl ha⟩ hb (fun m => hn m.1)).symm

/-- Any ray at an old vertex is either the first half of a split edge
or an edge still connecting two old vertices. -/
theorem skeleton_cases (hG : Valid G) (h : Home G)
    (hy : (skeleton h).Adj (X h v) y) :
    (∃ e ∈ incident G v, Middle h e ∧ y = A (G := G) e) ∨
    ∃ w, (underlying G).Adj v w ∧ ¬ Middle h (v,w) ∧ ¬ Middle h (w,v) ∧ y = X h w := by
  have hin := X_injective hG h
  rcases ((skeleton_adj_iff h).mp hy).2 with ⟨u,w,ha,h1,h2,hx,hw⟩ |
      ⟨f,hf,hx,_⟩ | ⟨f,hf,hy',hx⟩
  · have hvu := hin hx
    subst u
    exact .inr ⟨w,ha,h1,h2,hw⟩
  · exact (hf.disjoint _ hx).elim
  · refine .inl ⟨f,mem_incident.mpr ⟨hf.1,?_⟩,hf,hy'⟩
    exact hx.imp (fun he => (hin he).symm) (fun he => (hin he).symm)

private theorem action_at_end (h : Home G) (huw : (underlying G).Adj u w)
    (h1 : ¬ Middle h (u,w)) (h2 : ¬ Middle h (w,u)) (hn : ¬ Paired G (u,w)) :
    ∃ e ∈ incident G u, (e = (u,w) ∨ e = (w,u)) ∧
    (X h u = A (G := G) e ∨ X h w = A (G := G) e) := by
  rcases huw.2 with ha|ha
  · have hused : h.Used (u,w) := Classical.byContradiction
      (fun hx => h1 ⟨ha,hx,.inl (fun hb => hn ⟨ha,hb⟩)⟩)
    exact ⟨(u,w),mem_incident.mpr ⟨ha,.inl rfl⟩,.inl rfl,
      (h.used_iff.mp hused).imp (X_action h).mpr (X_action h).mpr⟩
  · have hused : h.Used (w,u) := Classical.byContradiction
      (fun hx => h2 ⟨ha,hx,.inl (fun hb => hn ⟨hb,ha⟩)⟩)
    exact ⟨(w,u),mem_incident.mpr ⟨ha,.inr rfl⟩,.inr rfl,
      (h.used_iff.mp hused).symm.imp (X_action h).mpr (X_action h).mpr⟩

theorem skeleton_bound (hG : Valid G) (h : Home G)
    (hn : ∀ e ∈ incident G v, ¬ G.arc e.2 e.1) (hy : (skeleton h).Adj (X h v) y) :
    ∃ e ∈ incident G v,
      (X h v = A (G := G) e ∧ ∃ w, (e = (v,w) ∨ e = (w,v)) ∧ y = X h w) ∨
      (X h v ≠ A (G := G) e ∧ y = A (G := G) e) := by
  rcases skeleton_cases hG h hy with ⟨f,hf,hm,he⟩ | ⟨w,hw,h1,h2,hwy⟩
  · exact ⟨f,hf,.inr ⟨hm.disjoint v,he⟩⟩
  · have hp : ¬ Paired G (v,w) :=
      fun p => hn (v,w) (mem_incident.mpr ⟨p.1,.inl rfl⟩) p.2
    obtain ⟨e,he,hend,hx|hx⟩ := action_at_end h hw h1 h2 hp
    · exact ⟨e,he,.inl ⟨hx,w,hend,hwy⟩⟩
    · exact ⟨e,he,.inr ⟨fun eq => hy.ne (eq.trans (hwy.trans hx).symm),hwy.trans hx⟩⟩

private theorem both_not_middle (hp : Paired G (u,w)) (hu : Conflict G u)
    (hw : Conflict G w) : ¬ Middle h (u,w) := by
  rintro ⟨_,_,hn|hn|hn⟩
  · exact hn hp.2
  · exact hn hu
  · exact hn hw

theorem skeleton_adj_pair (hG : Valid G) (h : Home G)
    (hp : Paired G (u,w)) (hu : Conflict G u) (hw : Conflict G w) :
    (skeleton h).Adj (X h u) (X h w) :=
  skeleton_direct hG h ⟨ends_ne hG hp.1,.inl hp.1⟩ (both_not_middle hp hu hw)
    (both_not_middle ⟨hp.2,hp.1⟩ hw hu)

theorem skeleton_p2_mid (hG : Valid G) (h : Home G)
    (_hu : Conflict G u) (hp : Paired G (u,w)) (hw : ¬ Conflict G w)
    (hm : h.home u = (u,w) ∨ h.home u = (w,u)) :
    Middle h (h.home u).swap := by
  have hn : u ≠ w := ends_ne hG hp.1
  have hnot : ¬ h.Used (h.home u).swap := by
    rintro ⟨v,hv,he⟩
    have hvw := h.endpoint hv
    rw [he] at hvw
    have hne : v ≠ w := fun eq => hw (eq ▸ hv)
    rcases hm with hm|hm <;> rw [hm] at hvw he
    · have hvu : u = v := hvw.resolve_left (Ne.symm hne)
      subst v
      exact hn (congrArg Prod.fst (hm.symm.trans he))
    · have hvu : u = v := hvw.resolve_right (Ne.symm hne)
      subst v
      exact hn (congrArg Prod.snd (hm.symm.trans he))
  refine ⟨?_,hnot,?_⟩
  · rcases hm with hm|hm <;> rw [hm]
    · exact hp.2
    · exact hp.1
  · rcases hm with hm|hm <;> rw [hm]
    · exact .inr (.inl hw)
    · exact .inr (.inr hw)

private theorem only_three (hG : Valid G) (hp : Paired G (u,w))
    (hk : k ∈ incident G u) (hkn : ¬ G.arc k.2 k.1) (he : e ∈ incident G u) :
    e = (u,w) ∨ e = (w,u) ∨ e = k := by
  let s : Finset (Arc G) := {(u,w),(w,u),k}
  have hs : s ⊆ incident G u := by
    intro z hz
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_incident.mpr ⟨hp.1,.inl rfl⟩
    · exact mem_incident.mpr ⟨hp.2,.inr rfl⟩
    · exact hk
  have hn : u ≠ w := ends_ne hG hp.1
  have h1 : (u,w) ≠ k := by rintro rfl; exact hkn hp.2
  have h2 : (w,u) ≠ k := by rintro rfl; exact hkn hp.1
  have hs3 : s.card = 3 := by simp [s, h1, h2, hn]
  have heq : s = incident G u := Finset.eq_of_subset_of_card_le hs (by
    rw [hs3,card_incident hG]; exact hG.1.2.2 u)
  rw [← heq] at he
  simpa only [s, Finset.mem_insert, Finset.mem_singleton] using he

private theorem pair_home_ne_third (h : Home G) (_hu : Conflict G u)
    (hp : Paired G (u,w)) (hm : h.home u = (u,w) ∨ h.home u = (w,u))
    (hkn : ¬ G.arc k.2 k.1) : X h u ≠ A (G := G) k := by
  intro he
  obtain ⟨_,rfl⟩ := (X_action h).mp he
  rcases hm with hm|hm <;> rw [hm] at hkn
  · exact hkn hp.2
  · exact hkn hp.1

theorem skeleton_pair_home (hG : Valid G) (h : Home G)
    (hu : Conflict G u) (huw : Paired G (u,w))
    (hm : h.home u = (u,w) ∨ h.home u = (w,u))
    (hk : k ∈ incident G u) (hkn : ¬ G.arc k.2 k.1) (y : Slot G) :
    (skeleton h).Adj (X h u) y ↔ y = A (G := G) k ∨
      (Conflict G w ∧ y = X h w) ∨ (¬Conflict G w ∧ y = A (G := G) (h.home u).swap) := by
  have hne := pair_home_ne_third h hu huw hm hkn
  constructor
  · intro hy
    rcases skeleton_cases hG h hy with ⟨e,he,hem,hye⟩ | ⟨v,hv,h1,h2,hyv⟩
    · rcases only_three hG huw hk hkn he with rfl|rfl|rfl
      · right; right
        have hw : ¬ Conflict G w := fun hw => both_not_middle huw hu hw hem
        refine ⟨hw,?_⟩
        rcases hm with hm|hm
        · exact (hem.2.1 ⟨u,hu,hm⟩).elim
        · rw [hm]; exact hye
      · right; right
        have hw : ¬ Conflict G w := fun hw => both_not_middle ⟨huw.2,huw.1⟩ hw hu hem
        refine ⟨hw,?_⟩
        rcases hm with hm|hm
        · rw [hm]; exact hye
        · exact (hem.2.1 ⟨u,hu,hm⟩).elim
      · exact .inl hye
    · by_cases hev : v = w
      · subst v
        have hw : Conflict G w := by
          by_contra hw
          have hh := skeleton_p2_mid hG h hu huw hw hm
          rcases hm with hm | hm <;> rw [hm] at hh
          · exact h2 hh
          · exact h1 hh
        exact .inr (.inl ⟨hw,hyv⟩)
      · have hnp : ¬ Paired G (u,v) := by
          intro hp
          have hn := ends_ne hG hp.1
          rcases only_three (e := (u,v)) hG huw hk hkn
              (mem_incident.mpr ⟨hp.1,.inl rfl⟩) with e1|e2|e3
          · exact hev (congrArg Prod.snd e1)
          · exact hn (congrArg Prod.snd e2.symm)
          · rw [← e3] at hkn; exact hkn hp.2
        obtain ⟨e,he,hend,hx⟩ := action_at_end h hv h1 h2 hnp
        have hek : e = k := by
          rcases only_three hG huw hk hkn he with ee|ee|ee
          · rcases hend with he1|he1
            · exact (hev (congrArg Prod.snd (he1.symm.trans ee))).elim
            · exact (hv.ne (congrArg Prod.fst (he1.symm.trans ee).symm)).elim
          · rcases hend with he1|he1
            · exact (hv.ne (congrArg Prod.snd (he1.symm.trans ee).symm)).elim
            · exact (hev (congrArg Prod.fst (he1.symm.trans ee))).elim
          · exact ee
        subst e
        exact .inl (hyv.trans (hx.resolve_left hne))
  · rintro (rfl|⟨hw,rfl⟩|⟨hw,rfl⟩)
    · exact skeleton_ray hG h hk hkn hne
    · exact skeleton_adj_pair hG h huw hu hw
    · apply skeleton_middle (skeleton_p2_mid hG h hu huw hw hm)
      rcases hm with hm|hm <;> rw [hm]
      · exact .inr rfl
      · exact .inl rfl

end Lax366914Proofs.Build
