import Lax366914Proofs.StageWedge
import Lax366914Proofs.Skeleton
import Lax366914Proofs.SkeletonRays
import Lax366914Proofs.ForkSlots

/-!
Application of the guarded wedge lemma to the skeleton. At a fork the
two actions away from the home are visible at the base. Every other
neighbor there is on the home segment. A new ray reaches a different
base only from the far endpoint of that base's home segment.
-/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes Lax68.Planar
variable {G : Input} {h : Home G}

private theorem Fork.base_eq (b : Fork h) :
    X h b.v = A (G := G) b.g := X_conflict h b.conf

private theorem Fork.distinct_far (hG : Valid G) (b : Fork h) {e : Arc G}
    (he : e ∈ incident G b.v) (hne : b.g ≠ e) :
    X h b.w ≠ A (G := G) e := by
  intro heq
  obtain ⟨hw,hwe⟩ := (X_action h).mp heq
  have hwv := h.endpoint hw
  rw [hwe] at hwv
  have hgw : b.v ≠ b.w := by
    have hg := h.arc b.conf
    rcases b.home with h₁|h₁ <;> rw [h₁] at hg
    · exact ends_ne hG hg
    · exact (ends_ne hG hg).symm
  obtain ⟨ha,hv⟩ := mem_incident.mp he
  have hpair : e = (b.v,b.w) ∨ e = (b.w,b.v) := by
    rcases hv with h₁|h₁ <;> rcases hwv with h₂|h₂
    · exact (hgw (h₁.symm.trans h₂)).elim
    · exact .inl (Prod.ext h₁ h₂)
    · exact .inr (Prod.ext h₂ h₁)
    · exact (hgw (h₁.symm.trans h₂)).elim
  have hn := b.g_single
  rcases b.home with hg|hg <;> rcases hpair with hp|hp
  · exact hne (hg.trans hp.symm)
  · rw [Fork.g,hg] at hn
    rw [hp] at ha
    exact hn ha
  · rw [Fork.g,hg] at hn
    rw [hp] at ha
    exact hn ha
  · exact hne (hg.trans hp.symm)

/-- The only incident actions other than the home give exactly the two
selected rays. The home ray extends as far as the other source endpoint. -/
private theorem Fork.neighbors (hG : Valid G) (b : Fork h) (a : Slot G)
    (ha : (skeleton h).Adj (A (G := G) b.g) a) :
    a = A (G := G) b.f ∨ a = A (G := G) b.e ∨ a = X h b.w := by
  rw [← b.base_eq] at ha
  obtain ⟨e,he,hcases⟩ := skeleton_bound hG h (plain_iff.mp b.plain) ha
  rcases hcases with ⟨hx,w,hw,rfl⟩|⟨hx,rfl⟩
  · obtain ⟨_,rfl⟩ := (X_action h).mp hx
    have hw' : w = b.w := by
      rcases hw with hw|hw <;> rcases b.home with hg|hg <;>
        have hv := hw.symm.trans hg <;> rw [Prod.mk.injEq] at hv <;> grind
    exact .inr (.inr (congrArg (X h) hw'))
  · rw [b.incident_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact (hx b.base_eq).elim
    · exact .inl rfl
    · exact .inr (.inl rfl)

private theorem Fork.far (b c : Fork h) (hbc : b ≠ c)
    (hr : A (G := G) b.g = A (G := G) c.f ∨ A (G := G) b.g = A (G := G) c.e) :
    A (G := G) c.g = X h b.w := by
  have he : b.g ∈ incident G c.v := by
    simp only [A,Sum.inl.injEq,Option.some.injEq] at hr
    rcases hr with he|he
    · exact he.symm ▸ c.f_mem
    · exact he.symm ▸ c.e_mem
  have hne := (Fork.v_injective h).ne hbc
  have hends := (mem_incident.mp he).2
  have hv : c.v = b.w := by
    rcases b.home with hg|hg <;> rw [Fork.g,hg] at hends
    · exact (hends.resolve_left hne).symm
    · exact (hends.resolve_right hne).symm
  rw [← c.base_eq,hv]

/-- The conflict edge is present directly in the skeleton. -/
theorem Fork.skeleton_gf (hG : Valid G) (b : Fork h) :
    (skeleton h).Adj (A (G := G) b.g) (A (G := G) b.f) := by
  rw [← b.base_eq]
  exact skeleton_ray hG h b.f_mem b.f_single (fun eq => b.gf ((X_action h).mp eq).2)

/-- This temporary edge will be subdivided in Stage 4. -/
theorem Fork.skeleton_ge (hG : Valid G) (b : Fork h) :
    (skeleton h).Adj (A (G := G) b.g) (A (G := G) b.e) := by
  rw [← b.base_eq]
  exact skeleton_ray hG h b.e_mem b.e_single (fun eq => b.ge ((X_action h).mp eq).2)

theorem second_planar (hG : Valid G) (h : Home G) : IsPlanar (second h) := by
  refine Geo.batch_planar (skeleton h) (fun b : Fork h => A (G := G) b.g)
    (fun b => A (G := G) b.f) (fun b => A (G := G) b.e) (fun b => X h b.w)
    (fun b => b.hub) (skeleton_planar hG h) ?_ (Fork.hub_injective hG h)
    (Fork.skeleton_gf hG) (Fork.skeleton_ge hG) ?_ ?_
    (fun b => Fork.distinct_far hG b b.f_mem b.gf)
    (fun b => Fork.distinct_far hG b b.e_mem b.ge)
    (Fork.neighbors hG) (Fork.hub_free hG) (fun b c => b.far c)
  · intro b c he
    apply Fork.v_injective h
    apply X_injective hG h
    rw [b.base_eq,c.base_eq]
    exact he
  · intro b
    rw [← b.base_eq]
    exact skeleton_home hG h b.conf b.home b.g_single
  · intro b he
    exact b.fe (by simpa [A] using he)

theorem skeleton_le (h : Home G) : skeleton h ≤ second h := by
  intro a b hab
  exact ⟨hab.ne,.inl hab⟩

/-- Actions on opposite arcs acquire no edges at Stage 2. Their
neighborhoods are unchanged when the pair operations begin. -/
theorem second_old (h : Home G) :
    ∀ (e : Arc G), Paired G e → ∀ y, (second h).Adj (A (G := G) e) y →
      (skeleton h).Adj (A (G := G) e) y := by
  intro e hp y ha
  rcases ha.2 with hsk | ⟨b,⟨he,_⟩|⟨_,he⟩⟩
  · exact hsk
  · exact (b.hub_ne_A e he.symm).elim
  · simp only [A, Sum.inl.injEq, Option.some.injEq] at he
    rcases he with rfl|rfl|rfl
    · exact (b.g_single hp.2).elim
    · exact (b.f_single hp.2).elim
    · exact (b.e_single hp.2).elim


/-- The hub at a processed fork has exactly the three rays needed later. -/
theorem Fork.hub_adj_iff (hG : Valid G) (b : Fork h) (z : Slot G) :
    (second h).Adj b.hub z ↔ z = A (G := G) b.g ∨ z = A (G := G) b.f ∨ z = A (G := G) b.e := by
  constructor
  · intro ha
    rcases ha.2 with hsk | ⟨c,⟨he,hz⟩|⟨_,he⟩⟩
    · exact (hub_free hG b z hsk).elim
    · rwa [hub_injective hG h he]
    · rcases he with he|he|he <;> exact (b.hub_ne_A _ he).elim
  · intro hz
    refine ⟨?_,.inr ⟨b,.inl ⟨rfl,hz⟩⟩⟩
    rcases hz with rfl|rfl|rfl <;> exact b.hub_ne_A _

theorem Fork.nextHub_isolated (_hG : Valid G) (b : Fork h) (z : Slot G) :
    ¬ (second h).Adj b.nextHub z := by
  intro ha
  rcases ha.2 with hsk | ⟨c,⟨he,_⟩|⟨_,he⟩⟩
  · exact b.mid_free (.inl rfl) z hsk
  · obtain ⟨rfl,hgf⟩ := b.mid_eq c (.inl rfl) (.inr rfl) he
    exact b.gf hgf
  · rcases he with he|he|he <;> exact b.mid_ne_A _ _ he

theorem Fork.reply_isolated (_hG : Valid G) (b : Fork h) (z : Slot G) :
    ¬ (second h).Adj (R (G := G) b.v) z := by
  intro ha
  rcases ha.2 with hsk | ⟨c,⟨he,_⟩|⟨_,he⟩⟩
  · apply skeleton_free h (x := R (G := G) b.v) _ _ z hsk
    · intro u
      unfold X
      split
      · simp [A,R]
      · split <;> simp [T,R]
    · intro e he
      cases he
  · obtain ⟨i,o,ht,_⟩ := c.mid_tag (.inr rfl)
    cases he.trans ht
  · rcases he with he|he|he <;> cases he

end Lax366914Proofs.Build
