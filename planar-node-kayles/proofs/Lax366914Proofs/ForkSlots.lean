import Lax366914Proofs.Fork
import Lax366914Proofs.SkeletonBase
import Lax366914Proofs.StageWedge

/-! A three-segment conflict has two transition hubs, distinguished by
which of the two conflict actions is attached to it. -/
namespace Lax366914Proofs.Build
open Lax366914 Geography Construction Homes
open scoped Classical
variable {G : Input} {h : Home G}

def Fork.mid (b : Fork h) (z : Arc G) : Slot G :=
  if b.e.2 = b.v then T (G := G) b.e z else T (G := G) z b.e

abbrev Fork.hub (b : Fork h) : Slot G := b.mid b.f
abbrev Fork.nextHub (b : Fork h) : Slot G := b.mid b.g

noncomputable def second (h : Home G) : SimpleGraph (Slot G) :=
  Geo.batch (skeleton h) (fun b : Fork h => A (G := G) b.g)
    (fun b => A (G := G) b.f) (fun b => A (G := G) b.e) (fun b => b.hub)

theorem Fork.mid_ne_A (b : Fork h) (z a : Arc G) : b.mid z ≠ A (G := G) a := by
  unfold mid
  split <;> simp [T,A]

theorem Fork.hub_ne_A (b : Fork h) (a : Arc G) : b.hub ≠ A (G := G) a :=
  b.mid_ne_A _ _

theorem Fork.mid_tag (b : Fork h) {z : Arc G} (hz : z = b.g ∨ z = b.f) :
    ∃ i o, b.mid z = T (G := G) i o ∧ i.2 = b.v := by
  unfold mid
  split
  next hi => exact ⟨_,_,rfl,hi⟩
  next hi =>
    refine ⟨_,_,rfl,?_⟩
    rcases b.shape with ⟨he,_⟩|⟨he,_⟩
    · exact (hi (mem_incoming.mp (show b.e ∈ incoming G b.v by rw [he]; simp)).2).elim
    · refine (mem_incoming.mp (show z ∈ incoming G b.v from ?_)).2
      rw [he,Finset.mem_insert, Finset.mem_singleton]
      exact hz

theorem Fork.mid_eq (b c : Fork h) {z w : Arc G} (hz : z = b.g ∨ z = b.f)
    (hw : w = c.g ∨ w = c.f) (he : b.mid z = c.mid w) : b = c ∧ z = w := by
  obtain ⟨i,o,hi,hv⟩ := b.mid_tag hz
  obtain ⟨i',o',hi',hv'⟩ := c.mid_tag hw
  have hh := hi.symm.trans (he.trans hi')
  simp only [T, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hh
  have hbc := Fork.v_injective h (hv.symm.trans ((congrArg Prod.snd hh.1.1).trans hv'))
  subst c
  refine ⟨rfl,?_⟩
  unfold mid at he
  split at he <;> simpa [T] using he

theorem Fork.hub_injective (_hG : Valid G) (h : Home G) :
    Function.Injective (Fork.hub (h := h)) :=
  fun b c he => (b.mid_eq c (.inr rfl) (.inr rfl) he).1

theorem Fork.mid_free (b : Fork h) {z} (hz : z = b.g ∨ z = b.f) (u : Slot G) :
    ¬ (skeleton h).Adj (b.mid z) u := by
  refine skeleton_free h ?_ (b.mid_ne_A z) u
  intro v he
  obtain ⟨i,o,ht,hv⟩ := b.mid_tag hz
  obtain ⟨hn,hi⟩ := X_transition h (he.symm.trans ht)
  exact hn ((hv.symm.trans (mem_incoming.mp hi.1).2) ▸ b.conf)

theorem Fork.hub_free (_hG : Valid G) (b : Fork h) (z : Slot G) :
    ¬ (skeleton h).Adj b.hub z := b.mid_free (.inr rfl) z

end Lax366914Proofs.Build
