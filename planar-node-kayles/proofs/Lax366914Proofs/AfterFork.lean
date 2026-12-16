import Lax366914Proofs.FinishBatch
import Lax366914Proofs.ForkSlots
import Lax366914Proofs.SkeletonLocal
import Lax366914Proofs.FanLocal

/-!
At each fork, subdivide its temporary edge and add a reply precisely
when the two conflict arcs are exits. The existing conflict and the
attachments of its first transition remain in the graph.
-/

set_option autoImplicit false
namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes Lax68.Planar

variable {G : Input}

theorem after_fork (hG : Valid G) (h : Home G) (F : SimpleGraph (Slot G)) (hp : IsPlanar F)
    (hgf : ∀ b : Fork h, F.Adj (A (G := G) b.g) (A (G := G) b.f))
    (hge : ∀ b : Fork h, F.Adj (A (G := G) b.g) (A (G := G) b.e))
    (hh : ∀ (b : Fork h) z, F.Adj b.hub z ↔
      z = A (G := G) b.g ∨ z = A (G := G) b.f ∨ z = A (G := G) b.e)
    (hn : ∀ (b : Fork h) z, ¬ F.Adj b.nextHub z)
    (hr : ∀ (b : Fork h) z, ¬ F.Adj (R (G := G) b.v) z)
    (hold : ∀ v x y, (¬ ∃ b : Fork h, b.v = v) → LocalAt G v x y → F.Adj x y) :
    ∃ F' : SimpleGraph (Slot G), IsPlanar F' ∧ ∀ v x y, LocalAt G v x y → F'.Adj x y := by
  have hnext : Function.Injective (Fork.nextHub (h := h)) := by
    intro b c he
    exact (b.mid_eq c (.inl rfl) (.inl rfl) he).1
  have hreply : Function.Injective (fun b : Fork h => R (G := G) b.v) := by
    intro b c he
    exact Fork.v_injective h (by simpa [R] using he)
  have hsep (b c : Fork h) : b.nextHub ≠ R (G := G) c.v := by
    obtain ⟨i,o,he,_⟩ := b.mid_tag (.inl (rfl : b.g = b.g))
    rw [Fork.nextHub,he]
    simp [R,T]
  have hact : Function.Injective (fun b : Fork h => A (G := G) b.g) := by
    intro b c he
    exact Fork.v_injective h (h.inj b.conf c.conf (by simpa [A] using he))
  obtain ⟨J,pJ,keep,trans,reply⟩ := Geo.finish_batch F
    (fun b : Fork h => A (G := G) b.g) (fun b => A (G := G) b.f)
    (fun b => A (G := G) b.e) Fork.hub Fork.nextHub (fun b => R (G := G) b.v)
    (fun b => outdegree G b.v = 2) hp hge
    (fun b => (hh b _).mpr (.inl rfl)) (fun b => (hh b _).mpr (.inr (.inl rfl)))
    (fun b => (hgf b).ne) (fun b z => (hh b z).mp) (Fork.hub_injective hG h)
    (fun b c => b.hub_ne_A c.g) (fun b c => b.hub_ne_A c.f)
    (fun b c => b.hub_ne_A c.e) hn hr hnext hreply hsep hact (fork_edges_distinct hG)
  have saved {v x y} (hl : LocalAt G v x y) (ha : F.Adj x y) : J.Adj x y :=
    keep x y ha (fun b => (protect hG h hl b).1)
      (fun b he he' => (protect hG h hl b).2 he' he)
  refine ⟨J,pJ,?_⟩
  intro v x y hl
  by_cases hb : ∃ b : Fork h, b.v = v
  · obtain ⟨b,rfl⟩ := hb
    have hg : LocalAt G b.v (A (G := G) b.g) (A (G := G) b.f) :=
      .inl ⟨b.g,h.mem b.conf,b.f,by rw [b.choices_eq]; simp,b.conf,b.gf,rfl,rfl⟩
    have hu (z : Slot G) (ha : F.Adj b.hub z) : J.Adj b.hub z :=
      keep _ _ ha (fun c he => (b.hub_ne_A c.g he).elim) (fun c _ => b.hub_ne_A c.e)
    exact fork_local hG h J b (saved hg (hgf b))
      (hu _ ((hh b _).mpr (.inr (.inl rfl)))) (hu _ ((hh b _).mpr (.inr (.inr rfl))))
      (trans b).1 (trans b).2 (reply b) hl
  · exact saved hl (hold v x y hb hl)

end Lax366914Proofs.Build
