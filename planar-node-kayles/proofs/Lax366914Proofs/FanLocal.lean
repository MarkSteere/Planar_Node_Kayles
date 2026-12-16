import Lax366914Proofs.ForkSlots

/-! At a fork the two possible orientations give the same checklist
of edges, except that only the fork with two exits has a reply hub. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes

/-- Once the two transitions, conflict and optional two-attachment
reply have been drawn, every local edge at this fork is present. -/
theorem fork_local {G : Input} (hG : Valid G) (h : Home G)
    (F : SimpleGraph (Slot G)) (b : Fork h)
    (h1 : F.Adj (A (G := G) b.g) (A (G := G) b.f))
    (h2 : F.Adj b.hub (A (G := G) b.f))
    (h3 : F.Adj b.hub (A (G := G) b.e))
    (h4 : F.Adj b.nextHub (A (G := G) b.g))
    (h5 : F.Adj b.nextHub (A (G := G) b.e))
    (h6 : outdegree G b.v = 2 →
      F.Adj (R (G := G) b.v) (A (G := G) b.g) ∧
      F.Adj (R (G := G) b.v) (A (G := G) b.f))
    {x y : Slot G} (hl : LocalAt G b.v x y) : F.Adj x y := by
  rcases hl with ⟨i,hi,j,hj,_,hne,rfl,rfl⟩ | ⟨i,hi,o,ho,rfl,hact⟩ |
    ⟨o,ho,hd,_,rfl,rfl⟩
  · rw [b.choices_eq, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · exact h1
    · exact h1.symm
    · exact (hne rfl).elim
  · rcases b.shape with ⟨hin,hout⟩ | ⟨hin,hout⟩
    · rw [hin, Finset.mem_singleton] at hi
      rw [hout, Finset.mem_insert, Finset.mem_singleton] at ho
      subst i
      have he := (mem_incoming.mp (show b.e ∈ incoming G b.v by rw [hin]; simp)).2
      have hh : b.hub = T (G := G) b.e b.f := if_pos he
      have hn : b.nextHub = T (G := G) b.e b.g := if_pos he
      rcases ho with rfl | rfl
      · rw [← hn]
        exact hact.elim (fun hy => hy.symm ▸ h5) (fun hy => hy.symm ▸ h4)
      · rw [← hh]
        exact hact.elim (fun hy => hy.symm ▸ h3) (fun hy => hy.symm ▸ h2)
    · rw [hin, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [hout, Finset.mem_singleton] at ho
      subst o
      have hem := mem_outgoing.mp (show b.e ∈ outgoing G b.v by rw [hout]; simp)
      have he : b.e.2 ≠ b.v := fun he => ends_ne hG hem.1 (hem.2.trans he.symm)
      have hh : b.hub = T (G := G) b.f b.e := if_neg he
      have hn : b.nextHub = T (G := G) b.g b.e := if_neg he
      rcases hi with rfl | rfl
      · rw [← hn]
        exact hact.elim (fun hy => hy.symm ▸ h4) (fun hy => hy.symm ▸ h5)
      · rw [← hh]
        exact hact.elim (fun hy => hy.symm ▸ h2) (fun hy => hy.symm ▸ h3)
  · have hmem : o ∈ choices G b.v := by rw [choices, if_pos hd]; exact ho
    rw [b.choices_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (h6 hd).1
    · exact (h6 hd).2

end Lax366914Proofs.Build
