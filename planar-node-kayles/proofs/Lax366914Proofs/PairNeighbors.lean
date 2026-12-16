import Lax366914Proofs.PairBase
import Lax366914Proofs.SkeletonRays
import Lax366914Proofs.HomeCases

/-! Opposite pairs have disjoint endpoint sets. Until a pair is processed,
its home action keeps precisely the two neighbors in the skeleton. -/

namespace Lax366914Proofs.Build.Patches

open Lax366914 Geography Construction Homes

variable {G : Input} {u w : Fin G.n} {α k l : Arc G} {F : SimpleGraph (Slot G)}
  {S : Set (Fin G.n)}

def PairClosed (G : Input) (S : Set (Fin G.n)) : Prop :=
  ∀ e : Arc G, Paired G e → e.1 ∈ S → e.2 ∈ S

theorem action_outside (hS : PairClosed G S) (hu : u ∉ S) (hk : k ∈ incident G u) :
    ¬ PairTouch G S (A (G := G) k) := by
  rintro (⟨e,he,hs,ha⟩ | ⟨i,o,_,ht⟩ | ⟨v,_,hr⟩)
  · have hke : k = e := by simpa [A] using ha
    subst e
    rcases (mem_incident.mp hk).2 with rfl|rfl
    · exact hu hs
    · exact hu (hS k he hs)
  · cases ht
  · cases hr

private theorem local_ends {v : Fin G.n} {a b : Slot G} (hl : LocalAt G v a b)
    (he : a = A (G := G) α ∨ b = A (G := G) α) : α ∈ incident G v := by
  rcases hl with ⟨i,hi,j,hj,_,_,rfl,rfl⟩ | ⟨i,hi,o,ho,rfl,rfl|rfl⟩ |
      ⟨o,ho,_,_,rfl,rfl⟩
  · simp only [A, Sum.inl.injEq, Option.some.injEq] at he
    rcases he with rfl|rfl
    · exact choices_subset G v hi
    · exact choices_subset G v hj
  · rcases he with ha|ha
    · cases ha
    · have hia : i = α := by simpa [A] using ha
      subst α
      exact Finset.mem_union.mpr (.inl hi)
  · rcases he with ha|ha
    · cases ha
    · have hoa : o = α := by simpa [A] using ha
      subst α
      exact Finset.mem_union.mpr (.inr ho)
  · rcases he with ha|ha
    · cases ha
    · have hoa : o = α := by simpa [A] using ha
      subst α
      exact Finset.mem_union.mpr (.inr ho)

theorem paired_adj (hG : Valid G) (h : Home G)
    (hsk : skeleton h ≤ F)
    (hnew : ∀ (e : Arc G), Paired G e → ∀ y, F.Adj (A (G := G) e) y →
      (skeleton h).Adj (A (G := G) e) y)
    (hS : PairClosed G S) (hu : u ∉ S) (hw : w ∉ S)
    (d : PairSide G u w α k) (hm : h.home u = α)
    (hl : (Conflict G w ∧ h.home w = l) ∨ (¬ Conflict G w ∧ l = α.swap))
    (z : Slot G) :
    (pairPartial (G := G) F S).Adj (A (G := G) α) z ↔
    z = A (G := G) l ∨ z = A (G := G) k := by
  have hp : Paired G (u,w) := by
    have hα := d.pair
    rcases d.ends with rfl|rfl
    · exact hα
    · exact ⟨hα.2,hα.1⟩
  have he : h.home u = (u,w) ∨ h.home u = (w,u) := hm.symm ▸ d.ends
  have hs := skeleton_pair_home hG h d.conflict hp he d.third_incident
    (fun hr => d.single ⟨d.third_arc,hr⟩) z
  rw [X_conflict h d.conflict, hm] at hs
  have hlw : l ∈ incident G w := by
    rcases hl with ⟨hc,hl⟩|⟨_,hl⟩
    · exact hl ▸ h.incident hc
    · rw [hl]
      refine mem_incident.mpr ⟨d.pair.2,?_⟩
      rcases d.ends with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  have heq : (skeleton h).Adj (A (G := G) α) z ↔
      z = A (G := G) l ∨ z = A (G := G) k := by
    rw [hs]
    rcases hl with ⟨hc,hl⟩|⟨hc,hl⟩
    · rw [X_conflict h hc,hl]
      simp [hc,or_comm]
    · simp [hc,hl,or_comm]
  constructor
  · rintro ⟨_,⟨had,_,_⟩|⟨v,hv,hloc⟩⟩
    · exact heq.mp (hnew _ d.pair _ had)
    · have hmem : α ∈ incident G v := by
        rcases hloc with hloc|hloc
        · exact local_ends hloc (.inl rfl)
        · exact local_ends hloc (.inr rfl)
      have hor := (mem_incident.mp hmem).2
      rcases d.ends with hα|hα <;> rw [hα] at hor <;> dsimp only at hor <;> rcases hor with he|he
      · exact (hu (he.symm ▸ hv)).elim
      · exact (hw (he.symm ▸ hv)).elim
      · exact (hw (he.symm ▸ hv)).elim
      · exact (hu (he.symm ▸ hv)).elim
  · intro hz
    have had := heq.mpr hz
    refine ⟨had.ne,.inl ⟨hsk had,action_outside hS hu (choices_subset G u d.alpha_mem),?_⟩⟩
    rcases hz with rfl|rfl
    · exact action_outside hS hw hlw
    · exact action_outside hS hu d.third_incident

end Lax366914Proofs.Build.Patches
