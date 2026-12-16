import Lax366914Proofs.PairTemplates
import Lax366914Proofs.PairBase
import Lax366914Proofs.HomeCases

/-! Match the abstract opposite-pair insertion templates to concrete source
arcs and the ordered tags of the target graph. -/

namespace Lax366914Proofs.Build.Patches

open Lax366914 Geography Construction Homes
open scoped Classical

variable {G : Input} {u w : Fin G.n} {α β k l : Arc G} {H : SimpleGraph (Slot G)}

private theorem third_ne_swap (d : PairSide G u w α k) : α.swap ≠ k := by
  intro he
  apply d.single
  rw [← he]
  exact ⟨d.pair.2,d.pair.1⟩

private theorem third_ne_third (hG : Valid G) (d : PairSide G u w α k)
    (d' : PairSide G w u β l) : k ≠ l := by
  intro e
  subst l
  have h₁ := (mem_incident.mp d.third_incident).2
  have h₂ := (mem_incident.mp d'.third_incident).2
  have hne := d.ne hG
  have hp : k = (u,w) ∨ k = (w,u) := by
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (hne (h₁.symm.trans h₂)).elim
    · exact .inl (Prod.ext h₁ h₂)
    · exact .inr (Prod.ext h₂ h₁)
    · exact (hne (h₁.symm.trans h₂)).elim
  apply d.single
  have hd := d.pair
  rcases d.ends with h|h <;> rw [h] at hd <;>
    rcases hp with rfl|rfl <;> first | exact hd | exact ⟨hd.2,hd.1⟩

variable {a b : Slot G}

/-- The transition of the nonconflict pair action and the third arc. -/
def wing (G : Input) (u : Fin G.n) (α k : Arc G) : Slot G :=
  if α.1 = u then T (G := G) α.swap k else T (G := G) k α.swap

theorem cover_side (hG : Valid G) (d : PairSide G u w α k)
    (ht : twin H (A (G := G) α) (A (G := G) α.swap)
        (T (G := G) α α.swap) (T (G := G) α.swap α))
    (hs : side H (A (G := G) α) (A (G := G) α.swap) (A (G := G) k)
        (wing G u α k) (R (G := G) u) (outdegree G u = 2))
    (hl : LocalAt G u a b) : H.Adj a b := by
  rcases hl with ⟨i,hi,o,ho,_,hne,rfl,rfl⟩ | ⟨i,hi,o,ho,rfl,hop⟩ | ⟨o,ho,hout,_,rfl,rfl⟩
  · rw [d.choices_eq, Finset.mem_insert, Finset.mem_singleton] at hi ho
    rcases hi with rfl|rfl <;> rcases ho with rfl|rfl
    · exact (hne rfl).elim
    · exact hs.1
    · exact hs.1.symm
    · exact (hne rfl).elim
  · rcases d.dirs with ⟨h₁,h₂,he,_⟩|⟨h₁,h₂,he,_⟩
    · rw [wing,if_pos he] at hs
      rw [h₁,Finset.mem_singleton] at hi
      rw [h₂,Finset.mem_insert,Finset.mem_singleton] at ho
      subst i
      rcases ho with rfl|rfl <;> rcases hop with rfl|rfl
      · exact ht.2.2
      · exact ht.2.1
      · exact hs.2.1.1
      · exact hs.2.1.2
    · rw [wing,if_neg (show α.1 ≠ u from he ▸ (d.ne hG).symm)] at hs
      rw [h₁,Finset.mem_insert,Finset.mem_singleton] at hi
      rw [h₂,Finset.mem_singleton] at ho
      subst o
      rcases hi with rfl|rfl <;> rcases hop with rfl|rfl
      · exact ht.1.1
      · exact ht.1.2
      · exact hs.2.1.2
      · exact hs.2.1.1
  · have hc : o ∈ choices G u := by rw [choices,if_pos hout]; exact ho
    rw [d.choices_eq, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact (hs.2.2 hout).1
    · exact (hs.2.2 hout).2

theorem cover_bare (hG : Valid G) (d : PairSide G u w α k)
    (hw : ¬Conflict G w ∧ incoming G w = {(u,w)} ∧ outgoing G w = {(w,u)})
    (ht : twin H (A (G := G) α) (A (G := G) α.swap)
        (T (G := G) α α.swap) (T (G := G) α.swap α))
    (hl : LocalAt G w a b) : H.Adj a b := by
  have _ := d.ne hG
  rcases hl with ⟨_,_,_,_,hc,_⟩ | ⟨i,hi,o,ho,rfl,hb⟩ | ⟨_,_,ho,_⟩
  · exact (hw.1 hc).elim
  · rw [hw.2.1, Finset.mem_singleton] at hi
    rw [hw.2.2, Finset.mem_singleton] at ho
    subst i o
    rcases d.ends with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ht.1.1
    · exact ht.1.2
    · exact ht.2.2
    · exact ht.2.1
  · exact (hw.1 (.inr ho)).elim

private theorem pair_ne_swap (hG : Valid G) (d : PairSide G u w α k) : α ≠ α.swap :=
  fun h => ends_ne hG d.pair.1 (congrArg Prod.fst h)

theorem nodup_p2 (hG : Valid G) (d : PairSide G u w α k) :
   [A (G := G) α, A (G := G) α.swap, A (G := G) k,
    T (G := G) α α.swap, T (G := G) α.swap α, wing G u α k, R (G := G) u].Nodup := by
  unfold wing
  split <;> simp [A,T,R,pair_ne_swap hG d,(pair_ne_swap hG d).symm,
    d.distinct, third_ne_swap d]

theorem nodup_p34 (hG : Valid G) (d : PairSide G u w α k) (d' : PairSide G w u α.swap l) :
   [A (G := G) α, A (G := G) α.swap, A (G := G) k, A (G := G) l,
    T (G := G) α α.swap, T (G := G) α.swap α, wing G u α k, R (G := G) u,
    wing G w α.swap l, R (G := G) w].Nodup := by
  have nl : α ≠ l := third_ne_swap d'
  unfold wing
  split <;> split <;> simp [A,T,R,pair_ne_swap hG d,(pair_ne_swap hG d).symm,
    d.distinct,third_ne_swap d,nl,d'.distinct,d.ne hG,third_ne_third hG d d']

theorem nodup_p5 (hG : Valid G) (d : PairSide G u w α k) (d' : PairSide G w u α l) :
   [A (G := G) α, A (G := G) α.swap, A (G := G) k, A (G := G) l,
    T (G := G) α α.swap, T (G := G) α.swap α, wing G u α k, R (G := G) u,
    wing G w α l, R (G := G) w].Nodup := by
  unfold wing
  split <;> split <;> simp [A,T,R,pair_ne_swap hG d,(pair_ne_swap hG d).symm,
    d.distinct,third_ne_swap d,d'.distinct,third_ne_swap d',d.ne hG,third_ne_third hG d d']

end Lax366914Proofs.Build.Patches
