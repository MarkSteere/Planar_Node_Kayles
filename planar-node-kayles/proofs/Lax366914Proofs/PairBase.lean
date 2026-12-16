import Lax366914Proofs.Slots

/-!
A local conflict or an attachment to a two-action path. In an ordered
transition, the middle source vertex is the head of the first action.
Both transitions of an opposite pair are therefore represented.
-/
namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Homes

def PairEnd (G : Input) (v : Fin G.n) : Prop := ∃ w, Paired G (v,w)

def LocalAt (G : Input) (v : Fin G.n) (x y : Slot G) : Prop :=
  (∃ e ∈ choices G v, ∃ f ∈ choices G v, Conflict G v ∧ e ≠ f ∧
    x = A (G := G) e ∧ y = A (G := G) f) ∨
  (∃ i ∈ incoming G v, ∃ o ∈ outgoing G v,
    x = T (G := G) i o ∧ (y = A (G := G) i ∨ y = A (G := G) o)) ∨
  (∃ e ∈ outgoing G v, outdegree G v = 2 ∧ (∃ i, i ∈ incoming G v) ∧
    x = R (G := G) v ∧ y = A (G := G) e)

def PairTouch (G : Input) (S : Set (Fin G.n)) (x : Slot G) : Prop :=
  (∃ e, Paired G e ∧ e.1 ∈ S ∧ x = A (G := G) e) ∨
  (∃ i o : Arc G, i.2 ∈ S ∧ x = T (G := G) i o) ∨
  (∃ v ∈ S, x = R (G := G) v)

variable {G : Input}

def pairPartial (F : SimpleGraph (Slot G)) (S : Set (Fin G.n)) :
    SimpleGraph (Slot G) where
  Adj x y := x ≠ y ∧
    ((F.Adj x y ∧ ¬ PairTouch G S x ∧ ¬ PairTouch G S y) ∨
    (∃ v ∈ S, LocalAt G v x y ∨ LocalAt G v y x))
  symm := by
    constructor
    rintro x y ⟨hne,h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hxy,hx,hy⟩ | ⟨v,hv,hvxy⟩
    · exact .inl ⟨hxy.symm,hy,hx⟩
    · exact .inr ⟨v,hv,hvxy.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def pairGraph (F : SimpleGraph (Slot G)) := pairPartial (G := G) F (PairEnd G)

end Lax366914Proofs.Build
