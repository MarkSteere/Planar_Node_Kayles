import Lax366914.Planarity

/-!
The network with each path truncated after a specified position.
Unused labels stay in the vertex type as isolated vertices.
-/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction

variable (G : Input)

/-- Every non-path label is retained. Along path `i` the allowed
indices run from zero through `cut i`, subject to the original length. -/
def fanSlot (cut : Path G → ℕ) : Vertex G → Prop
  | .inl _ => True
  | .inr (i,k) => k.val ≤ cut i

/-- Retain exactly the network edges whose endpoints have been reached. -/
noncomputable def fanNetwork (c : Fin G.n → Bool) (a : Arc G) (cut : Path G → ℕ) :
    SimpleGraph (Vertex G) where
  Adj x y := (network G c a).Adj x y ∧ fanSlot G cut x ∧ fanSlot G cut y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Actions, the extra vertex, and position zero on each path. -/
def isHub : Vertex G → Prop := fanSlot G (fun _ => 0)

/-- The graph immediately before extending the paths. -/
noncomputable def hubNetwork (c : Fin G.n → Bool) (a : Arc G) :
    SimpleGraph (Vertex G) := fanNetwork G c a (fun _ => 0)

theorem hubNetwork_adj {c : Fin G.n → Bool} {a : Arc G} {x y : Vertex G} :
    (hubNetwork G c a).Adj x y ↔
      (network G c a).Adj x y ∧ isHub G x ∧ isHub G y := .rfl

end Lax366914Proofs.Build
