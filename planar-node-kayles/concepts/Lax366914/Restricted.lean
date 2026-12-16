import Lax366914.History

/-!
---
title: The game restricted to actions of charge zero
type: definition
---
At each stage the restricted game allows only surviving actions whose
current charge is zero. Each choice still deletes the chosen vertex and
all its neighbors. The charge is recomputed on the new board.

The tree labels each branch with the chosen arc. Its depth is at most
the number of surviving vertices in the core. We write $g$ for its
Sprague–Grundy value. The record of past moves affects admissibility,
but all choices in this restricted game are determined by the core.
-/

namespace Lax366914.Restricted

open Geography Construction History
open scoped Classical

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

noncomputable def choices (S : Finset (Vertex G)) : Finset (Arc G) :=
  Finset.univ.filter fun e => Sum.inl (some e) ∈ S ∧ charge G c S e = 0

noncomputable def branches : ℕ → Finset (Vertex G) → Tree G.n
  | 0, _ => .leaf
  | rounds + 1, S =>
      Tree.branch (choices G c S) fun e =>
        branches rounds (NodeKayles.move (network G c a) S (Sum.inl (some e)))

noncomputable def game (S : Finset (Vertex G)) : Tree G.n :=
  branches G c a S.card S

noncomputable def g (S : Finset (Vertex G)) : ℕ :=
  Tree.value (game G c a S)

end Lax366914.Restricted
