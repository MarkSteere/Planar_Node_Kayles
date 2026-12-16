import Lax366914.Restricted

/-!
---
title: Admissibility and the Geography game tree
type: lemma
---
Lemma 5 makes three claims. At the end of any admissible legal history,
playing a surviving action of charge zero gives another admissible legal
history. The restricted game on the core of every admissible history has
value at most two. From the initial board its entire tree is the Geography
game tree, including the arc labels on all branches.
-/

namespace Lax366914.Restriction

open Geography Construction History Restricted

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

axiom preserves : Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
    ∀ e ∈ choices G c (K G c a H),
      Legal G c a (H ++ [Sum.inl (some e)]) ∧
      Admissible G c a (H ++ [Sum.inl (some e)])

axiom bound : Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
      g G c a (K G c a H) ≤ 2

axiom game_tree : Valid G → Bipartition G c → StartArc G a →
    game G c a (live G c) = Geography.tree G

end Lax366914.Restriction
