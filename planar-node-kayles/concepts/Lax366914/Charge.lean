import Lax366914.History

/-!
---
title: Charge of a surviving action
type: lemma
---
Lemma 4 applies after every legal history. For a surviving action
$e=(u,v)$, take the label of $u$ if $u$ has not been entered and zero
otherwise. XOR that number with the label of $v$ if an action leaving
$v$ has been played, or with zero otherwise. The result is the charge
of $e$. There is no admissibility requirement.
-/

namespace Lax366914.Charge

open Geography Construction History
open scoped Classical

axiom formula (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (valid : Geography.Valid G) (color : Bipartition G c) (start : StartArc G a)
    (H : List (Vertex G)) (legal : Legal G c a H)
    (e : Arc G) (survives : Sum.inl (some e) ∈ K G c a H) :
    charge G c (K G c a H) e =
      (if Entered G (record G H) e.1 then 0 else label (c e.1)) ^^^
      (if Departed G (record G H) e.2 then label (c e.2) else 0)

end Lax366914.Charge
