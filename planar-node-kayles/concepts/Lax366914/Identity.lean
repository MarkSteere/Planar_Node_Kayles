import Lax366914.Restricted

/-!
---
title: Value identity and preservation of the starting value
type: proposition
---
Proposition 6 states that for every legal history that is currently
admissible, the ordinary Node Kayles value of the core $K$ is
$B \oplus g$, the bitwise XOR of its path total and its restricted
game value. The formula concerns the core alone. Detached fragments
can still contribute to the value of the full board.

At the start the core is the entire constructed board. Its ordinary
Node Kayles value equals the value of the given Geography input.
Both claims hold for either assignment of the two labels and every
permitted choice of start action.
-/

namespace Lax366914.Identity

open Geography Construction History Restricted

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

axiom core_value : Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
      NodeKayles.value (network G c a) (K G c a H) =
        B G c (K G c a H) ^^^ g G c a (K G c a H)

axiom initial : Valid G → Bipartition G c → StartArc G a →
    NodeKayles.value (network G c a) (live G c) = Geography.value G

end Lax366914.Identity
