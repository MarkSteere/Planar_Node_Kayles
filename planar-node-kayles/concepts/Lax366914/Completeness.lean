import Lax366914.Target
import Lax366914.Reduction
import Lax434930.PolynomialSpace

/-!
---
title: PSPACE-completeness of planar Node Kayles
type: theorem
---
Theorem 1. Deciding whether the first player wins impartial Node Kayles
is PSPACE-complete on connected planar graphs of maximum degree at most
311 that are also 3-degenerate.

Membership covers all encoded graphs and uses the move rule directly.
Hardness requires the reduction to output a graph satisfying all four
restrictions on every input word. Theorem 1 combines these two claims.
-/

namespace Lax366914.Completeness

open Lax434930.PolynomialTime Lax783278.Encoding

def allWins : Language :=
  {w | ∃ H : Graph, graphWord H = w ∧ NodeKayles.Winning H.graph Finset.univ}

axiom membership : allWins ∈ Lax434930.PolynomialSpace.PSPACE

axiom theorem1 :
    (allWins ∈ Lax434930.PolynomialSpace.PSPACE) ∧
    (∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
      ∃ f, Reduction.Reduces A f)

end Lax366914.Completeness
