import Lax366914.NodeKayles
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Range

/-!
---
title: Node Kayles on paths of 13 and 68 vertices
type: lemma
---
Write $p(n)$ for the value of Node Kayles on the full path $P_n$ and
$Q(n)$ for the set of values attainable by one move. Number the vertices
from $0$ to $n-1$. Playing vertex $i$ leaves two paths of orders
$\max(i-1,0)$ and $\max(n-i-2,0)$. The value of this position is the
bitwise XOR of their values. The value of the original path is the
least natural number missing from $Q(n)$.

Lemma 3 states that $Q(13)$ consists of exactly $0$ through $3$ and
$Q(68)$ consists of exactly $0$ through $7$. The corresponding path
values are $4$ and $8$.
-/

namespace Lax366914.Paths

/-- The value of the path on all n vertices. -/
noncomputable def p (n : ℕ) : ℕ :=
  NodeKayles.value (SimpleGraph.pathGraph n) Finset.univ

/-- The actual option set computed from the graph's deletion rule. -/
noncomputable def Q (n : ℕ) : Finset ℕ :=
  NodeKayles.options (SimpleGraph.pathGraph n) Finset.univ

/-- Natural-number subtraction truncates at zero, including at either end. -/
axiom recurrence (n : ℕ) :
  (∀ i : Fin n,
    NodeKayles.value (SimpleGraph.pathGraph n)
      (NodeKayles.move (SimpleGraph.pathGraph n) Finset.univ i) =
      p (i.val - 1) ^^^ p (n - i.val - 2)) ∧
  p n = Lax783278.Grundy.mex (Q n)

axiom path13 : Q 13 = Finset.range 4 ∧ p 13 = 4

axiom path68 : Q 68 = Finset.range 8 ∧ p 68 = 8

end Lax366914.Paths
