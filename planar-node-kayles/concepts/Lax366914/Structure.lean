import Lax366914.Target
import Lax366914.Construction

/-!
---
title: Connectivity, size, maximum degree and degeneracy
type: theorem
---
Section 7. The graph of the construction is connected, has maximum degree
at most 311, and is 3-degenerate. A single constant bounds both its
vertex and edge counts as multiples of the input's total number of
vertices and arcs. Each direction of a pair of opposite arcs is counted.

These statements concern only vertices actually put in the graph. They
apply to either choice of labels and every permissible choice of the
start action adjacent to the optional balancing vertex.
-/

namespace Lax366914.Structure

open scoped Classical
open Geography Construction

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

axiom connected : Valid G → Bipartition G c → StartArc G a →
    (inducedNetwork G c a).Connected

axiom maximumDegree : Valid G → Bipartition G c → StartArc G a →
    Target.DegreeAtMost (inducedNetwork G c a) 311

axiom degeneracy : Valid G → Bipartition G c → StartArc G a →
    Target.ThreeDegenerate (inducedNetwork G c a)

noncomputable def inputSize (I : Input) : ℕ :=
  I.n + (Finset.univ.filter (fun e : Arc I => I.arc e.1 e.2)).card

axiom linearSize : ∃ C : ℕ, ∀ (I : Input) (b : Fin I.n → Bool) (e : Arc I),
    Valid I → Bipartition I b → StartArc I e →
    (live I b).card ≤ C * inputSize I ∧
    (inducedNetwork I b e).edgeFinset.card ≤ C * inputSize I

end Lax366914.Structure
