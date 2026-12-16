import Lax366914.Reduction
import Lax366914.Identity
import Lax366914.Restriction
import Lax366914Proofs.Restriction
import Lax366914Proofs.Core
import Lax366914Proofs.Totals

namespace Lax366914Proofs.Winner

open Lax366914 Geography Construction History Restricted

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

/--
---
conclusion: Lax366914.Identity.initial
---
The empty history is admissible. Its core is the starting board and
the balancing paths make its total zero. Proposition 6 and the tree
equality of Lemma 5 now identify the two starting values.
-/
theorem initial : Valid G → Bipartition G c → StartArc G a →
    NodeKayles.value (network G c a) (live G c) = Geography.value G := by
  intro hv hc ha
  have h := Identity.core_value G c a hv hc ha [] (by simp [Legal, LegalFrom])
    (Restrict.admissible_nil G c a)
  rw [Core.K_nil, Charge.B_live, Nat.zero_xor, g, Restriction.game_tree G c a hv hc ha] at h
  exact h

private theorem route (r : ℕ) (v : Fin G.n) (seen : Finset (Fin G.n)) :
    WinningAfter G r v seen ↔ Tree.value (treeAfter G r v seen) ≠ 0 := by
  induction r generalizing v seen with
  | zero =>
    change False ↔ (0 : ℕ) ≠ 0
    simp
  | succ r ih =>
    rw [WinningAfter, treeAfter, Restrict.value_branch, SG.mex_ne_zero_iff, Finset.mem_image]
    simp only [ih, ne_eq, not_not]

/--
---
conclusion: Lax366914.Reduction.sameWinner
---
In either game a move wins precisely when the following position has
value zero. The equality of the initial values therefore identifies
the winning players under the two ordinary move rules.
-/
theorem sameWinner : Valid G → Bipartition G c → StartArc G a →
    (NodeKayles.Winning (network G c a) (live G c) ↔ Winning G) := by
  intro hv hc ha
  rw [NodeKayles.winning_iff, Identity.initial G c a hv hc ha]
  exact (route G G.n G.start {G.start}).symm

end Lax366914Proofs.Winner
