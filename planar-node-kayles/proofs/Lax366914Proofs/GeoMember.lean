import Lax366914.SourceProblem
import Lax366914Proofs.GeoMemGame
import Lax366914Proofs.DFS

namespace Lax366914Proofs.GeoMember

open Lax366914 Lax366914.Geography

/--
---
conclusion: Lax366914.SourceProblem.membership
---
The input check recovers exactly the words encoding a directed graph
with one designated start. The depth-first evaluator stores the token
and all visited vertices in each frame and follows the Geography rule.
-/
theorem membership : SourceProblem.allWins ∈ Lax434930.PolynomialSpace.PSPACE := by
  exact DFS.membership Input.n word GeoMem.game GeoMem.program GeoMem.compiled
    (fun w hw => GeoMem.initial_bad _ hw)

end Lax366914Proofs.GeoMember
