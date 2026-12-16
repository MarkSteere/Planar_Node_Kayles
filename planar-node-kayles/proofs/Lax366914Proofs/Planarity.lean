import Lax366914.Planarity
import Lax366914Proofs.Assembly
import Lax366914Proofs.Fan

namespace Lax366914Proofs.Planarity

open Lax366914 Geography Construction Lax366914Proofs.Build

/--
---
conclusion: Lax366914.Planarity.planar
---
Lemma 7. Hall's theorem assigns distinct action labels to source positions
with conflicts. We subdivide the remaining segments as needed and split
vertices in the given drawing. At a three-segment fork an open sector
condition preserves future insertions. The two directions of an opposite
pair are treated separately. The resulting drawing contains all first
path vertices with their attachments. Extending each path gives a
straight-line drawing of the graph on the live labels.
-/
theorem planar (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    Valid G → Bipartition G c → StartArc G a →
    Lax68.Planar.IsPlanar (inducedNetwork G c a) := by
  intro hG _ ha
  exact fan hG (hubs_drawn hG c a ha)

end Lax366914Proofs.Planarity
