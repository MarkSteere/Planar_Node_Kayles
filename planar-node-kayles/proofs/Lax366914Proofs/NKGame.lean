import Lax366914Proofs.DFSGame
import Lax366914.Completeness

/-! The abstract search starts with all vertices. For this game the
only legality test is whether a vertex still belongs to the board. -/
namespace Lax366914Proofs.NKMember

open Lax783278.Encoding Lax366914.NodeKayles
open scoped Classical

noncomputable def game (G : Graph) : DFS.Game G.vertices where
  Pos := Finset (Fin G.vertices)
  start := Finset.univ
  play := move G.graph
  allow := fun S v => v ∈ S
  wins := WinningAfter G.graph
  zero := by simp [WinningAfter]
  succ := by intro k s; rfl
  board := fun S => (List.finRange G.vertices).map fun i => decide (i ∈ S)

theorem winner (G : Graph) : (game G).wins G.vertices (game G).start ↔
    Winning G.graph Finset.univ := by
  change WinningAfter G.graph G.vertices Finset.univ ↔ _
  rw [Winning, Finset.card_univ, Fintype.card_fin]

end Lax366914Proofs.NKMember
