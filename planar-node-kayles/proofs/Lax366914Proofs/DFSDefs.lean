import Lax366914Proofs.DFSGame
import Lax434930Proofs.InclusionAux.TimeHelpers.OutputTests

/-! Common data for the two depth-first game evaluators. -/
namespace Lax366914Proofs.DFS

open Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

structure Program where
  initial : Code Bool
  width : {I : Type} → Number I → Number I
  legal : {I : Type} → Number I → Number I → I → I → Test I
  child : {I : Type} → Number I → Number I → I → I → Code I

/-- Correctness of the word operations. A board is always followed by
an arbitrary saved suffix, even while testing moves and building a child. -/
structure Compiled (p : Program) (w : Word) {n : ℕ} (g : Game n) : Prop where
  header : (w.takeWhile id).length = n
  init : p.initial.eval (fun b => if b then [] else w) = [false, false] ++
    (List.replicate n true ++ false :: (List.replicate n true ++ false :: g.board g.start))
  bounded : ∀ s, (g.board s).length ≤ 2*n
  width : ∀ {I : Type} (N : Number I) (a : I → Word), N.value a = n →
    ∀ s, (p.width N).value a = (g.board s).length
  legal : ∀ {I : Type} (N J : Number I) (src bits : I) (a : I → Word)
    (s : g.Pos) (i : Fin n) (rest : Word), N.value a = n → J.value a = i.val →
    a src = w → a bits = g.board s ++ rest →
    ((p.legal N J src bits).value a = true ↔ g.allow s i)
  child : ∀ {I : Type} (N J : Number I) (src bits : I) (a : I → Word)
    (s : g.Pos) (i : Fin n) (rest : Word), N.value a = n → J.value a = i.val →
    a src = w → a bits = g.board s ++ rest → g.allow s i →
    (p.child N J src bits).eval a = g.board (g.play s i)

end Lax366914Proofs.DFS
