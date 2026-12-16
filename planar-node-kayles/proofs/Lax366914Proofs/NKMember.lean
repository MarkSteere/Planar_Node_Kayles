import Lax366914Proofs.DFS
import Lax366914Proofs.NKGame

/-! Node Kayles membership. A board uses one bit per vertex, set exactly
when the vertex survives. Width zero is allowed. -/
namespace Lax366914Proofs.NKMember

open Lax434930.PolynomialTime Lax434930.PolynomialSpace
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax783278.Encoding
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.CodeStepper
open Lax783278Proofs.MachineCode
open Lax366914.NodeKayles
open scoped Classical

def initial : Code Bool :=
  let N : Number (Option (Option Bool)) := .length (some none)
  graphHeaderCode false <|
    Code.when ((Test.lt N (.length (some (some false)))).and (matrixTest N none))
      (.append (.literal [false,false]) (frameCode N N N.code))
      (.literal [true,false])

theorem initial_eval (w : Word) :
    initial.eval (args w []) = if ValidGraphHeader w then
      [false,false] ++ rawFrame (inputVars w) (inputVars w) (List.replicate (inputVars w) true)
      else [true,false] := by
  simp only [initial, graphHeaderCode, eval_bind, Number.correct, dropCode_eval,
    leadingOnes_value, Number.length, Number.add, Number.constant, extend,
    Option.elim_none, Option.elim_some, List.length_replicate]
  simp only [Code.eval_when, Test.and, Bool.and_eq_true, Test.lt,
    decide_eq_true_eq, matrixTest_value, eval_append, frameCode_eval]
  simp only [extend, Option.elim_none, Option.elim_some,
    List.length_replicate, Code.eval]
  simp [ValidGraphHeader, inputVars, afterVars, args]
  split <;> rename_i h <;> simp only [h, and_self, ↓reduceIte]

def removeCode {I : Type} (n j : Number I) (src bits : I) : Code I :=
  let i : Number (Option I) := .length none
  let adj := (((n.add (.constant 1)).add (j.mul n)).rename some).add i
  Code.loop n (((Test.input (some bits) i).and (Test.eq i (j.rename some)).not).and
    (Test.input (some src) adj).not).code

theorem remove_eval {I : Type} (N J : Number I) (src bits : I) (a : I → Word) :
    (removeCode N J src bits).eval a =
      (List.range (N.value a)).map fun i =>
        bit (a bits) i && !decide (i = J.value a) &&
          !bit (a src) (N.value a + 1 + J.value a * N.value a + i) := by
  simp only [removeCode, Code.eval_loop, Test.correct]
  simp only [Test.and, Test.not, Test.eq_value, Test.input, Number.rename, Number.add,
    Number.length, Number.mul, Number.constant, extend, Option.elim_none, Option.elim_some,
    List.length_replicate, ← List.map_eq_flatMap]
  rfl

theorem remove_correct {I : Type} (N J : Number I) (src bits : I) (a : I → Word)
    (G : Graph) (S : Finset (Fin G.vertices)) (i : Fin G.vertices) (rest : Word)
    (hn : N.value a = G.vertices) (hj : J.value a = i.val)
    (hs : a src = graphWord G) (hb : a bits = clauseBits S ++ rest) :
    (removeCode N J src bits).eval a = clauseBits (move G.graph S i) := by
  rw [remove_eval, hn, hj, hs, hb, ← map_finRange_val G.vertices, List.map_map]
  apply List.map_congr_left
  intro v _
  change (bit (clauseBits S ++ rest) v.val && !decide (v.val = i.val) &&
    !bit (graphWord G) (G.vertices + 1 + i.val * G.vertices + v.val)) =
      decide (v ∈ move G.graph S i)
  rw [Nat.add_assoc (G.vertices + 1) (i.val * G.vertices) v.val, clauseBits_bit, graphWord_bit]
  apply Bool.eq_iff_iff.mpr
  simp [move, Fin.val_inj, and_assoc]

def program : DFS.Program where
  initial := initial
  width := fun n => n
  legal := fun _ j _ bits => Test.input bits j
  child := removeCode

theorem compiled (G : Graph) : DFS.Compiled program (graphWord G) (game G) where
  header := (graphWord_header G).1
  init := by
    change initial.eval (args (graphWord G) []) = [false,false] ++ rawFrame G.vertices G.vertices
      (clauseBits (Finset.univ : Finset (Fin G.vertices)))
    rw [initial_eval, if_pos (graphWord_header G).2.2, (graphWord_header G).1]
    simp [clauseBits]
  bounded := by
    intro S
    change Finset (Fin G.vertices) at S
    change (clauseBits (n := G.vertices) S).length ≤ 2 * G.vertices
    rw [clauseBits_length]
    omega
  width := by
    intro I N a h S
    change Finset (Fin G.vertices) at S
    change N.value a = (clauseBits (n := G.vertices) S).length
    rw [h,clauseBits_length]
  legal := by
    intro I N J src bits a S i rest _ hj _ hb
    change Finset (Fin G.vertices) at S
    change bit (a bits) (J.value a) = true ↔ i ∈ (S : Finset (Fin G.vertices))
    change a bits = clauseBits (n := G.vertices) S ++ rest at hb
    rw [hj,hb,clauseBits_bit,decide_eq_true_eq]
  child := by
    intro I N J src bits a S i rest hn hj hs hb _
    exact remove_correct N J src bits a G S i rest hn hj hs hb

theorem invalid (w : Word) (hw : ¬ ∃ G, graphWord G = w) :
    program.initial.eval (args w []) = [true,false] := by
  have hh : ¬ ValidGraphHeader w := by
    intro h
    obtain ⟨G,hp⟩ := parseGraph_of_header w h
    exact hw ⟨G,parseGraph_sound hp⟩
  change initial.eval _ = _
  rw [initial_eval, if_neg hh]

/--
---
conclusion: Lax366914.Completeness.membership
---
Check the graph encoding, then evaluate the normal-play recursion
by depth-first search. Each saved board uses one bit per vertex.
There are at most n + 1 frames, each with two unary counters
bounded by n. The machine rejects malformed words.
-/
theorem membership : Lax366914.Completeness.allWins ∈ PSPACE := by
  have h := DFS.membership Graph.vertices graphWord game program compiled invalid
  simpa only [Lax366914.Completeness.allWins, winner] using h

end Lax366914Proofs.NKMember
