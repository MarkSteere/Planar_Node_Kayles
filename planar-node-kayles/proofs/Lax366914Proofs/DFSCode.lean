import Lax366914Proofs.DFSDefs
import Lax783278Proofs.CodeStepper

/-! The command consumes a word containing the saved boards. A frame has
two unary counters (rounds and remaining choices) and a fixed-width board.
The two bits in front specify search or return, and the child's answer. -/
namespace Lax366914Proofs.DFS

open Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.CodeStepper
open Lax783278Proofs.MachineCode

def body {I : Type} (p : Program) (N K T : Number I) (src state frames bits : I) : Code I :=
  let J := T.sub (.constant 1)
  let size := p.width N
  let suffix := dropCode bits size
  let parent := Code.append (frameCode K J (boundedTakeCode size bits)) suffix
  Code.when (Test.input state (.constant 0))
    (Code.when (Test.input state (.constant 1))
      (.append (.literal [false, false]) (.source frames))
      (.append (.literal [true, true]) suffix))
    (Code.when ((Test.eq K (.constant 0)).or (Test.eq T (.constant 0)))
      (.append (.literal [true, false]) suffix)
      (Code.when (p.legal N J src bits)
        (.append (.literal [false, false])
          (.append (frameCode (K.sub (.constant 1)) N (p.child N J src bits)) parent))
        (.append (.literal [false, false]) parent)))

def driver (p : Program) : Code Bool :=
  Code.when (Test.eq (.length true) (.constant 0)) p.initial <|
    withFrame (body p (leadingOnes (stepInput false)) (.length stepFuel) (.length stepCount)
      (stepInput false) (stepInput true) stepFrames none)

theorem driver_start (p : Program) (w : Word) :
    (driver p).eval (args w []) = p.initial.eval (args w []) := by
  rw [driver, Code.eval_when]
  simp [Test.eq_value, Number.length, Number.constant, args]

private theorem unpack (C : Code StepContext) (w : Word) (m b : Bool)
    (k j : ℕ) (board rest : Word) :
    ∃ a : StepContext → Word,
      (withFrame C).eval (args w ([m,b] ++ stack k j board rest)) = C.eval a ∧
      a (stepInput false) = w ∧ a (stepInput true) = [m,b] ++ stack k j board rest ∧
      a stepFrames = stack k j board rest ∧ a none = board ++ rest ∧
      (a stepFuel).length = k ∧ (a stepCount).length = j := by
  simp only [withFrame, eval_bind, dropCode_eval, Number.correct, leadingOnes_value,
    Number.add, Number.length, Number.constant, extend, Option.elim_none, Option.elim_some,
    List.length_replicate]
  refine ⟨_,rfl,?_⟩
  simp only [extend, args, stepFrames, stepFuel, stepCount, stepInput, Option.elim_none, Option.elim_some,
    Bool.false_eq_true, ↓reduceIte, stack, List.append_assoc,
    List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    takeWhile_unary_prefix, List.length_replicate, drop_unary, and_self]

private theorem eval_source {I : Type} (a : I → Word) (i : I) :
    (Code.source i).eval a = a i := rfl

private theorem eval_literal {I : Type} (a : I → Word) (w : Word) :
    (Code.literal w).eval a = w := rfl

private theorem eval_body {I : Type} (p : Program) (N K T : Number I)
    (src state frames bits : I) (a : I → Word) :
    (body p N K T src state frames bits).eval a =
    let J := T.sub (.constant 1)
    let size := (p.width N).value a
    let suffix := (a bits).drop size
    let parent := stack (K.value a) (T.value a - 1) ((a bits).take size) suffix
    if bit (a state) 0 then
      if bit (a state) 1 then [false,false] ++ a frames else [true,true] ++ suffix
    else if K.value a = 0 ∨ T.value a = 0 then [true,false] ++ suffix
    else if (p.legal N J src bits).value a then
      [false,false] ++ stack (K.value a - 1) (N.value a) ((p.child N J src bits).eval a) parent
    else [false,false] ++ parent := by
  simp only [body, Code.eval_when, eval_append, frameCode_eval, boundedTakeCode_eval,
    dropCode_eval, eval_source, eval_literal, Test.input, Test.or, Test.eq_value,
    Number.constant, Number.sub, Bool.or_eq_true, decide_eq_true_eq, bit, stack, rawFrame]
  rfl

variable {p : Program} {w : Word} {n : ℕ} {g : Game n}

theorem step_frame (h : Compiled p w g) (m b : Bool) (k j : ℕ) (x : g.Pos) (rest : Word) :
    ∃ (l : Bool) (y : Word),
      (∀ i : Fin n, j - 1 = i.val →
        (l = true ↔ g.allow x i) ∧ (g.allow x i → y = g.board (g.play x i))) ∧
      (driver p).eval (args w ([m,b] ++ stack k j (g.board x) rest)) =
        (let parent := stack k (j - 1) (g.board x) rest
         if m then
           if b then [false,false] ++ stack k j (g.board x) rest else [true,true] ++ rest
         else if k = 0 ∨ j = 0 then [true,false] ++ rest
         else if l then [false,false] ++ stack (k - 1) n y parent
         else [false,false] ++ parent) := by
  let N : Number StepContext := leadingOnes (stepInput false)
  let K : Number StepContext := .length stepFuel
  let T : Number StepContext := .length stepCount
  let J := T.sub (.constant 1)
  obtain ⟨a, ha, hw, hs, hf, hb, hk, ht⟩ :=
    unpack (body p N K T (stepInput false) (stepInput true) stepFrames none) w m b k j (g.board x) rest
  have hn : N.value a = n := by
    rw [show N = leadingOnes (stepInput false) from rfl, leadingOnes_value, hw]
    exact h.header
  have hk' : K.value a = k := hk
  have ht' : T.value a = j := ht
  refine ⟨(p.legal N J (stepInput false) none).value a,
    (p.child N J (stepInput false) none).eval a, ?_, ?_⟩
  · intro i hi
    have he : J.value a = i.val := by
      change T.value a - 1 = i.val
      rw [ht', hi]
    exact ⟨h.legal N J _ _ a x i rest hn he hw hb, h.child N J _ _ a x i rest hn he hw hb⟩
  · have kne : (Test.eq (.length true) (.constant 0)).value
        (args w ([m,b] ++ stack k j (g.board x) rest)) = false := by
      simp [Test.eq_value, Number.length, Number.constant, args]
    rw [driver, Code.eval_when, kne, if_neg (by decide : ¬false = true)]
    rw [ha, eval_body]
    simp only [hs, hf, hb, hk', ht', hn, h.width N a hn x, List.drop_left, List.take_left]
    rfl

end Lax366914Proofs.DFS
