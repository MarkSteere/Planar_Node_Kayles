import Lax366914Proofs.DFSTrace
import Lax783278Proofs.InputCapture

/-!
The machine adapter below generalizes the readout method in
Édouard Bonnet and gpt-6-astra, *Arc Kayles is PSPACE-complete*,
Lax 783278, proofs/Lax783278Proofs/Membership.lean,
commit 69f52e4edbc03ab31c63f2252c11b8edafb0b338, Apache 2.0.
The input to the adapter is a proof about a generic bounded trace.
The loop and the input capture operation are imported directly.
-/

namespace Lax366914Proofs.DFS

open Lax434930.PolynomialTime Lax434930.PolynomialSpace
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.CodeStepper
open Polynomial

noncomputable section

private def read (q : Register) (b : Option Bool) : Register := ((q.1.1,b),none)

private def run (c : Code Bool) : Command (Keys c) Bool Register :=
  .seq (capture c)
    (.seq (.assign (fun q => read q (some true)))
      (.seq (machineLoop c)
        (.seq (.pop (fun _ => .input true) read) (.pop (fun _ => .input true) read))))

private def work (c : Code Bool) : Polynomial ℕ :=
  C 4 * (flagCode c).emitter.bound.comp stateBound + C 3 * stateBound + C 6

private theorem cost (c : Code Bool) (n : ℕ) :
    (work c).eval n = spaceBound c (stateBound.eval n) := by
  simp [work, spaceBound, eval_comp]

private theorem compute (c : Code Bool) (w : Word) (b : Bool)
    (h : Relation.ReflTransGen (Transition c w (stateBound.eval w.length)) [] [true,b]) :
    ∃ e, Exec w ((work c).eval w.length) (run c) ⟨(((),none),none),0,fun _ => []⟩ e ∧
      e.state.1.2.getD false = b := by
  rw [cost]
  let size := stateBound.eval w.length
  have hb : 2 * w.length + 2 ≤ size := stateBound_input w.length
  have h₁ := capture_input c w (spaceBound c size) (by unfold spaceBound; omega)
  let before := ProgramSpace.encode (configuration c w [] none) (w.length + 1)
  have h₂ := Exec.assign before (fun q => read q (some true)) h₁.good.2
  have h₃ := loop_space c w size (w.length + 1) (by omega) (le_refl _) h
    (by simp [running]) (by simp; omega)
  let after := ProgramSpace.encode (configuration c w [true,b] (some false)) (w.length + 1)
  have h₄ := Exec.pop after (fun _ : Register => Key.input true) read h₃.good.2
  have h₅ := Exec.pop (popped after (.input true) read) (fun _ : Register => Key.input true)
    read h₄.good.2
  refine ⟨_,.seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ h₅))),?_⟩
  simp [after, popped, read, ProgramSpace.encode, configuration, store, args]

theorem membership {I : Type} (n : I → ℕ) (word : I → Word) (g : ∀ i, Game (n i))
    (p : Program) (ok : ∀ i, Compiled p (word i) (g i))
    (bad : ∀ w, (¬ ∃ i, word i = w) → p.initial.eval (args w []) = [true, false]) :
    {w | ∃ i, word i = w ∧ (g i).wins (n i) (g i).start} ∈ PSPACE := by
  refine ⟨work (driver p), ?_⟩
  refine dspace_of_execution (run (driver p)) (((),none),none) (fun q => q.1.2.getD false)
    (work (driver p)).eval (fun l => ?_) _ ?_
  · rw [cost]
    unfold spaceBound
    omega
  · intro w
    obtain ⟨b,trace,hw⟩ := decides n word g p ok bad w
    obtain ⟨e,he,answer⟩ := compute _ w b trace
    exact ⟨e, he, (congrArg (· = true) answer).to_iff.trans hw⟩

end

end Lax366914Proofs.DFS
