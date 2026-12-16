import Lax366914Proofs.DFSCode
import Lax783278Proofs.DriverTrace

/-! Initialize the search and check the answer on every input word.
The shared cubic bound from Lax 783278 dominates the quadratic encoded
stack size. Malformed words return false in the first step. -/
namespace Lax366914Proofs.DFS

open Lax434930.PolynomialTime
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.CodeStepper

variable {p : Program} {w : Word} {n : ℕ} {g : Game n}

private theorem start_trace (h : Compiled p w g) :
    ∃ b : Bool, Trace (fun s => (driver p).eval (args w s)) (stateBound.eval w.length) [] [true,b] ∧
      (b = true ↔ g.wins n g.start) := by
  have hn : n ≤ w.length := by
    rw [← h.header]
    exact (List.takeWhile_prefix (l := w) id).length_le
  have hb : 2 + ([] : Word).length + (n+1) * (4*n+2) ≤ stateBound.eval w.length := by
    rw [stateBound_eval, List.length_nil]
    have hp := Nat.pow_le_pow_left hn 3
    nlinarith [Nat.pow_le_pow_left hn 2, Nat.zero_le (n^3)]
  have e : Executes (fun s => (driver p).eval (args w s)) g := ⟨h.bounded,step_frame h⟩
  obtain ⟨b,ht,hw⟩ := evaluate e _ n n g.start [] (le_refl _) (le_refl _) hb
  rw [full] at hw
  refine ⟨b, Relation.ReflTransGen.head ?_ ht, hw⟩
  refine ⟨by decide,?_,by simp,?_⟩
  · change (driver p).eval (args w []) = _
    rw [driver_start,stack,List.append_nil]
    exact h.init
  · have hf := frame_bound e n n g.start [] (le_refl _) (le_refl _)
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [Nat.succ_mul] at hb
    omega

theorem decides {I : Type} (n : I → ℕ) (word : I → Word) (g : ∀ i, Game (n i))
    (p : Program) (ok : ∀ i, Compiled p (word i) (g i))
    (bad : ∀ w, (¬ ∃ i, word i = w) → p.initial.eval (args w []) = [true, false])
    (w : Word) :
    ∃ b : Bool, Trace (fun s => (driver p).eval (args w s)) (stateBound.eval w.length) [] [true,b] ∧
      (b = true ↔ ∃ i, word i = w ∧ (g i).wins (n i) (g i).start) := by
  by_cases hp : ∃ i, word i = w
  · obtain ⟨i,rfl⟩ := hp
    obtain ⟨b,ht,hw⟩ := start_trace (ok i)
    refine ⟨b,ht,fun h => ⟨i,rfl,hw.mp h⟩,?_⟩
    rintro ⟨j,hj,hwin⟩
    obtain ⟨d,hd,hdw⟩ := start_trace (ok j)
    rw [hj] at hd
    exact (answer_unique ht hd).trans (hdw.mpr hwin)
  · refine ⟨false, Relation.ReflTransGen.single ?_,?_⟩
    · have he := stateBound_input w.length
      exact ⟨by decide, (driver_start p w).trans (bad w hp), by simp, by simp; omega⟩
    · exact iff_of_false Bool.false_ne_true (fun ⟨i,hi,_⟩ => hp ⟨i,hi⟩)

end Lax366914Proofs.DFS
