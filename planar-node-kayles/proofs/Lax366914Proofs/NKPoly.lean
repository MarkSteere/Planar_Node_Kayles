import Lax366914.Reduction
import Lax366914Proofs.NKPolyPrint
import Lax366914Proofs.NKPolyLive
import Lax366914Proofs.NKPolyEdges
import Lax783278Proofs.CodeComputer

/-! Compile the actual graph transformation on promised inputs. Unused
slots are omitted from both axes of the emitted adjacency matrix. -/

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

noncomputable def directedT (R : Read I) (p q : EV I) : Test I :=
  (liveT R p).and ((liveT R q).and (linkT R p q))

noncomputable def edgeT (R : Read I) (p q : EV I) : Test I :=
  (eqV p q).not.and ((directedT R p q).or (directedT R q p))

theorem edgeT_ok {R : Read I} (h : Good R a G) {e : Arc G} (he : First G e)
    {p q : EV I} {x y : Vertex G} (hp : repV a G p x) (hq : repV a G q y) :
    (edgeT R p q).value a = true ↔ (network G (color G) e).Adj x y := by
  rw [edgeT, andT, notT, eqV_ok hp hq, orT, directedT, directedT,
    andT, andT, andT, andT, liveT_ok h hp, liveT_ok h hq, linkT_ok h he hp hq,
    linkT_ok h he hq hp]
  rfl

noncomputable def program : Code Unit :=
  printCode vertD (fun R v => liveT R v) (fun R v w => edgeT R v w)

theorem program_ok : Reduction.Implements (fun w => program.eval (fun _ => w)) := by
  intro G hG
  obtain ⟨e,he⟩ := first_exists hG
  let _ : Fintype (vertD.T G) := inferInstanceAs (Fintype (Vertex G))
  obtain ⟨H,hout,hiso⟩ := printCode_correct vertD (fun R v => liveT R v)
      (fun R v w => edgeT R v w) G (network G (color G) e) (live G (color G)) hG
      (by
        intro I R a h p x hp
        have hm (x : Vertex G) : x ∈ live G (color G) ↔ inUse G (color G) x :=
          Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
        exact (liveT_ok h (vert_ok hp)).trans (hm x).symm)
      (by
        intro I R a h p x q y hp hq
        exact edgeT_ok h he (vert_ok hp) (vert_ok hq))
  exact ⟨color G,e,H,color_valid G hG,he.1,hout,hiso⟩

/--
---
conclusion: Lax366914.Reduction.polynomialReduction
---
A bounded streaming program computes the two color classes and selects
the least start exit. It uses nested loops to count path weights, correct
the charges, and emit the active vertex set and its adjacency matrix.
The streaming compiler provides the polynomial-time Turing machine.
-/
theorem polynomialReduction : ∃ f : Word → Word,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Reduction.Implements f :=
  ⟨_,Lax783278Proofs.MachineCode.code_polynomial_time program,program_ok⟩

end Lax366914Proofs.NKPoly
