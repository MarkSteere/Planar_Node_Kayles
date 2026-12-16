import Lax366914Proofs.NKPolyCount
import Lax366914Proofs.NKPolyBase
import Lax366914Proofs.NKPolyColor

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def labelN (u : Test I) : Number I := Number.choose u (.constant 8) (.constant 4)

theorem labelN_ok (u : Test I) : (labelN u).value a = label (u.value a) := rfl

def weightN (R : Read I) : EP I → Number I
  | .inl (e,_) => labelN (colorCode R.i R.n e.2)
  | .inr (.inl v) => labelN (colorCode R.i R.n v).not
  | .inr (.inr (.inl (_,t))) => .constant (label t)
  | .inr (.inr (.inr t)) => .constant (label t)

theorem weightN_ok (h : Good R a G) {p : EP I} {x : Path G} (hp : repP a G p x) :
    (weightN R p).value a = weight G (color G) x := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;>
    simp only [repP] at hp <;> try contradiction
  · rw [weightN, labelN_ok, colorCode_correct _ _ _ _ _ h.valid _ h.word h.size hp.1.2, weight]
  · rw [weightN, labelN_ok, weight]
    change label (!(colorCode R.i R.n v).value a) = _
    rw [colorCode_correct _ _ _ _ _ h.valid _ h.word h.size hp]
  · rw [hp.2]; rfl
  · rw [hp]; rfl

noncomputable def countN (R : Read I) (U : Selector I) (w : ℕ) : Number I :=
  tally R (fun r p => (U r p).and (Test.eq (weightN (R.lift r) p) (.constant w)))

theorem countN_ok (h : Good R a G) {U : Selector I} {S : Path G → Prop}
    (hu : Matches a G U S) (w : ℕ) :
    (countN R U w).value a =
    (((Finset.univ.filter S).filter fun i => weight G (color G) i = w)).card := by
  rw [Finset.filter_filter]
  unfold countN
  have hh := tally_ok h (U := fun r p => (U r p).and
    (Test.eq (weightN (R.lift r) p) (.constant w)))
    (S := fun i => S i ∧ weight G (color G) i = w) (by
      intro J r b hr p i hp
      rw [andT, hu r b hr p i hp, eqT, weightN_ok (h.lift r hr) hp]
      rfl)
  rw [hh]
  apply congrArg Finset.card
  ext i
  simp

noncomputable def totalN (R : Read I) (U : Selector I) : Number I :=
  (Number.mul (.constant 4) ((countN R U 4).mod (.constant 2))).add
    (Number.mul (.constant 8) ((countN R U 8).mod (.constant 2)))

theorem totalN_ok (h : Good R a G) {U : Selector I} {S : Path G → Prop}
    (hu : Matches a G U S) :
    (totalN R U).value a = total G (color G) (Finset.univ.filter S) := by
  change 4 * ((countN R U 4).value a % 2) + 8 * ((countN R U 8).value a % 2) = _
  rw [countN_ok h hu, countN_ok h hu]
  rfl

end Lax366914Proofs.NKPoly
