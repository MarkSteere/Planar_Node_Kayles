import Lax366914Proofs.NKPolyTotal

/-! The tests for the two corrections and for the active vertex set. -/

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def forArc (R : Read I) (x : EA I) : Selector I :=
  fun r p => (basicT (R.lift r) p).and
    (attachedT p (some (x.1.rename r,x.2.rename r)))

theorem forArc_ok (h : Good R a G) {x : EA I} {e : Arc G} (hx : repA a G x e) :
    Matches a G (forArc R x) (fun i => basic G i ∧ attached G i (some e)) := by
  intro J r b hr p i hp
  have he : repO b G (some (x.1.rename r,x.2.rename r)) (some e) :=
    ⟨(rn _ _ hr).trans hx.1,(rn _ _ hr).trans hx.2⟩
  change ((basicT (R.lift r) p).and (attachedT p (some (x.1.rename r,x.2.rename r)))).value b = true ↔ _
  rw [andT, basicT_ok (h.lift r hr) hp, attachedT_ok hp he]

def desiredN (R : Read I) (x : EA I) : Number I :=
  Number.choose (startCode R.i R.n x.1) (.constant 0) (labelN (colorCode R.i R.n x.1))

theorem desiredN_ok (h : Good R a G) {x : EA I} {e : Arc G} (hx : repA a G x e) :
    (desiredN R x).value a = desired G (color G) e := by
  change (if (startCode R.i R.n x.1).value a then 0 else
    (labelN (colorCode R.i R.n x.1)).value a) = _
  simp only [startCode_correct _ _ _ _ _ _ h.word h.size hx.1, labelN_ok,
    colorCode_correct _ _ _ _ _ h.valid _ h.word h.size hx.1,desired]

noncomputable def correctT (R : Read I) (x : EA I) (t : Bool) : Test I :=
  xorT (bitT (totalN R (forArc R x)) t) (bitT (desiredN R x) t)

private theorem same_filter (G : Input) (A B : Finset (Path G)) (d j : ℕ)
    (h : ∀ i, i ∈ A ↔ i ∈ B) :
    (total G (color G) A ^^^ d).testBit j = true ↔
      (total G (color G) B ^^^ d).testBit j = true := by
  rw [Finset.ext h]

theorem correctT_ok (h : Good R a G) {x : EA I} {e : Arc G} (hx : repA a G x e) (t : Bool) :
    (correctT R x t).value a = true ↔ hasBit (correction G (color G) e) t := by
  rw [correctT, xorT_ok, bitT_ok, bitT_ok, totalN_ok h (forArc_ok h hx), desiredN_ok h hx,
    hasBit, correction, ← Nat.testBit_xor]
  apply same_filter
  intro i
  simp

noncomputable def beforeT (R : Read I) : EP I → Test I
  | .inr (.inr (.inl (x,t))) => (isArc R x).and (correctT R x t)
  | p => basicT R p

theorem beforeT_ok (h : Good R a G) {p : EP I} {x : Path G} (hp : repP a G p x) :
    (beforeT R p).value a = true ↔ beforeBalance G (color G) x := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;>
    first | exact basicT_ok h hp | skip
  all_goals simp only [repP] at hp <;> try contradiction
  rw [beforeT,beforeBalance,andT,isArc_ok h hp.1,correctT_ok h hp.1,hp.2]

noncomputable def imbalanceN (R : Read I) : Number I :=
  totalN R fun r p => beforeT (R.lift r) p

theorem imbalanceN_ok (h : Good R a G) :
    (imbalanceN R).value a = imbalance G (color G) := by
  unfold imbalanceN imbalance
  refine totalN_ok h (U := fun r p => beforeT (R.lift r) p) (S := beforeBalance G (color G)) ?_
  intro J r b hr p i hp
  exact beforeT_ok (h.lift r hr) hp

noncomputable def presentT (R : Read I) : EP I → Test I
  | .inr (.inr (.inr t)) => bitT (imbalanceN R) t
  | p => beforeT R p

theorem presentT_ok (h : Good R a G) {p : EP I} {x : Path G} (hp : repP a G p x) :
    (presentT R p).value a = true ↔ present G (color G) x := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;>
    first | exact beforeT_ok h hp | skip
  all_goals simp only [repP] at hp <;> try contradiction
  rw [presentT, present, bitT_ok, imbalanceN_ok h, hp, hasBit]

def lengthN (w : Number I) : Number I :=
  Number.choose (Test.eq w (.constant 4)) (.constant 13) (.constant 68)

theorem lengthN_ok (w : Number I) : (lengthN w).value a = lengthOf (w.value a) := by
  change (if (Test.eq w (.constant 4)).value a then 13 else 68) = _
  simp only [eqT, Number.constant, lengthOf]

noncomputable def liveT (R : Read I) : EV I → Test I
  | .inl (some e) => isArc R e
  | .inl none => (Test.eq (imbalanceN R) (.constant 0)).not
  | .inr (p,k) => (presentT R p).and (Test.lt (.constant k.val) (lengthN (weightN R p)))

theorem liveT_ok (h : Good R a G) {p : EV I} {x : Vertex G} (hp : repV a G p x) :
    (liveT R p).value a = true ↔ inUse G (color G) x := by
  rcases p with (_|e)|⟨p,k⟩ <;> rcases x with (_|i)|⟨x,l⟩ <;>
    simp only [repV,repO] at hp <;> try contradiction
  · rw [liveT, inUse, notT, eqT, imbalanceN_ok h]
    rfl
  · exact isArc_ok h hp
  · rw [liveT, inUse, andT, presentT_ok h hp.1, ltT, lengthN_ok, weightN_ok h hp.1, hp.2]
    rfl

end Lax366914Proofs.NKPoly
