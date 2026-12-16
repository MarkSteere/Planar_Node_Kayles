import Lax366914Proofs.NKPolyEnum
import Lax366914Proofs.NKPolyRep
import Lax434930Proofs.InclusionAux.TimeHelpers.OutputDivision
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card

/-! Enumerate the tagged path set, retaining a token for each selected path
of a given weight. Counting these tokens modulo two implements the two
coordinates of the charge without traversing the game tree. -/

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def arcD := points.prod points

noncomputable def pathD : Domain :=
  (arcD.prod arcD).sum (points.sum ((arcD.prod (finite Bool)).sum (finite Bool)))

noncomputable def vertD : Domain :=
  arcD.opt.sum (pathD.prod (finite (Fin 68)))

theorem path_ok {p : EP I} {x : Path G} (hp : pathD.ok a G p x) : repP a G p x := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;> exact hp

theorem vert_ok {p : EV I} {x : Vertex G} (hp : vertD.ok a G p x) : repV a G p x := by
  rcases p with (_|e)|⟨p,k⟩ <;> rcases x with (_|i)|⟨x,l⟩
  all_goals first | exact hp | exact ⟨path_ok hp.1,hp.2⟩

def codeLength (p : Code I) : Number I where
  value a := (p.eval a).length
  code := .bind p (.length none)
  correct _ := rfl

abbrev Selector (I : Type) := ∀ {J : Type}, (I → J) → EP J → Test J

def Matches (a : I → Word) (G : Input) (U : Selector I) (S : Path G → Prop) : Prop :=
  ∀ {J : Type} (r : I → J) (b : J → Word), (∀ i, b (r i) = a i) →
    ∀ p x, repP b G p x → ((U r p).value b = true ↔ S x)

noncomputable def tally (R : Read I) (U : Selector I) : Number I :=
  codeLength (pathD.loop R.n fun r p =>
    Code.when (U r p) (.literal [true]) (.literal []))

private theorem count_list {A : Type} (l : List A) (p : A → Prop) [DecidablePred p] :
    (l.flatMap (fun x => if p x then [true] else [])).length =
      (l.filter (fun x => decide (p x))).length := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

private theorem count_univ {A : Type} [Fintype A] (l : List A) (hd : l.Nodup)
    (hm : ∀ u, u ∈ l) (p : A → Prop) [DecidablePred p] :
    (l.flatMap (fun x => if p x then [true] else [])).length =
      (Finset.univ.filter p).card := by
  rw [count_list]
  have eq : (l.filter (fun x => decide (p x))).toFinset = Finset.univ.filter p := by
    ext u
    simp [hm]
  rw [← eq, List.toFinset_card_of_nodup (hd.filter _)]

theorem tally_ok (h : Good R a G) {U : Selector I} {S : Path G → Prop}
    (hu : Matches a G U S) : (tally R U).value a = (Finset.univ.filter S).card := by
  have hb := pathD.run R.n (fun r p =>
      Code.when (U r p) (.literal [true]) (.literal [])) a G
      (fun x => if S x then [true] else []) h.size (by
    intro J r b hr p x hp
    simp only [Code.eval_when, hu r b hr p x (path_ok hp), Code.eval])
  exact (congrArg List.length hb).trans
    (count_univ (A := Path G) _ (pathD.nodup G) (pathD.mem G) S)

def bitT (n : Number I) (t : Bool) : Test I :=
  Test.eq ((n.div (.constant (2 ^ (if t then 3 else 2 : ℕ)))).mod (.constant 2)) (.constant 1)

theorem bitT_ok (n : Number I) (t : Bool) :
    (bitT n t).value a = (n.value a).testBit (if t then 3 else 2) := by
  rw [bitT, Test.eq_value, Nat.testBit_eq_decide_div_mod_eq]
  rfl

def xorT (t u : Test I) : Test I := (t.and u.not).or (t.not.and u)

theorem xorT_ok (t u : Test I) :
    (xorT t u).value a = (t.value a ^^ u.value a) := by
  simp only [xorT, Test.or, Test.and, Test.not]
  cases t.value a <;> cases u.value a <;> rfl

end Lax366914Proofs.NKPoly
