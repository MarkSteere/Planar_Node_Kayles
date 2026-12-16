import Lax366914Proofs.NKPolyScan
import Lax366914Proofs.NKPolyInput

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def isArc (R : Read I) (x : EA I) := arcCode R.i R.n x.1 x.2

theorem isArc_ok (h : Good R a G) {x : EA I} {e : Arc G} (hx : repA a G x e) :
    (isArc R x).value a = true ↔ G.arc e.1 e.2 :=
  arcCode_correct _ _ _ _ _ _ _ _ h.word h.size hx.1 hx.2

def hasIncoming (R : Read I) (v : Number I) : Test I :=
  testFin R fun u => isArc (R.lift some) (u,v.rename some)

def hasOutgoing (R : Read I) (v : Number I) : Test I :=
  testFin R fun u => isArc (R.lift some) (v.rename some,u)

theorem hasIncoming_ok (h : Good R a G) {v : Number I} {x : Fin G.n} (hv : v.value a = x.val) :
    (hasIncoming R v).value a = true ↔ ∃ u, G.arc u x := by
  apply testFin_ok h _ (fun u => G.arc u x)
  intro u b w hb hw
  exact isArc_ok (h.lift some hb) (e := (u,x)) ⟨hw,(rn v some hb).trans hv⟩

theorem hasOutgoing_ok (h : Good R a G) {v : Number I} {x : Fin G.n} (hv : v.value a = x.val) :
    (hasOutgoing R v).value a = true ↔ ∃ u, G.arc x u := by
  apply testFin_ok h _ (fun u => G.arc x u)
  intro u b w hb hw
  exact isArc_ok (h.lift some hb) (e := (x,u)) ⟨(rn v some hb).trans hv,hw⟩

def basicT (R : Read I) : EP I → Test I
  | .inl (e,f) => (isArc R e).and ((isArc R f).and (Test.eq e.2 f.1))
  | .inr (.inl v) => (hasIncoming R v).and (hasOutgoing R v)
  | _ => .constant false

theorem basicT_ok (h : Good R a G) {p : EP I} {x : Path G} (hp : repP a G p x) :
    (basicT R p).value a = true ↔ basic G x := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;>
    simp only [repP] at hp <;> try contradiction
  · rw [basicT, basic, andT, andT, isArc_ok h hp.1, isArc_ok h hp.2, eqT, hp.1.2, hp.2.1, Fin.ext_iff]
  · rw [basicT, basic, andT, hasIncoming_ok h hp, hasOutgoing_ok h hp]
  all_goals simp [basicT, Test.constant, basic]

def attachedT : EP I → Option (EA I) → Test I
  | .inl (e,f), some x => (eqA x e).or (eqA x f)
  | .inr (.inl v), some x => Test.eq x.1 v
  | .inr (.inr (.inl (e,_))), some x => eqA x e
  | .inr (.inr (.inr _)), none => .constant true
  | _, _ => .constant false

theorem attachedT_ok {p : EP I} {x : Path G} {v : Option (EA I)} {u : Option (Arc G)}
    (hp : repP a G p x) (hv : repO a G v u) :
    (attachedT p v).value a = true ↔ attached G x u := by
  rcases v with _|v <;> rcases u with _|u <;> simp only [repO] at hv <;> try contradiction
  · rcases p with ⟨e,f⟩|k|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|l|⟨i,s⟩|s <;>
      simp only [repP] at hp <;> try contradiction
    all_goals simp [attachedT, Test.constant, attached]
  · rcases p with ⟨e,f⟩|k|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|l|⟨i,s⟩|s <;>
      simp only [repP] at hp <;> try contradiction
    · rw [attachedT, attached, orT, eqA_ok hv hp.1, eqA_ok hv hp.2]
    · rw [attachedT, attached, eqT, hv.1, hp, Fin.ext_iff]
    · exact eqA_ok hv hp.1
    · simp [attachedT, attached, Test.constant]

def leastExit (R : Read I) (x : EA I) : Test I :=
  (startCode R.i R.n x.1).and ((isArc R x).and
    (testFin R fun w => (isArc (R.lift some) (x.1.rename some,w)).and
      (Test.lt w (x.2.rename some))).not)

theorem leastExit_ok (h : Good R a G) {e : Arc G} (he : First G e) {x : EA I} {f : Arc G}
    (hx : repA a G x f) : (leastExit R x).value a = true ↔ f = e := by
  have lt : (testFin R fun w => (isArc (R.lift some) (x.1.rename some,w)).and
      (Test.lt w (x.2.rename some))).value a = true ↔
      ∃ u : Fin G.n, G.arc f.1 u ∧ u.val < f.2.val := by
    apply testFin_ok h _ (fun u => G.arc f.1 u ∧ u.val < f.2.val)
    intro u b w hb hw
    rw [andT,ltT,hw,rn _ _ hb,hx.2]
    exact and_congr (isArc_ok (h.lift some hb) (e := (f.1,u)) ⟨(rn _ _ hb).trans hx.1,hw⟩) Iff.rfl
  rw [leastExit, andT, startCode_correct _ _ _ _ _ _ h.word h.size hx.1, andT, isArc_ok h hx,
    notT, lt]
  constructor
  · rintro ⟨hf,hx,hm⟩
    have hu : e.2.val ≤ f.2.val := he.2 _ (hf ▸ hx)
    have hle : f.2.val ≤ e.2.val := Nat.le_of_not_gt fun hlt =>
      hm ⟨e.2, by rw [hf, ← he.1.2]; exact he.1.1,hlt⟩
    exact Prod.ext (hf.trans he.1.2.symm) (Fin.ext (le_antisymm hle hu))
  · rintro rfl
    refine ⟨he.1.2,he.1.1,?_⟩
    rintro ⟨u,hu,hl⟩
    exact Nat.not_lt_of_le (he.2 _ (he.1.2 ▸ hu)) hl

end Lax366914Proofs.NKPoly
