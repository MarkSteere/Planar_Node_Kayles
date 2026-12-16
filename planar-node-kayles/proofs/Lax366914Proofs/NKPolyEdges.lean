import Lax366914Proofs.NKPolyBase

/-! Equality and the directed link test for two symbolic vertex slots. -/

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def linkT (R : Read I) : EV I → EV I → Test I
  | .inl (some e), .inl (some f) => (Test.eq e.1 f.1).or (Test.eq e.2 f.2)
  | .inl none, .inl (some e) => leastExit R e
  | .inr (p,_), .inl t => attachedT p t
  | .inr (p,k), .inr (q,l) => (eqP p q).and (.constant (decide (k.val+1 = l.val)))
  | _,_ => .constant false

theorem linkT_ok (h : Good R a G) {e : Arc G} (he : First G e)
    {p q : EV I} {x y : Vertex G} (hp : repV a G p x) (hq : repV a G q y) :
    (linkT R p q).value a = true ↔ link G e x y := by
  rcases p with (_|i)|⟨p,k⟩ <;> rcases x with (_|j)|⟨x,l⟩ <;>
    simp only [repV,repO] at hp <;> try contradiction
  all_goals
    rcases q with (_|m)|⟨q,r⟩ <;> rcases y with (_|z)|⟨y,s⟩ <;>
      simp only [repV,repO] at hq <;> try contradiction
  all_goals simp [linkT, link, Test.constant, andT, orT, eqT]
  · exact leastExit_ok h he hq
  · rw [hp.1,hp.2,hq.1,hq.2,Fin.ext_iff,Fin.ext_iff]
  · exact attachedT_ok hp.1 (v := none) (u := none) hq
  · exact attachedT_ok hp.1 (v := some m) (u := some z) hq
  · rw [eqP_ok hp.1 hq.1,hp.2,hq.2]

end Lax366914Proofs.NKPoly
