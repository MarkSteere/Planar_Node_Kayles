import Lax366914.Completeness

namespace Lax366914Proofs.FinalImplication
open Lax366914 Lax434930.PolynomialTime

/--
---
conclusion: Lax366914.Completeness.theorem1
---
Membership for the game on all graph encodings supplies the first clause.
The range guarantee in restricted hardness supplies the second clause.
-/
theorem theorem1 :
    (Completeness.allWins ∈ Lax434930.PolynomialSpace.PSPACE) ∧
    (∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
      ∃ f, Reduction.Reduces A f) :=
  ⟨Completeness.membership, Reduction.restrictedHardness⟩

end Lax366914Proofs.FinalImplication
