import Lax512824Proofs.GeoRoles.Drawing
import Lax783278Proofs.ByskovPolynomial

/- The source side is kept outside the checkpoint package.
The interface check uses the existing predicate on arbitrary binary words. -/
namespace Lax512824Proofs.GeoRoles

open Lax783278Proofs Byskov

theorem parse_domain (w : List Bool) :
    (GeoRoles.parse w).isSome = true ↔ signedHeader w := by
  unfold GeoRoles.parse
  simp [signedHeader, ValidHeader, inputMatrix, inputClauses, afterVars,
    inputVars, and_assoc]

end Lax512824Proofs.GeoRoles
