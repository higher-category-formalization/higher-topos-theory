module

public import HigherToposTheory.Chapter7.SmallEtaleAffineLiteralHypersheaves
public import Examples.SmallEtaleAffineNativeMoving

/-! The actual hypersheaf equivalence on the original proper affine étale chart map. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample

set_option backward.isDefEq.respectTransparency false in
/-- The hypersheaf equivalence reads the actual empty-to-identity chart map by
precomposition with its original image in the small étale hull. -/
theorem literalAffineHypersheafRestriction_movingChart (F : (hullHypersheaves base : SSet.{1}) _⦋0⦌) :
    (presheaves.vertexEquiv (nerve (AffineSite base))
      ((hypersheavesToPresheaves (smallAffineTopology base)).app (op ⦋0⦌)
        ((literalAffineHypersheafRestriction base).app (op ⦋0⦌) F))).app
        (op ⦋1⦌) smallEmptyToIdentityIndex =
    (presheaves.vertexEquiv (nerve (Site base))
      ((hypersheavesToPresheaves (topology base)).app (op ⦋0⦌) F)).app (op ⦋1⦌)
      ((presheaves.oppositeLift (nerveMap (smallAffineInclusion base))).app (op ⦋1⦌)
        smallEmptyToIdentityIndex) := by
  rw [literalAffineHypersheafRestriction_vertex]
  exact restrictAffineSpaces_movingChart F

end HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample
