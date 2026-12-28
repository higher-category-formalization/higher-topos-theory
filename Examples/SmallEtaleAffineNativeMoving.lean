module

public import HigherToposTheory.Chapter7.SmallEtaleAffineNativeComparison
public import Examples.SmallEtaleAffineRestrictionMoving

/-! The native restriction readback for the original proper affine étale arrow over Spec ℤ. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample

/-- The original empty-to-identity map represented in the chosen small affine model. -/
def smallEmptyToIdentity :
    (toAffine base).inverse.obj emptyChart ⟶ (toAffine base).inverse.obj identityChart :=
  (toAffine base).inverse.map ((Scheme.AffineEtale.Spec base).preimage emptyToIdentity)

/-- The chosen original arrow is proper, since the identity chart has a point and the
empty chart has none. -/
theorem noReverseSmallAffineArrow :
    IsEmpty ((toAffine base).inverse.obj identityChart ⟶ (toAffine base).inverse.obj emptyChart) := by
  constructor
  intro f
  let g := ((toAffine base).counitIso.app identityChart).inv ≫ (toAffine base).functor.map f ≫
    ((toAffine base).counitIso.app emptyChart).hom
  let x : base := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))
  exact isEmptyElim (α := Spec (.of PUnit)) (((Scheme.AffineEtale.Spec base).map g).left x)

/-- The contravariant index edge of the actual proper chart map. -/
def smallEmptyToIdentityIndex :
    ((SSet.uliftFunctor.{1, 0}).obj (nerve (AffineSite base)).op) _⦋1⦌ :=
  ((SSet.uliftFunctor.{1, 0}).map (nerveOpIso (AffineSite base)).hom).app (op ⦋1⦌)
    ⟨ComposableArrows.mk₁ smallEmptyToIdentity.op⟩

/-- A native restricted hypersheaf reads the opposite of the original chart map by
precomposition with the actual affine inclusion. -/
theorem restrictAffineSpaces_movingChart
    (F : (hullHypersheaves base : SSet.{1}) _⦋0⦌) :
    (presheaves.vertexEquiv (nerve (AffineSite base))
      ((hypersheavesToPresheaves (topology base) ≫ restrictAffineSpaces base).app (op ⦋0⦌) F)).app
        (op ⦋1⦌) smallEmptyToIdentityIndex =
    (presheaves.vertexEquiv (nerve (Site base))
      ((hypersheavesToPresheaves (topology base)).app (op ⦋0⦌) F)).app (op ⦋1⦌)
      ((presheaves.oppositeLift (nerveMap (smallAffineInclusion base))).app (op ⦋1⦌)
        smallEmptyToIdentityIndex) :=
  congrArg (fun d ↦ d.app (op ⦋1⦌) smallEmptyToIdentityIndex) (restrictAffineSpaces_vertexEquiv base _)

end HigherToposTheory.SmallEtaleLimitSite.AffineRestrictionExample
