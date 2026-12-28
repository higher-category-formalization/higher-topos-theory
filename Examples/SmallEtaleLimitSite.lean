module

import HigherToposTheory.Chapter7.SmallEtaleLimitSiteSheaves

/-! A proper affine chart in the small finite-limit presentation over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherToposTheory.SmallEtaleLimitSite

namespace HigherToposTheory.Examples.SmallEtaleLimitSite

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private def emptyChart : base.AffineEtale :=
  Scheme.AffineEtale.mk (R := .of PUnit) (specPUnitIsInitial.to base)

private abbrev emptyObject : Site base := (affineInclusion base).obj emptyChart

/-- The empty affine chart gives a map into the representative of the identity of `Spec ℤ`. -/
def emptyLeg : emptyObject ⟶ ⊤_ (Site base) :=
  terminal.from _

/-- The reverse arrow does not exist, since `Spec ℤ` has a point. -/
theorem noReverseArrow : IsEmpty ((⊤_ (Site base)) ⟶ emptyObject) := by
  constructor
  intro f
  let g := (terminalIso base).inv ≫ (inclusion base).map f ≫
    ((affineInclusionIso base).app emptyChart).hom
  let x : base := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))
  exact isEmptyElim (α := Spec (.of PUnit)) (g.left x)

/-- Restriction of an actual étale sheaf acts on the proper chart arrow by precomposition. -/
theorem restrict_emptyLeg (F : Sheaf base.smallEtaleTopology (Type 0)) :
    ((restrictSheaves base).functor.obj F).obj.map emptyLeg.op =
      F.obj.map ((inclusion base).map emptyLeg).op :=
  rfl

private def roundTrip (F : Sheaf base.smallEtaleTopology (Type 0)) :
    Sheaf (topology base) (Type 0) :=
  (restrictSheaves base).functor.obj
    ((internalZeroEquiv base).functor.obj ((internalZeroEquiv base).inverse.obj F))

private def roundTripIso (F : Sheaf base.smallEtaleTopology (Type 0)) :
    (roundTrip F).obj ≅ ((restrictSheaves base).functor.obj F).obj :=
  (sheafToPresheaf _ _).mapIso
    ((restrictSheaves base).functor.mapIso ((internalZeroEquiv base).counitIso.app F))

/-- The internal zero-truncation comparison recovers restriction on the proper chart arrow. -/
theorem roundTrip_emptyLeg (F : Sheaf base.smallEtaleTopology (Type 0)) :
    (roundTrip F).obj.map emptyLeg.op ≫ (roundTripIso F).hom.app (op emptyObject) =
      (roundTripIso F).hom.app (op (⊤_ (Site base))) ≫
        F.obj.map ((inclusion base).map emptyLeg).op :=
  (roundTripIso F).hom.naturality emptyLeg.op

end

end HigherToposTheory.Examples.SmallEtaleLimitSite
