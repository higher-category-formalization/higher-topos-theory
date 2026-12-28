module

public import HigherToposTheory.Chapter7.BoundedConnectedAffineHypercoverRestriction
public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
public import HigherToposTheory.Chapter5.CompactFilteredLifts

import all HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter5.CompactFilteredLifts
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalPushouts

/-!
# Restricting the native bounded étale mapping cocone

The original coherent family on the bounded index retains its chosen colimit
cocone after restriction to connected affine stages. This applies to the
whole family and to its precomposition by any coherent coefficient diagram.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open HypercoverInitiality

universe u

variable (X : Scheme.{u})

/-- The joint opposite index maps to the native bounded mapping index by the
inverse of its original small-index identification. -/
def boundedConnectedAffineMappingInclusion :
    (boundedConnectedAffineIndex X : SSet.{u + 1}).op ⟶
      BoundedMappingIndex (topology X) (⊤_ (Site X)) :=
  SSet.opFunctor.map (boundedConnectedAffineToBounded X ≫ (smallIndexIso (etaleSplitClass X)).inv)

/-- The joint opposite index is cofinal for the original mapping-space colimits. -/
theorem boundedConnectedAffineMappingInclusion_cofinal [IsLocallyNoetherian X] :
    IsCofinal (boundedConnectedAffineMappingInclusion X) := by
  rw [boundedConnectedAffineMappingInclusion, Functor.map_comp]
  exact ((isLeftCofinal_iff_isCofinal_opFunctor _).1
    (boundedConnectedAffineToBounded_initial X)).comp (isCofinal_of_isIso _)

/-- Restriction of the already chosen native bounded mapping cocone. -/
def boundedConnectedAffineMappingCone :
    simplicialRightCone (boundedConnectedAffineIndex X : SSet.{u + 1}).op ⟶
      (ihom spaces.{u}).obj spaces.{u} :=
  simplicialRightConeFunctor.map (boundedConnectedAffineMappingInclusion X) ≫
    boundedMappingCone (topology X) (⊤_ (Site X))

/-- Its base is the restriction of the actual coherent corepresentable family. -/
theorem boundedConnectedAffineMappingCone_base :
    simplicialRightConeDiagram.app _ ≫ boundedConnectedAffineMappingCone X =
      boundedConnectedAffineMappingInclusion X ≫ boundedCorepresentables (topology X) (⊤_ (Site X)) := by
  rw [boundedConnectedAffineMappingCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Functor.id_map, Category.assoc, boundedMappingCone_base]

/-- The curried base is the original mapping-space classifier followed by precomposition
in its stage index. This equality holds over every coefficient simplex. -/
theorem boundedConnectedAffineMappingDiagram_eq :
    curry ((β_ (boundedConnectedAffineIndex X : SSet.{u + 1}).op spaces.{u}).hom ≫
        uncurry (simplicialRightConeDiagram.app _ ≫ boundedConnectedAffineMappingCone X)) =
      boundedMappingDiagram (topology X) (⊤_ (Site X)) ≫
        (pre (boundedConnectedAffineMappingInclusion X)).app spaces.{u} := by
  change transposeFamily (simplicialRightConeDiagram.app _ ≫ boundedConnectedAffineMappingCone X) = _
  rw [boundedConnectedAffineMappingCone_base, transposeFamily_pre, boundedMappingDiagram]

/-- The restriction keeps the actual apex of the native bounded mapping cocone. -/
theorem boundedConnectedAffineMappingCone_apex :
    colimitConeApex (boundedConnectedAffineMappingCone X) =
      colimitConeApex (boundedMappingCone (topology X) (⊤_ (Site X))) := by
  let i := boundedConnectedAffineMappingInclusion X
  have h := (simplicialRightConePoint.naturality i).symm
  change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map i =
    𝟙 Δ[0] ≫ simplicialRightConePoint.app _ at h
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map i ≫
    boundedMappingCone (topology X) (⊤_ (Site X))) = _
  rw [← Category.assoc, h, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At each joint stage the radial simplex is the original native bounded leg. -/
theorem boundedConnectedAffineMappingCone_leg (a : (boundedConnectedAffineIndex X : SSet.{u + 1}).op _⦋0⦌) :
    ((simplicialRightConeLeg a).map (boundedConnectedAffineMappingCone X)).edge =
      ((simplicialRightConeLeg ((boundedConnectedAffineMappingInclusion X).app (op ⦋0⦌) a)).map
        (boundedMappingCone (topology X) (⊤_ (Site X)))).edge := by
  let i := boundedConnectedAffineMappingInclusion X
  let q := boundedMappingCone (topology X) (⊤_ (Site X))
  change (simplicialRightConeFunctor.map i ≫ q).app (op ⦋1⦌)
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (const a))) =
    q.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (const (i.app (op ⦋0⦌) a))))
  let p : (Δ[0] : SSet.{u + 1}) ⟶ (boundedConnectedAffineIndex X : SSet.{u + 1}).op := const a
  have hi : simplicialRightConeFunctor.map p ≫ simplicialRightConeFunctor.map i =
      simplicialRightConeFunctor.map (SSet.const (i.app (op ⦋0⦌) a)) := by
    rw [← Functor.map_comp]
    exact congrArg simplicialRightConeFunctor.map (SSet.const_comp a i)
  simp only [← SSet.yonedaEquiv_comp]
  rw [Category.assoc, ← Category.assoc (simplicialRightConeFunctor.map p), hi,
    ← Category.assoc]

/-- The restricted native bounded mapping cocone is colimiting. -/
theorem isColimitDiagram_boundedConnectedAffineMappingCone [IsLocallyNoetherian X] :
    IsColimitDiagram (boundedConnectedAffineMappingCone X) :=
  (isColimitDiagram_restrict_iff (boundedConnectedAffineMappingInclusion_cofinal X)
    (boundedMappingCone (topology X) (⊤_ (Site X)))).1
      (isColimitDiagram_boundedMappingCone _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The same restriction computes the colimit over any coherent coefficient diagram. -/
theorem isColimitDiagram_boundedConnectedAffineMappingCone_pre [IsLocallyNoetherian X]
    {K : SSet.{u + 1}} (k : K ⟶ spaces.{u}) :
    IsColimitDiagram (boundedConnectedAffineMappingCone X ≫ (pre k).app spaces.{u}) := by
  let : FunctorToTypes.Small.{u} (BoundedMappingIndex (topology X) (⊤_ (Site X))) :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  have hq : IsColimitDiagram (boundedMappingCone (topology X) (⊤_ (Site X)) ≫ (pre k).app spaces.{u}) :=
    isColimitDiagram_spaceFamily_pre.{u} (I := BoundedMappingIndex (topology X) (⊤_ (Site X)))
      k (isColimitDiagram_boundedMappingCone _ _)
  rw [boundedConnectedAffineMappingCone, Category.assoc]
  exact (isColimitDiagram_restrict_iff (boundedConnectedAffineMappingInclusion_cofinal X) _).1 hq

end HigherToposTheory.SmallEtaleLimitSite
