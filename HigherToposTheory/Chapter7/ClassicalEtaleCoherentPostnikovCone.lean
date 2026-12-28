module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentPostnikovTest
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.GeneratedLocalSmallness

/-! The common coherent target of the finite Postnikov stages and bounded represented tests. -/

open AlgebraicGeometry CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality ToposShape

universe u

noncomputable section

variable (X : Scheme.{u})

/-- The original bounded represented-test colimit over the given coefficient diagram. -/
private def boundedRepresentedConeOn {K : SSet.{u + 1}} (k : K ⟶ FinitePostnikovTests.{u}) :=
  let j := (finitelyTruncatedObjects spaces.{u}).ι
  boundedMappingCone (topology X) (⊤_ (Site X)) ≫ (MonoidalClosed.pre (k ≫ j)).app spaces.{u}

/-- The cone of the actual finite Postnikov stages over the same coefficient diagram. -/
private def coherentPostnikovConeOn {K : SSet.{u + 1}} (k : K ⟶ FinitePostnikovTests.{u}) :=
  (boundedShapeProtruncation X).cone ≫ opFunctor.map ((MonoidalClosed.pre k).app spaces.{u})

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The original bounded colimit and the Postnikov limit in the opposite functor
category have the same literal apex over the entire coefficient diagram. -/
private theorem coherentPostnikovConeOn_apex {K : SSet.{u + 1}} (k : K ⟶ FinitePostnikovTests.{u}) :
    let P := boundedShapeProtruncation X
    (coherentPostnikovConeOn X k).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
      opObjEquiv.symm (colimitConeApex (boundedRepresentedConeOn X k)) := by
  let P := boundedShapeProtruncation X
  let j := (finitelyTruncatedObjects spaces.{u}).ι
  let F := boundedMappingFunctor (topology X) (⊤_ (Site X))
  let i := P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index)
  have hl : opObjEquiv i = functionSpaceVertexEquiv _ _ (coherentPostnikovTests X) :=
    (Equiv.apply_symm_apply _ _).symm
  have hr : colimitConeApex (boundedMappingCone (topology X) (⊤_ (Site X))) =
      functionSpaceVertexEquiv _ _ F :=
    (Equiv.apply_symm_apply _ _).symm
  apply opObjEquiv.injective
  change ((MonoidalClosed.pre k).app spaces.{u}).app (op ⦋0⦌) (opObjEquiv i) =
    opObjEquiv (opObjEquiv.symm (colimitConeApex (boundedRepresentedConeOn X k)))
  rw [Equiv.apply_symm_apply, hl, functionSpaceVertexEquiv_pre, coherentPostnikovTests_eq]
  change functionSpaceVertexEquiv _ _ (k ≫ j ≫ F) =
    SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      boundedMappingCone (topology X) (⊤_ (Site X)) ≫ (MonoidalClosed.pre (k ≫ j)).app spaces.{u})
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change _ = ((MonoidalClosed.pre (k ≫ j)).app spaces.{u}).app (op ⦋0⦌)
    (colimitConeApex (boundedMappingCone (topology X) (⊤_ (Site X))))
  rw [hr, functionSpaceVertexEquiv_pre, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Both cone presentations keep their limit properties on the actual coefficient
diagram, and their apices agree in the opposite functor category. -/
private theorem coherentPostnikovConeOn_comparison {K : SSet.{u + 1}}
    (k : K ⟶ FinitePostnikovTests.{u}) :
    let P := boundedShapeProtruncation X
    let q := boundedRepresentedConeOn X k
    let p := coherentPostnikovConeOn X k
    IsLimitDiagram p ∧ IsLimitDiagram (oppositeCoconeDiagram q) ∧
      p.app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        (oppositeCoconeDiagram q).app (op ⦋0⦌) (simplicialLeftConeVertex _) := by
  let P := boundedShapeProtruncation X
  let q := boundedRepresentedConeOn X k
  let : FunctorToTypes.Small.{u} (BoundedMappingIndex (topology X) (⊤_ (Site X))) :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  have hq : IsColimitDiagram q :=
    isColimitDiagram_spaceFamily_pre.{u} (I := BoundedMappingIndex (topology X) (⊤_ (Site X)))
      (k ≫ (finitelyTruncatedObjects spaces.{u}).ι)
      (isColimitDiagram_boundedMappingCone (topology X) (⊤_ (Site X)))
  exact ⟨P.isLimitDiagram_pre k, (isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq,
    (coherentPostnikovConeOn_apex X k).trans (oppositeCoconeDiagram_apex q).symm⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
