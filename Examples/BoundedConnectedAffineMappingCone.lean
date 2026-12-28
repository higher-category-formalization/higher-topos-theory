module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.BoundedConnectedAffineMappingCone
import all Examples.BoundedConnectedAffineHypercoverRestriction
import all Examples.ConnectedAffineEtaleBasis

/-! The restricted étale mapping cocone on the Boolean negation coefficient edge. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.BoundedConnectedAffineMappingCone

open ConnectedAffineEtaleBasis BoundedConnectedAffineHypercoverRestriction
open HypercoverInitiality SmallEtaleLimitSite

noncomputable section

local instance : IsLocallyNoetherian base :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

private def flip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private def coefficient : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge

/-- Restriction retains a native radial simplex at the source of the original
proper-open refinement, over the whole nonidentity Boolean coefficient edge. -/
private theorem movingCoefficient :
    (spacesHom (spacesEdgeOfHom flip)).hom.app (op ⦋0⦌) false = true ∧
      IsColimitDiagram (boundedConnectedAffineMappingCone base ≫ (pre coefficient).app spaces.{0}) ∧
      ∃ a : (boundedConnectedAffineIndex base : SSet.{1}).op _⦋0⦌,
        ((simplicialRightConeLeg a).map
          (boundedConnectedAffineMappingCone base ≫ (pre coefficient).app spaces.{0})).edge =
          ((simplicialRightConeLeg ((boundedConnectedAffineMappingInclusion base).app (op ⦋0⦌) a)).map
            (boundedMappingCone (topology base) (⊤_ (Site base)) ≫
              (pre coefficient).app spaces.{0})).edge := by
  obtain ⟨e, _, _, _, _, _, hs, _⟩ := properOpenIncoming
  let v := SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e) ≫ (boundedEtaleFullIndex base).ι)
  let a : (boundedConnectedAffineIndex base : SSet.{1}).op _⦋0⦌ :=
    opObjEquiv.symm ⟨v, (mem_fullSubcategory_obj_zero _ _).2 hs⟩
  refine ⟨?_, isColimitDiagram_boundedConnectedAffineMappingCone_pre base coefficient, a, ?_⟩
  · exact congrArg (fun f : discreteKan Bool ⟶ discreteKan Bool ↦ f.hom.app (op ⦋0⦌) false)
      (spacesHom_spacesEdgeOfHom flip)
  · exact congrArg (((pre coefficient).app spaces.{0}).app (op ⦋1⦌))
      (boundedConnectedAffineMappingCone_leg base a)

end

end HigherToposTheory.Examples.BoundedConnectedAffineMappingCone
