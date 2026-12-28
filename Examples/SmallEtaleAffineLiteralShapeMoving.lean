module

import HigherToposTheory.Chapter7.SmallEtaleAffineLiteralProtruncation
import all Examples.SmallEtaleAffineDerivedShape
import all Examples.SmallEtaleHypercompleteShape

/-! Literal affine shape on the original moving coefficient over `Spec ℤ`. -/

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SmallEtaleHypercompleteShape

open SmallEtaleLimitSite HypercoverInitiality ToposShape HoyoisTestSpaceNaturality

/-- The Boolean negation coefficient moves on the original constant presheaf. Its named
hypercomplete coefficient is sent by the literal affine pushforward to the presheaf restriction
of that same arrow, compatibly with the named affine constants. -/
theorem literalAffineOriginalCoefficients_move :
    (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge ≠
      (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
    let e := boolTest ≫ (hypercompleteSections base).inverseImage
    let p := literalAffineGeometricMorphism base
    (e ≫ p.pushforward) ≫ hypersheavesToPresheaves (smallAffineTopology base) =
      e ≫ hypersheavesToPresheaves (topology base) ≫ restrictAffineSpaces base ∧
    AreHomotopic (e ≫ p.pushforward) (boolTest ≫ (affineHypersheafSections base).inverseImage) := by
  refine ⟨originalCoefficients_move, ?_, ?_⟩
  · rw [literalAffineGeometricMorphism_pushforward]
    exact literalAffineHypersheafRestriction_arrow base _
  · let c : spaces.{0} ⟶ hullHypersheaves base := (hypercompleteSections base).inverseImage
    let r := (literalAffineGeometricMorphism base).pushforward
    show AreHomotopic ((boolTest ≫ c) ≫ r) _
    exact (Category.assoc boolTest c r).symm ▸
      (literalAffineGeometricMorphism_sections base).2.2.comp_left boolTest

/-- The original bounded Postnikov cone, with its literal apex and its moving Boolean
negation test, computes the same original map to ordinary shape through literal affine shape. -/
theorem movingLiteralAffineShapeComparison :
    boolTruncatedTest ≫ (finitelyTruncatedObjects spaces.{0}).ι ≠
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
    let P := boundedShapeProtruncation base
    let r := opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0})
    let F := mapHomotopyCategory r
    let G := mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι)
    let a := F.map (boundedShapeProtruncationIsoLiteralAffineShape base).hom
    let b := F.map (G.map (literalAffineShapeToOrdinaryShape base))
    IsLimitDiagram (P.cone ≫ r) ∧
      (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        (restrictProSpaceAlong boolTest).app (op ⦋0⦌)
          (boundedProVertex (topology base) (⊤_ (Site base))) ∧
      IsIso a ∧ IsIso b ∧
      a ≫ b = F.map (boundedShapeProtruncationToOrdinaryShape base) := by
  simpa only [boundedShapeProtruncationIsoLiteralAffineShape_eq_derived,
    literalAffineShapeToOrdinaryShape_eq_derived] using movingDerivedAffineShapeComparison

end HigherToposTheory.Examples.SmallEtaleHypercompleteShape
