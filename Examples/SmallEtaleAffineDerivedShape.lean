module

import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedShape
import all Examples.SmallEtaleHypercompleteShape

/-! The affine shape comparison on the original Boolean negation diagram over `Spec ℤ`. -/

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SmallEtaleHypercompleteShape

open SmallEtaleLimitSite HypercoverInitiality ToposShape

/-- The actual bounded Postnikov cone on the Boolean negation diagram still has its original
limit and apex. Via the derived affine shape, its map to the ordinary shape is the original
comparison on this moving test. -/
theorem movingDerivedAffineShapeComparison :
    boolTruncatedTest ≫ (finitelyTruncatedObjects spaces.{0}).ι ≠
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
    let P := boundedShapeProtruncation base
    let r := opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0})
    let F := mapHomotopyCategory r
    let G := mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι)
    let a := F.map (boundedShapeProtruncationIsoDerivedAffineShape base).hom
    let b := F.map (G.map (derivedAffineShapeToOrdinaryShape base))
    IsLimitDiagram (P.cone ≫ r) ∧
      (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        (restrictProSpaceAlong boolTest).app (op ⦋0⦌)
          (boundedProVertex (topology base) (⊤_ (Site base))) ∧
      IsIso a ∧ IsIso b ∧
      a ≫ b = F.map (boundedShapeProtruncationToOrdinaryShape base) := by
  let r := opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0})
  let F := mapHomotopyCategory r
  let G := mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι)
  let a := F.map (boundedShapeProtruncationIsoDerivedAffineShape base).hom
  let b := F.map (G.map (derivedAffineShapeToOrdinaryShape base))
  have h := movingBoundedPostnikovPresentation
  have ha : IsIso a := inferInstance
  have hab : a ≫ b = F.map (boundedShapeProtruncationToOrdinaryShape base) := by
    dsimp only [a, b]
    rw [← F.map_comp, boundedShapeProtruncationIsoDerivedAffineShape_comp_toOrdinaryShape]
  have hi : IsIso (a ≫ b) := hab.symm ▸ h.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.2.1, ha, IsIso.of_isIso_comp_left a b, hab⟩

end HigherToposTheory.Examples.SmallEtaleHypercompleteShape
