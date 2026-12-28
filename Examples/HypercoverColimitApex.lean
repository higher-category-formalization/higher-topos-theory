module

import HigherToposTheory.Chapter7.HypercoverColimitApex
import all Examples.HypercoverDisplayedColimit

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.HypercoverDisplayedColimit
open HigherToposTheory.HypercoverDisplayedColimitExample HigherToposTheory.FilteredDiagonalBaseChange
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The exact apex comparison preserves the cocone of the two-point collapse,
whose two radial simplices are distinct. -/
theorem moving_restrictedCocone :
    let v := SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{1}) spaces.{0} movingDiagram
    let q := spaceColimitCone (Δ[1] : SSet.{1}) ≫ evalAtVertex v spaces.{0}
    let i := 𝟙 (Δ[1] : SSet.{1})
    let hq := (spaceColimitFunctor_vertex movingDiagram).1
    ∃ hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q),
      let j := restrictedColimitConeApexIso i hq hc
      let hR := CoskeletalHypercoverEffectivity.FiniteMatchingComparison.coneApex_restrict i q
      let hS := (spaceColimitFunctor_vertex (i ≫ movingDiagram)).2.2
      let r := spaceColimitCone (Δ[1] : SSet.{1}) ≫
        evalAtVertex (SSet.functionSpaceVertexEquiv _ _ (i ≫ movingDiagram)) spaces.{0}
      SSet.HomotopyCategory.homMk (displayedCocone (simplicialRightConeFunctor.map i ≫ q)
        (colimitConeDiagram_restrict i q hq)) ≫
        (mapHomotopyCategory (diagonalFunctor (Δ[1] : SSet.{1}) spaces.{0})).map
          (eqToHom (congrArg SSet.HomotopyCategory.mk hR) ≫ j.hom ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hS)) =
          SSet.HomotopyCategory.homMk (displayedCocone r
            (spaceColimitFunctor_vertex (i ≫ movingDiagram)).1) ∧
        (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 0)).edge ≠
          (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 1)).edge := by
  dsimp only
  refine ⟨?_, ?_, spaceColimitLeg_moves⟩
  · have hi : simplicialRightConeFunctor.map (𝟙 (Δ[1] : SSet.{1})) =
        𝟙 (simplicialRightCone (Δ[1] : SSet.{1})) := simplicialRightConeFunctor.map_id _
    erw [hi, Category.id_comp]
    exact (spaceColimitFunctor_vertex movingDiagram).2.1
  · exact restrictedColimitConeApexIso_cocone (B := (Δ[1] : SSet.{1})) (𝟙 _) (spaceColimitFunctor_vertex movingDiagram).1 _
