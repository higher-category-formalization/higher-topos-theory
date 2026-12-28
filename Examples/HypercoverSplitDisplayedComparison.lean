module

import HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import all Examples.HypercoverDisplayedColimit

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.HypercoverDisplayedColimit HigherToposTheory.HypercoverDisplayedColimitExample
open HigherToposTheory.FilteredDiagonalBaseChange (diagonalFunctor)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

/-- For the nonconstant two-point collapse, restricting the original displayed
factor gives the chosen mate. The actual cone has two distinct radial simplices. -/
theorem moving_displayedFactor_mate :
    let I := (Δ[1] : SSet.{1})
    let i := 𝟙 I
    let q := spaceColimitCone I ≫ evalAtVertex (coconeDiagramVertex movingDiagram) spaces.{0}
    let hq := (spaceColimitFunctor_vertex movingDiagram).1
    let x := colimitConeApex q
    ∃ (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q))
      (H : SSet.Homotopy movingDiagram (SSet.const x)),
      (homMk (Edge.id x) =
        (restrictedColimitIso i hq hc).hom ≫ homMk (comparisonEdge (restrictConstantHomotopy i H))) ∧
      (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 0)).edge ≠
        (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 1)).edge := by
  dsimp only
  let I := (Δ[1] : SSet.{1})
  let q := spaceColimitCone I ≫ evalAtVertex (coconeDiagramVertex movingDiagram) spaces.{0}
  let hq := (spaceColimitFunctor_vertex movingDiagram).1
  let x := colimitConeApex q
  let c := displayedCocone q hq
  let h := coconeDiagonal_eq_constVertex I spaces.{0} x
  let d := c.ofEq rfl h
  let E := functorSimplicialSetEdgeEquiv movingDiagram (SSet.const x)
  let H := E d
  have hc : IsColimitDiagram (simplicialRightConeFunctor.map (𝟙 I) ≫ q) := by
    have hi : simplicialRightConeFunctor.map (𝟙 I) = 𝟙 (simplicialRightCone I) :=
      simplicialRightConeFunctor.map_id I
    erw [hi, Category.id_comp]
    exact (spaceColimitFunctor_vertex movingDiagram).2.1
  refine ⟨hc, H, restrictedCoconeFactor_mate (𝟙 I) hq hc H (Edge.id x) ?_,
    spaceColimitLeg_moves⟩
  have hw := homMk_transport d c rfl
  change homMk c ≫ homMk ((Edge.id x).map (diagonalFunctor I spaces.{0})) =
    homMk (E.symm (E d)) ≫ eqToHom (congrArg SSet.HomotopyCategory.mk h.symm)
  rw [Equiv.symm_apply_apply, ← mapHomotopyCategory_map_homMk, SSet.HomotopyCategory.homMk_id]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, hw]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
