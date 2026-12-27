module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! The diagonal recovers the moving edge of the walking arrow in a strict fibre and
the moving Cartesian edge over the walking arrow itself. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    let p : A ⟶ A := 𝟙 A
    let hp := isCartesianFibration_of_isIso p
    ∃ x : (relativeDiagramCore p A) _⦋1⦌,
      (relativeDiagramCoreDiagonalEvaluation hp).app (op ⦋1⦌) x =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  intro A p hp
  exact exists_diagonalEdge_of_cartesianEdge hp (𝟙 A) (isCartesianEdge_of_isIso p _)

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    letI : A.Quasicategory := quasicategory_stdSimplex 1
    let p := stdSimplex.isTerminalObj₀.from A
    let hp := MarkedSSet.isCartesianFibration_toPoint A
    ∃ x : (relativeDiagramCore p A) _⦋1⦌,
      (relativeDiagramCoreDiagonalEvaluation hp).app (op ⦋1⦌) x =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  intro A p hp
  apply exists_diagonalEdge_of_verticalEdge hp (𝟙 A)
    (b := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  exact stdSimplex.isTerminalObj₀.hom_ext _ _
