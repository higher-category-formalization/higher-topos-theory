module

import all Examples.RepresentableSliceShape
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter7.ToposShape.VaryingRepresentableSlices

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Opposite SSet
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

namespace Examples.VaryingRepresentableSlice

noncomputable section

/-- A map from the point to the two-point space gives a moving index for the slice topoi. -/
def pointToTwoPoints : spaces.{0}.Edge
    (spaces.ofKan (discreteKan (Fin 1))) (spaces.ofKan (discreteKan (Fin 2))) :=
  kanOrdinaryEdge (discreteKanFunctor.map (↾fun _ : Fin 1 ↦ (0 : Fin 2)))

def pointToTwoPointsDiagram : (Δ[1] : SSet.{2}) ⟶ spacesLifted.{0} :=
  (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
    (SSet.uliftFunctor.{2, 1}).map (SSet.yonedaEquiv.symm pointToTwoPoints.edge)

/-- The two vertices of the indexing edge have distinct images. -/
theorem pointToTwoPointsDiagram_nonconstant :
    pointToTwoPointsDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      pointToTwoPointsDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  have h₀ : pointToTwoPointsDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      ULift.up (Examples.RepresentableSliceShape.discreteSpace 1) := by
    change ULift.up ((SSet.yonedaEquiv.symm pointToTwoPoints.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{1}) _⦋0⦌)) = _
    have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{1}) ⟶ Δ[1]) = stdSimplex.obj₀Equiv.symm 0 := by
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    rw [← hv, ← SSet.yonedaEquiv_comp, pointToTwoPoints.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  have h₁ : pointToTwoPointsDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      ULift.up (Examples.RepresentableSliceShape.discreteSpace 2) := by
    change ULift.up ((SSet.yonedaEquiv.symm pointToTwoPoints.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{1}) _⦋0⦌)) = _
    have hv : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{1}) ⟶ Δ[1]) = stdSimplex.obj₀Equiv.symm 1 := by
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    rw [← hv, ← SSet.yonedaEquiv_comp, pointToTwoPoints.δ_zero_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  rw [h₀, h₁]
  intro h
  exact Examples.RepresentableSliceShape.not_nonempty_iso_discreteSpace (by decide)
    ⟨eqToIso (congrArg (fun a ↦ HomotopyCategory.mk a.down) h)⟩

/-- Under the fixed-space representability hypothesis, the counit is defined on this edge. -/
theorem exists_pointToTwoPoints_counit (h : FixedSliceRepresentability.{0}) :
    ∃ W : RepresentableSliceArrowFamily pointToTwoPointsDiagram,
      Nonempty (SSet.Homotopy (W.sliceDiagram ≫ coherentShapeFunctor.{0})
        (pointToTwoPointsDiagram ≫ spacesToProSpacesLifted.{0})) := by
  obtain ⟨W⟩ := exists_representableSliceArrowFamily h pointToTwoPointsDiagram
  exact ⟨W, ⟨W.counit⟩⟩

end

end Examples.VaryingRepresentableSlice
