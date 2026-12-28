module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientCylinder
import all HigherToposTheory.Chapter7.HypercoverCoherentFixedCoefficientSquare

/-! Naturality of the two native source transports on the original coefficient arrow. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private def coefficientPathInProduct {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    SSet.Homotopy (boundedSourceTestSlice J X Y) (boundedSourceTestSlice J X Z) :=
  simplicialHomotopyOfCylinder (coefficientCylinderInProduct J (X := X) f)
    (by
      unfold coefficientCylinderInProduct boundedSourceTestSlice
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, SSet.ι₀_fst,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          SSet.ι₀_snd, CartesianMonoidalCategory.lift_snd]
        have h : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            BoundedMappingIndex J X ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
          rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h, Category.assoc, Edge.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])
    (by
      unfold coefficientCylinderInProduct boundedSourceTestSlice
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, SSet.ι₁_fst,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          SSet.ι₁_snd, CartesianMonoidalCategory.lift_snd]
        have h : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            BoundedMappingIndex J X ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
          rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h, Category.assoc, Edge.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])

private abbrev evaluatedPath {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPostcomp (uncurry (boundedMappingDiagram J X)) (coefficientPathInProduct J (X := X) f)

private abbrev intrinsicPath {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPostcomp (smallIntrinsicSource J X) (coefficientPathInProduct J (X := X) f)

private abbrev chartPath {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPostcomp (chartSource J hX) (coefficientPathInProduct J (X := X) f)

private theorem evaluatedToIntrinsicSlice_naturality {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    natTransHom (evaluatedPath J (X := X) f) ≫ natTransHom (evaluatedToIntrinsicSlice J (X := X) Z) =
      natTransHom (evaluatedToIntrinsicSlice J (X := X) Y) ≫ natTransHom (intrinsicPath J (X := X) f) :=
  natTransHom_interchange (boundedSourceTransportViaPrintedPairing J X) (coefficientPathInProduct J f)

private theorem intrinsicToChartSlice_naturality {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    natTransHom (intrinsicPath J (X := X) f) ≫ natTransHom (intrinsicToChartSlice J hX Z) =
      natTransHom (intrinsicToChartSlice J hX Y) ≫ natTransHom (chartPath J hX f) :=
  natTransHom_interchange (chartSourceChange J hX) (coefficientPathInProduct J f)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
