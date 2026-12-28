module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! The inverse class of the comparison survives the actual endpoint casts
when its three edges are read in one refined target. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private theorem prismInverseClass_map
    {B C : SSet.{u}} (ρ : B ⟶ C) {x y z : B _⦋0⦌} {x' : C _⦋0⦌}
    (H : Edge x y) (T : Edge y z) (W : Edge z x) (hx : ρ.app (op ⦋0⦌) x = x')
    (h : homMk H ≫ homMk T ≫ homMk W = 𝟙 _) :
    homMk ((H.map ρ).ofEq hx rfl) ≫ homMk (T.map ρ) ≫
      homMk ((W.map ρ).ofEq rfl hx) = 𝟙 _ := by
  subst x'
  let F := mapHomotopyCategory ρ
  have hH : (H.map ρ).ofEq rfl rfl = H.map ρ := Edge.ext rfl
  have hW : (W.map ρ).ofEq rfl rfl = W.map ρ := Edge.ext rfl
  rw [hH, hW]
  calc
    _ = F.map (homMk H ≫ homMk T ≫ homMk W) := by
      rw [F.map_comp, F.map_comp]
      rfl
    _ = F.map (𝟙 (HomotopyCategory.mk x)) := congrArg F.map h
    _ = 𝟙 _ := F.map_id _

private theorem prismInverseClass_middle
    {C : SSet.{u}} {x y y' z : C _⦋0⦌}
    (H : Edge x y) (T : Edge y z) (W : Edge z x) (hy : y = y')
    (h : homMk H ≫ homMk T ≫ homMk W = 𝟙 _) :
    homMk (H.ofEq rfl hy) ≫ homMk (T.ofEq hy rfl) ≫ homMk W = 𝟙 _ := by
  rw [← Category.assoc, homMk_ofEq_middle H T hy, Category.assoc]
  exact h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
