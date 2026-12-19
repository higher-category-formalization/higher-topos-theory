module

import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

open CategoryTheory Limits MorphismProperty HigherToposTheory
open HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace RightConeLeftFibrationExamples

noncomputable section

open LeanFormalizations.Quasicategories

private abbrev K := (Δ[0] : SSet.{0})
private abbrev B := HigherToposTheory.simplicialRightCone K
private abbrev D := (SimplicialObject.const Type).obj Bool
private abbrev j := HigherToposTheory.simplicialRightConeDiagram.app K
private abbrev p : pullback (terminal.from D) (terminal.from B) ⟶ B :=
  pullback.snd (terminal.from D) (terminal.from B)

private theorem p_fibrations : leftFibrations p ∧ rightFibrations p := by
  have h : fibrations SSet.{0} (terminal.from D) :=
    (HomotopicalAlgebra.fibration_iff _).1 inferInstance
  rw [kanFibrations_eq_left_inf_right] at h
  exact ⟨leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) h.1,
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) h.2⟩

private theorem hBase : simplicialGeometricWeakEquivalences (pullback.fst p j) := by
  let a : Over.mk j ⟶ Over.mk (𝟙 B) := Over.homMk j (Category.comp_id _)
  have ha : leftAnodyneExtensions a.left :=
    leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex (𝟙 K)
      (MorphismProperty.of_isIso _ _)
  let b := ((Over.pullback p).map a).left
  have hb : leftAnodyneExtensions b := leftAnodyne_pullback_of_rightFibrations p_fibrations.2 a ha
  let e := pullbackSymmetry p j
  let s := pullback.snd (𝟙 B) p
  have he : e.hom ≫ b ≫ s = pullback.fst p j := by
    change e.hom ≫ b ≫ pullback.snd (𝟙 B) p = _
    simp [b, e]
  have hLA : leftAnodyneExtensions (pullback.fst p j) := by
    rw [← he]
    exact leftFibrations.llp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (leftFibrations.llp.comp_mem _ _ hb (MorphismProperty.of_isIso _ _))
  exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ hLA)

-- The cone has two vertices and the constant fibration has two points in each fiber.
example :
    (rightConeApexBaseIso p p_fibrations.1 hBase).hom ≫
      toKanHomotopyCategory.map (pullback.fst p j) =
    toKanHomotopyCategory.map
      (pullback.fst p (HigherToposTheory.simplicialRightConePoint.app K)) :=
  rightConeApexBaseIso_hom_comp p p_fibrations.1 hBase

-- Over the cone on an empty diagram, the identity fibration has nonempty
-- total space and empty restriction, so the inclusion fails the criterion.
private abbrev EmptyBase : SSet.{0} := (⊥ : K.Subcomplex)

example : ¬ leftAnodyneExtensions (pullback.fst
    (𝟙 (HigherToposTheory.simplicialRightCone EmptyBase))
    (HigherToposTheory.simplicialRightConeDiagram.app EmptyBase)) := by
  intro h
  have hW := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ h)
  have hc := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW).2
    (isWeaklyContractible_simplicialRightCone EmptyBase)
  obtain ⟨x⟩ := hc.nonempty
  have y := (pullback.snd (𝟙 (HigherToposTheory.simplicialRightCone EmptyBase))
    (HigherToposTheory.simplicialRightConeDiagram.app EmptyBase)).app (op ⦋0⦌) x
  exact y.property

end

end RightConeLeftFibrationExamples
