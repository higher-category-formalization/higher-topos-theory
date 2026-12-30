module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeSectionFibration

/-- On the actual point-to-two-point inclusion, the marked opposite of the
actual coefficient evaluates while the opposite space coefficient varies. -/
theorem exists_actualSliceOppositeSectionFibration_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let T : SSet.{2} := Δ[1]
      let U := SSet.uliftFunctor.{2, 1}
      let d : T ⟶ sliceClassifierSpaces.{0} := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        U.map (SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge)
      let K := U.obj spaces.{0}.op
      ∃ e : T ⊗ K ⟶ lTopMarkedFibration.{0}.left.obj,
        e ≫ lTopMarkedFibration.{0}.hom.hom =
          fst T K ≫ d ≫ actualSliceOppositeBase ψ ∧
        rightFibrations (pullback.snd lTopOverInitialProj.{0} e) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro T U d K
  let b₀ := actualSliceOppositeBase ψ
  let b := d ≫ b₀
  let q := MarkedSSet.coefficientProjection K lTopMarkedFibration.{0}
  obtain ⟨sectionB⟩ := exists_actualSliceOppositeCoefficientSection hψ
  let F := sectionB.left ≫ pullback.fst q b₀
  have hF : F ≫ q = b₀ := by
    change (sectionB.left ≫ pullback.fst q b₀) ≫ q = b₀
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hSec : sectionB.left ≫ pullback.snd q b₀ = 𝟙 sliceClassifierSpaces.{0} := Over.w sectionB
    rw [hSec]
    exact Category.id_comp b₀
  let s : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj (Over.mk q) :=
    Over.homMk (pullback.lift (d ≫ F) (𝟙 T) (by
      change (d ≫ F) ≫ q = 𝟙 T ≫ b
      rw [Category.assoc, hF]
      exact (Category.id_comp b).symm)) (pullback.lift_snd _ _ _)
  exact ⟨(actualSliceOppositeCoefficientFamily d s).left.hom,
    actualSliceOppositeCoefficientFamily_comp_proj d s,
    rightFibrations_actualSliceOppositeCoefficientSections d s⟩

end Examples.ActualSliceOppositeSectionFibration
