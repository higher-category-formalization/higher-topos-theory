module

import HigherToposTheory.Chapter7.RelativeDiagramCoreCartesianComparison
import HigherToposTheory.Chapter3.MarkedCartesianMaps

/-! Reversing the walking arrow in the total space, keeping the parameter fixed. -/

open CategoryTheory Limits MonoidalClosed SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let e := stdSimplex.opIso.{0} ⦋1⦌
    ∃ m : Over.mk (relativeDiagramCoreBase e.hom Δ[2]) ⟶
        Over.mk (relativeDiagramCoreBase (𝟙 Δ[1]) Δ[2]),
      RightFibrationPointwiseEquivalence m ∧
      ∀ b : Δ[0] ⟶ Δ[1], baseChangeMap m.w b ≫
        (relativeDiagramCoreFiberIso (isCartesianFibration_of_isIso (𝟙 Δ[1])) Δ[2] b).hom =
        (relativeDiagramCoreFiberIso (isCartesianFibration_of_isIso e.hom) Δ[2] b).hom ≫
          equivalenceCoreMap ((ihom Δ[2]).map (baseChangeMap (Category.comp_id e.hom) b)) := by
  intro e
  let hp := isCartesianFibration_of_isIso e.hom
  let hq := isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{0}))
  let i : Over.mk e.hom ≅ Over.mk (𝟙 Δ[1]) := Over.isoMk e (Category.comp_id _)
  have hf := HigherToposTheory.MarkedSSet.isCartesianEdge_iso_hom i
  exact ⟨_, rightFibrationPointwiseEquivalence_relativeDiagramCorePostcompose hp hq
    (Category.comp_id e.hom) hf (.of_isIso e.hom) Δ[2],
    relativeDiagramCoreFiberIso_postcompose hp hq (Category.comp_id e.hom) hf Δ[2]⟩
