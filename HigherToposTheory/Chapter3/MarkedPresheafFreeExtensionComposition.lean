module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)

private theorem restrictionValueNatIso_inv_composition (b : A) (Y : MarkedSimplicialPresheafDiagram D) :
    (restrictionValueNatIso (j ≫ i) b).inv.app Y =
      (restrictionValueNatIso i (j.obj b)).inv.app Y ≫
        (restrictionValueNatIso j b).inv.app ((restrict i).obj Y) ≫
        (evaluate b).map ((markedRestrictionCompositionIso i j).inv.app Y) := by
  let E := evaluate b
  let Q := markedRestrictionCompositionIso i j
  let V := Y.value (i.obj (j.obj b))
  apply (cancel_mono (E.map (Q.hom.app Y))).1
  have w : E.map (Q.inv.app Y) ≫ E.map (Q.hom.app Y) = 𝟙 _ := by
    rw [← E.map_comp]
    exact (congrArg E.map (Q.app Y).inv_hom_id).trans (E.map_id _)
  change 𝟙 V ≫ component (Q.hom.app Y) b =
    (𝟙 V ≫ 𝟙 V ≫ E.map (Q.inv.app Y)) ≫ E.map (Q.hom.app Y)
  rw [markedRestrictionCompositionIso_component, Category.id_comp, Category.id_comp, Category.id_comp, w]
  rfl

/-- The represented free extension comparison preserves the original
coefficient under either way of extending across two composable
label maps. -/
theorem extendFreeMarkedEvaluationIso_hom_composition (b : A) (M : MarkedSSet.{u}) :
    (markedExtensionCompositionIso i j).hom.app ((freeMarkedEvaluation b).obj M) ≫
      (extend i).map ((extendFreeMarkedEvaluationIso j b).hom.app M) ≫
        (extendFreeMarkedEvaluationIso i (j.obj b)).hom.app M =
    (extendFreeMarkedEvaluationIso (j ≫ i) b).hom.app M := by
  let a := freeMarkedEvaluationAdjunction b
  let a₁ := freeMarkedEvaluationAdjunction (j.obj b)
  let a₂ := freeMarkedEvaluationAdjunction (i.obj (j.obj b))
  let d₀ := extendAdjunction (j ≫ i)
  let d₁ := extendAdjunction j
  let d₂ := extendAdjunction i
  let c := a.comp d₀
  let E := evaluate b
  let Q := markedRestrictionCompositionIso i j
  let Y := (freeMarkedEvaluation (i.obj (j.obj b))).obj M
  let k₀ := (extendFreeMarkedEvaluationIso (j ≫ i) b).hom.app M
  let k₁ := (extendFreeMarkedEvaluationIso j b).hom.app M
  let k₂ := (extendFreeMarkedEvaluationIso i (j.obj b)).hom.app M
  let e₀ := restrictionValueNatIso (j ≫ i) b
  let e₁ := restrictionValueNatIso j b
  let e₂ := restrictionValueNatIso i (j.obj b)
  apply (c.homEquiv M Y).injective
  have h₀ : c.homEquiv M Y k₀ = a₂.homEquiv M Y (𝟙 Y) ≫ e₀.inv.app Y := by
    have h := extendFreeMarkedEvaluationIso_homEquiv (j ≫ i) b (𝟙 Y)
    exact (congrArg (c.homEquiv M Y) (Category.comp_id k₀).symm).trans h
  rw [h₀]
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv M _ (d₀.homEquiv _ Y ((markedExtensionCompositionIso i j).hom.app _ ≫
    (extend i).map k₁ ≫ k₂)) = _
  rw [markedExtensionCompositionIso_homEquiv, a.homEquiv_naturality_right, d₂.homEquiv_naturality_left]
  change (a.comp d₁).homEquiv M _ (k₁ ≫ d₂.homEquiv _ Y k₂) ≫ E.map (Q.inv.app Y) = _
  rw [extendFreeMarkedEvaluationIso_homEquiv]
  change (a₁.comp d₂).homEquiv M Y k₂ ≫ e₁.inv.app ((restrict i).obj Y) ≫ E.map (Q.inv.app Y) = _
  have h₂ : (a₁.comp d₂).homEquiv M Y k₂ = a₂.homEquiv M Y (𝟙 Y) ≫ e₂.inv.app Y := by
    have h := extendFreeMarkedEvaluationIso_homEquiv i (j.obj b) (𝟙 Y)
    exact (congrArg ((a₁.comp d₂).homEquiv M Y) (Category.comp_id k₂).symm).trans h
  rw [h₂, Category.assoc, restrictionValueNatIso_inv_composition]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
