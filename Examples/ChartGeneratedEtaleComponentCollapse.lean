module

public import HigherToposTheory.Chapter7.DisjointEtaleComponentMapping
public import Examples.DisjointEtaleComponentCollapse
public import HigherToposTheory.Chapter7.DisjointEtaleClassicalDiscrete
import all HigherToposTheory.Chapter7.DisjointEtaleChartResolution
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts

/-! A moving original refinement inside the actual chart-generated category. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.VerdierClasses
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
private theorem componentChartRefinement_surjective (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (((originalSchemeComponents K).map (chartRefinement K a)).app n) := by
  intro z
  obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
  obtain ⟨y, hy⟩ := trivialKanFibrations_surjective_app
    (trivialKanFibrations_atSummand K (chartResolutionToBase_local K a.obj.left) i) n x
  let y' : ((originalSummandDiagram K i).obj (chartRefinementStage K a)).obj n := y
  refine ⟨originalSchemeLabel K (chartRefinementStage K a) n ⟨i, y'⟩, ?_⟩
  rw [originalSchemeLabel_refinement]
  exact congrArg (fun s ↦ originalSchemeLabel K a n ⟨i, s⟩) hy

/-- Above a specified chart vertex, a chart-generated refinement can collapse
two distinct source components. They are distinct on the actual affine colimit
before refinement and both have the specified base label. -/
theorem exists_chartGeneratedComponentCollapse (a : OriginalHypercover K) (i : I)
    (x : ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)) :
    ∃ (b : OriginalHypercover K) (r : b ⟶ a)
      (z w : ((originalSchemeComponents K).obj b).obj (op ⦋0⦌)),
      ChartGenerated K b ∧ z ≠ w ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) z =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) w =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        ((originalComponentAugmentation K).app b).app (op ⦋0⦌) z = i ∧
        ((originalComponentAugmentation K).app b).app (op ⦋0⦌) w = i ∧
        (schemeToAffineColimit K b).app (op ⦋0⦌) z ≠
          (schemeToAffineColimit K b).app (op ⦋0⦌) w ∧
        (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) z) =
          (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) w) := by
  obtain ⟨c, s, p, q, hpq, hp, hq⟩ := exists_originalComponentCollapse K a i x
  let b := chartRefinementStage K c
  let t := chartRefinement K c
  let r := t ≫ s
  let n := op ⦋0⦌
  obtain ⟨z, hz⟩ := componentChartRefinement_surjective K c n p
  obtain ⟨w, hw⟩ := componentChartRefinement_surjective K c n q
  have hzw : z ≠ w := fun h ↦ hpq (hz.symm.trans ((congrArg
    (fun v ↦ ((originalSchemeComponents K).map t).app n v) h).trans hw))
  have image (v : ((originalSchemeComponents K).obj b).obj n) :
      ((originalSchemeComponents K).map r).app n v =
        ((originalSchemeComponents K).map s).app n (((originalSchemeComponents K).map t).app n v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((originalSchemeComponents K).map_comp t s) n) v
  have hz' := (image z).trans ((congrArg
    (fun v ↦ ((originalSchemeComponents K).map s).app n v) hz).trans hp)
  have hw' := (image w).trans ((congrArg
    (fun v ↦ ((originalSchemeComponents K).map s).app n v) hw).trans hq)
  have over (v : ((originalSchemeComponents K).obj b).obj n)
      (hv : ((originalSchemeComponents K).map r).app n v = originalSchemeLabel K a n ⟨i, x⟩) :
      ((originalComponentAugmentation K).app b).app n v = i := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((originalComponentAugmentation K).naturality r) n) v
    change ((originalComponentAugmentation K).app a).app n
      (((originalSchemeComponents K).map r).app n v) =
        ((originalComponentAugmentation K).app b).app n v at h
    rw [hv, originalComponentAugmentation_label] at h
    exact h.symm
  have hb := chartRefinementStage_generated K c
  let := schemeToAffineColimit_isIso_of_chartGenerated K b hb
  have heq (v : ((originalSchemeComponents K).obj b).obj n) :
      (colimMap r.hom.left).app n ((schemeToAffineColimit K b).app n v) =
        (schemeToAffineColimit K a).app n (((originalSchemeComponents K).map r).app n v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (schemeToAffineColimit_naturality K r).symm n) v
  refine ⟨b, r, z, w, hb, hzw, hz', hw', over z hz', over w hw', ?_, ?_⟩
  · exact fun h ↦ hzw ((ConcreteCategory.bijective_of_isIso ((schemeToAffineColimit K b).app n)).injective h)
  · rw [heq z, heq w, hz', hw']

/-- Within the actual strict chart category, the affine refinement that
supplies the mapping diagram can identify distinct vertices. -/
theorem exists_chartAffineMovingRefinement (a : ChartGeneratedStrict K) (i : I)
    (x : ((originalSummandDiagram K i).obj a.obj).obj (op ⦋0⦌)) :
    ∃ (b : ChartGeneratedStrict K) (r : b ⟶ a)
      (z w : ((chartAffineStages K).obj b).obj (op ⦋0⦌)),
      z ≠ w ∧ ((chartAffineStages K).map r).app (op ⦋0⦌) z =
        ((chartAffineStages K).map r).app (op ⦋0⦌) w := by
  obtain ⟨b, r, z, w, hb, _, _, _, _, _, hne, h⟩ :=
    exists_chartGeneratedComponentCollapse K a.obj i x
  exact ⟨⟨b, hb⟩, ObjectProperty.homMk r, (schemeToAffineColimit K b).app (op ⦋0⦌) z,
    (schemeToAffineColimit K b).app (op ⦋0⦌) w, hne, h⟩

/-- The same original chart refinement collapses distinct geometric vertices,
and its class becomes the identity under the two discrete identifications. -/
theorem exists_chartCollapse_overClassicalDiscreteIso (a : OriginalHypercover K) (i : I)
    (x : ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)) :
    ∃ (b : OriginalHypercover K) (r : b ⟶ a)
      (z w : ((originalSchemeComponents K).obj b).obj (op ⦋0⦌)),
      ChartGenerated K b ∧ z ≠ w ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) z =
          ((originalSchemeComponents K).map r).app (op ⦋0⦌) w ∧
        (classicalSchemeDiscreteIso K).inv.app (of.{u} b) ≫
            (classicalSchemeComponentDiagram K).map (componentMap r) ≫
            (classicalSchemeDiscreteIso K).hom.app (of.{u} a) = 𝟙 _ := by
  obtain ⟨b, r, z, w, hb, hzw, hz, hw, _, _, _, _⟩ :=
    exists_chartGeneratedComponentCollapse K a i x
  refine ⟨b, r, z, w, hb, hzw, hz.trans hw.symm, ?_⟩
  have h : (classicalSchemeComponentDiagram K).map (componentMap r) ≫
        (classicalSchemeDiscreteIso K).hom.app (of.{u} a) =
      (classicalSchemeDiscreteIso K).hom.app (of.{u} b) ≫ 𝟙 _ :=
    (classicalSchemeDiscreteIso K).hom.naturality (componentMap r)
  rw [Category.comp_id] at h
  rw [h]
  exact ((classicalSchemeDiscreteIso K).app (of.{u} b)).inv_hom_id

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
