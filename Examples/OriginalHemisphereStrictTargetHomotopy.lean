module

import all Examples.OriginalHemisphereTargetDescent
import all HigherToposTheory.Chapter6.OriginalHemisphereStrictTargetHomotopy

/-!
# Moving `B(ℤ/2) → *` witness for initial-slice strict target homotopy and constant-upper transport

Instantiates `CommonKanTriangle.exists_originalConstantUpperTargetTransport` on
`ambientCommonTriangle` in the moving `B(ℤ/2) → *` model (nonzero winding
translation `c ≫ productTranslationClass.hom ≠ c`), exhibiting the strict
morphism `m_eq : sourceTest.val ⟶ ambientEquatorObject.val`, the initial-slice
`HemisphereChartPrism` from the strict restriction to the constant-upper strict
probe `w_eq₀`, joint-cone finality of `s`, and the transported constant-upper
target point `w_eq₁` over the moving triangle `(W, V)`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve KanAmbientComparison

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory
  quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local notation "e₁" => triangleEdgeInSlice ambientTriangle

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3200000 in
/-- On the moving `B(ℤ/2) → *` triangle, transport both the strict source `s`
(with final joint cone) and the constant-upper strict target probe `w_eq₁`
obtained from the `Over BG` left homotopy between `strictBoundaryRestriction`
and `m_eq ≫ strictTargetComparison`. -/
theorem degreeOne_constantUpperTargetTransport :
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e₁)
      (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
      (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
        fatHemisphereTargetInSlice e₁ 0)
      (W : (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
      (V : fatJoin (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
      (A_eq : fatJoin (Δ[0] : SSet.{1}) (Equator 0 ⊗ (Δ[1] : SSet.{1})) ⊗ coherentIso.{1} ⟶ D)
      (B_eq : fatJoin (Δ[0] : SSet.{1}) (Upper 0) ⊗ coherentIso.{1} ⟶ D),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      c ≫ productTranslationClass.hom ≠ c ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
        HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ∧
      strictUpperFamily (𝟙 BG) q 0 (m_eq ≫ strictTargetComparison (𝟙 BG) q 0).left =
        snd (Upper 0) sourceTest.val.left ≫ m_eq.left ≫ normalizedBase (𝟙 BG) (Equator 0) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv
        (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)) ∧
      (fatJoinInr _ _ ▷ coherentIso.{1}) ≫ V = W ∧
      (fatJoin.map (𝟙 _) (equatorUpper 0) ▷ coherentIso.{1}) ≫ B_eq =
        (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator 0 ⟶ Equator 0 ⊗ (Δ[1] : SSet.{1})) ▷
          coherentIso.{1}) ≫ A_eq ∧
      transportEnd _ coherentIso.x₁ ≫ A_eq =
        (fatOvercategoryHomEquiv (cylinderDiagram e₁ (Equator 0)) _
          (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetEquator e₁ 0)).val ∧
      transportEnd _ coherentIso.x₁ ≫ B_eq =
        (fatOvercategoryHomEquiv _ _
          (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetUpper e₁ 0)).val := by
  intro c D
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e₁ := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj,
      Category.comp_id]
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let : (modelObject R.Y).KanComplex := inferInstanceAs BG.KanComplex
  let : (modelObject R.Z).KanComplex := inferInstanceAs Pt.KanComplex
  let JR : nerve (modelObject R.X) ⟶ boundarySlice e₁ := J'
  have hJR : JR ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have h := R.exists_originalConstantUpperTargetTransport ambientTriangle 0 F Hc hHc JR hJR
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} (hpF : Fibration p') (hqF : Fibration q')
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      (letI := hpF; letI := hqF
      ∃ (m_eq : (strictHemisphereSource p' q' 0).val ⟶ (strictEvaluatedEquator p' 0).val)
        (s : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p' q' 0))) ⟶
          fatHemisphereSourceInSlice e₁ 0)
        (w_eq₁ : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p' q' 0))) ⟶
          fatHemisphereTargetInSlice e₁ 0)
        (W : (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
        (V : fatJoin (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
        (A_eq : fatJoin (Δ[0] : SSet.{1}) (Equator 0 ⊗ (Δ[1] : SSet.{1})) ⊗ coherentIso.{1} ⟶ D)
        (B_eq : fatJoin (Δ[0] : SSet.{1}) (Upper 0) ⊗ coherentIso.{1} ⟶ D),
        HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
            HomotopyCategory.homMk (strictTargetInclusionEdge p' q' 0) =
          HomotopyCategory.homMk (strictRestrictionEdge p' q' 0) ∧
        strictUpperFamily p' q' 0 (m_eq ≫ strictTargetComparison p' q' 0).left =
          snd (Upper 0) (strictHemisphereSource p' q' 0).val.left ≫
            m_eq.left ≫ normalizedBase p' (Equator 0) ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          (jointEnd e₁ 0 (strictChartVertex J' (strictHemisphereSource p' q' 0)) s)) ∧
        (fatJoinInr _ _ ▷ coherentIso.{1}) ≫ V = W ∧
        (fatJoin.map (𝟙 _) (equatorUpper 0) ▷ coherentIso.{1}) ≫ B_eq =
          (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator 0 ⟶ Equator 0 ⊗ (Δ[1] : SSet.{1})) ▷
            coherentIso.{1}) ≫ A_eq ∧
        transportEnd _ coherentIso.x₁ ≫ A_eq =
          (fatOvercategoryHomEquiv (cylinderDiagram e₁ (Equator 0)) _
            (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetEquator e₁ 0)).val ∧
        transportEnd _ coherentIso.x₁ ≫ B_eq =
          (fatOvercategoryHomEquiv _ _
            (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetUpper e₁ 0)).val) →
      ∃ (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
        (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
        (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
          fatHemisphereTargetInSlice e₁ 0)
        (W : (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
        (V : fatJoin (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
        (A_eq : fatJoin (Δ[0] : SSet.{1}) (Equator 0 ⊗ (Δ[1] : SSet.{1})) ⊗ coherentIso.{1} ⟶ D)
        (B_eq : fatJoin (Δ[0] : SSet.{1}) (Upper 0) ⊗ coherentIso.{1} ⟶ D),
        HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
            HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
          HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ∧
        strictUpperFamily (𝟙 BG) q 0 (m_eq ≫ strictTargetComparison (𝟙 BG) q 0).left =
          snd (Upper 0) sourceTest.val.left ≫ m_eq.left ≫ normalizedBase (𝟙 BG) (Equator 0) ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)) ∧
        (fatJoinInr _ _ ▷ coherentIso.{1}) ≫ V = W ∧
        (fatJoin.map (𝟙 _) (equatorUpper 0) ▷ coherentIso.{1}) ≫ B_eq =
          (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator 0 ⟶ Equator 0 ⊗ (Δ[1] : SSet.{1})) ▷
            coherentIso.{1}) ≫ A_eq ∧
        transportEnd _ coherentIso.x₁ ≫ A_eq =
          (fatOvercategoryHomEquiv (cylinderDiagram e₁ (Equator 0)) _
            (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetEquator e₁ 0)).val ∧
        transportEnd _ coherentIso.x₁ ≫ B_eq =
          (fatOvercategoryHomEquiv _ _
            (w_eq₁.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetUpper e₁ 0)).val := by
    subst p' q'
    intro hex
    exact hex
  obtain ⟨m_eq, _, _, _, s, w_eq₁, W, V, A_eq, B_eq, _, hcl, _, hUp, _, hfin, hVb, _, hBj,
    _, _, hA₁, hB₁⟩ := h
  obtain ⟨m_eq', s', w_eq₁', W', V', A_eq', B_eq', hcl', hUp', hfin', hVb', hBj', hA₁', hB₁'⟩ :=
    same R.pFibration R.qFibration modelMap_identity modelMap_terminal
      ⟨m_eq, s, w_eq₁, W, V, A_eq, B_eq, hcl, hUp, hfin, hVb, hBj, hA₁, hB₁⟩
  exact ⟨F, J', m_eq', s', w_eq₁', W', V', A_eq', B_eq', ⟨Hc, hHc⟩, hJ', hmove, hcl', hUp',
    hfin', hVb', hBj', hA₁', hB₁'⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
