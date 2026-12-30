module

import all Examples.OriginalHemisphereTargetFinalTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereUnconditionalAssembly

/-!
# Moving `B(ℤ/2) → *` witness for unconditional arbitrary-degree boundary assembly

Instantiates `CommonKanTriangle.exists_shiftedRestrictionEdge` and
`CommonKanTriangle.exists_originalHemisphereBoundaryAssembly` on the moving
`B(ℤ/2) → *` model (with nontrivial winding translation
`c ≫ productTranslationClass.hom ≠ c`) for arbitrary degree `i : ℕ` without
any terminality assumption:

1. `degreeOne_unconditionalShiftedRestrictionEdge` (zero extra hypotheses,
   arbitrary `i : ℕ`) constructs `F`, `J'`, `M`, joint-final `s`, shifted
   vertex `b'`, isomorphism `φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b'`,
   final target cone `w_b'`, and target restriction edge `L₁` matching
   `representedEdge M.restriction ≫ φ`.
2. `degreeOne_unconditionalBoundaryAssembly` (arbitrary `i : ℕ`, no
   terminality) instantiates the full boundary comparison and exact lower marked
   restriction equality through `tAbs` via
   `CommonKanTriangle.exists_originalHemisphereBoundaryAssembly`.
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

set_option maxHeartbeats 2400000 in
/-- Unconditional moving `B(ℤ/2) → *` witness for arbitrary degree `i : ℕ`
(zero extra hypotheses, no terminality): produces a joint-final source `s`,
final target cone `w_b'`, isomorphism `φ : bσ ≅ b'`, and target restriction
edge `L₁` over `k₁'` matching `representedEdge M.restriction ≫ φ`. -/
theorem degreeOne_unconditionalShiftedRestrictionEdge (i : ℕ) :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    c ≫ productTranslationClass.hom ≠ c ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve (modelObject R.X) ⟶ boundarySlice e₁)
      (M : OriginalStrictHemisphereDiagram ambientTriangle p q i J')
      (s : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p q i))) ⟶
        fatHemisphereSourceInSlice e₁ i)
      (b' : (boundarySlice e₁) _⦋0⦌)
      (φ : HomotopyCategory.mk (strictChartVertex J' (strictHemisphereTarget p q i)) ≅
        HomotopyCategory.mk b')
      (k₁' : Edge (strictChartVertex J' (strictHemisphereSource p q i)) b')
      (w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice e₁ i)
      (L₁ : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e₁ i).left),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv
        (jointEnd e₁ i (strictChartVertex J' (strictHemisphereSource p q i)) s)) ∧
      HomotopyCategory.homMk (representedEdge M.restriction) ≫ φ.hom =
        HomotopyCategory.homMk k₁' ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased e₁ i)) ∧
      L₁ ≫ (fatHemisphereTargetInSlice e₁ i).hom = SSet.yonedaEquiv.symm k₁'.edge ∧
      stdSimplex.δ 1 ≫ L₁ = (s ≫ fatHemisphereRestrictionInSlice e₁ i).left ∧
      stdSimplex.δ 0 ≫ L₁ = w_b'.left := by
  intro R hp hq p q c
  let : Fibration p := hp
  let : Fibration q := hq
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve (modelObject R.X) ⟶ boundarySlice e₁ :=
    ambientSliceChart R.X ≫ typedSlicePullback R.jX F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := by
    dsimp only [J']
    rw [Category.assoc, Category.assoc, ambientProjection, hj, Category.comp_id]
  obtain ⟨M, _, _, _⟩ := exists_originalStrictHemisphereDiagram ambientTriangle p q i
    (ambientSliceChart R.X ≫ typedSlicePullback R.jX F) J' hJ'
  obtain ⟨s, b', φ, k₁', w_b', L₁, hs, hk₁', hw_b', hL₁, hδ₁, hδ₀⟩ :=
    R.exists_shiftedRestrictionEdge ambientTriangle i F Hc hHc J' hJ' M
  exact ⟨hmove, F, J', M, s, b', φ, k₁', w_b', L₁, ⟨Hc, hHc⟩, hJ',
    hs, hk₁', hw_b', hL₁, hδ₁, hδ₀⟩

set_option maxHeartbeats 2800000 in
/-- Unconditional moving `B(ℤ/2) → *` witness for
`CommonKanTriangle.exists_originalHemisphereBoundaryAssembly` at arbitrary
degree `i : ℕ` without terminality: discharges joint-cone finality,
invertibility of `γ`, equator evaluation isomorphism, the exact lower marked
restriction equality through `tAbs`, and the projected `B.boundary` unit
equation. -/
theorem degreeOne_unconditionalBoundaryAssembly (i : ℕ) :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    c ≫ productTranslationClass.hom ≠ c ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve (modelObject R.X) ⟶ boundarySlice e₁)
      (M : OriginalStrictHemisphereDiagram ambientTriangle p q i J'),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      ∃ (hJ' : J' ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F),
      ∀ (τ : SphereTruncation (overcategoryVertex ambientSecond) (i + 1))
        (P : BoundarySourceProduct e₁ τ)
        (υ : SphereTruncation (overcategoryVertex e₁) i)
        (B : OriginalTriangleBoundary ambientTriangle τ P υ
          (typedSlicePullback ambientFirst F))
        (sphere : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) (strictEvaluatedSphere q i)) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation))),
        let aσ := strictChartVertex J' (strictHemisphereSource p q i)
        let bσ := strictChartVertex J' (strictHemisphereTarget p q i)
        let cσ := strictChartVertex J' (strictSourceProduct p q i)
        let dσ := strictChartVertex J' (strictEvaluatedEquator p i)
        ∃ (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice e₁ i)
          (_hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e₁ i aσ s)))
          (_hγ : IsIso (fixedSphereTransportClass ambientTriangle p q i J' (P := P)
            M.product M.product_categorical s))
          (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
          (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
          (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
          (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice e₁ i)
          (tAbs t : fatHemisphereTargetInSlice e₁ i ⟶
            pointRepresentable (overcategoryVertex υ.evaluation))
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e₁ i τ P υ) M.restriction),
          let γ := fixedSphereTransportClass ambientTriangle p q i J' (P := P)
            M.product M.product_categorical s
          let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX F
          let η := transportMateComponent ambientTriangle p q i B CX (ambientBased F) J' hJ'
            sphere (asIso γ)
          categoricalEquivalences m.left ∧
          HasFixedSphereTransport ambientTriangle p q i J' M.product m s ∧
          HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
          nativeJoinedLeg e₁ i ≫ tAbs = evaluatedSphereToRepresentable e₁ i υ ∧
          thinToFatTargetInSlice e₁ i ≫ t = (targetRepresentableComparisonData e₁ i υ).val ∧
          projectedPointClass ambientProjection
              ((s ≫ fatHemisphereRestrictionInSlice e₁ i) ≫ tAbs) =
            projectedPointClass ambientProjection
              ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
          projectedPointClass ambientProjection
              ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
              HomotopyCategory.homMk (υ.unit.map ambientProjection) =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle p q (i := i) CX J' hJ').symm) ≫
              η.hom ≫
              (mapHomotopyCategory (typedSlicePullback ambientFirst F)).map sphere.hom ≫
              HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback ambientFirst F)) ≫
              HomotopyCategory.homMk B.boundary ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  intro R hp hq p q c
  let : Fibration p := hp
  let : Fibration q := hq
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve (modelObject R.X) ⟶ boundarySlice e₁ :=
    ambientSliceChart R.X ≫ typedSlicePullback R.jX F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := by
    dsimp only [J']
    rw [Category.assoc, Category.assoc, ambientProjection, hj, Category.comp_id]
  obtain ⟨M, _, _, _⟩ := exists_originalStrictHemisphereDiagram ambientTriangle p q i
    (ambientSliceChart R.X ≫ typedSlicePullback R.jX F) J' hJ'
  refine ⟨hmove, F, J', M, ⟨Hc, hHc⟩, hJ', fun τ P υ B sphere => ?_⟩
  obtain ⟨s, hs, hγ, equator, m, u, _, _, T, tAbs, t, _, W,
    hmCat, hTrans, _, _, _, huEq, htAbs, htNat, hLower, hUnit, _, _, _, hPrism⟩ :=
    R.exists_originalHemisphereBoundaryAssembly ambientTriangle i F ⟨Hc, hHc⟩ J' hJ' M
      υ B (ambientBased F) sphere
  exact ⟨s, hs, hγ, equator, m, u, T, tAbs, t, W,
    hmCat, hTrans, huEq, htAbs, htNat, hLower, hUnit, hPrism⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
