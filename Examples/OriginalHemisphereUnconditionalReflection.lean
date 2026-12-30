module

import all Examples.OriginalHemisphereUnconditionalAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereUnconditionalReflection

/-!
# Moving `B(ℤ/2) → *` witness for unconditional arbitrary-degree reflection in `Disc(spaces/x)`

Instantiates `CommonKanTriangle.exists_cartesianSource_originalHemisphereReflectedBoundary`
on the moving `B(ℤ/2) → *` model (`c ≫ productTranslationClass.hom ≠ c`) for
**arbitrary degree `i : ℕ`** without any terminality, `equator`-evaluation, or
lower-marked-restriction hypotheses, obtaining:

1. Canonical Cartesian-source `(T, B)` with `B.comparison = T.edge` and unique
   coherent mate component `η` across all Cartesian-source records `(T', B')`.
2. Unconditional lower marked restriction equality through `tAbs` and the
   projected `B.boundary` unit equation.
3. Intrinsic `0`-truncation localization units `(η₀, θ₀)` realizing `B.boundary`
   as the `0`-truncation of `(strictRestrictionEdge p q i).map CX`.
4. For every choice of `0`-truncation localization units `(η_u, θ_u)` on the
   strict hemisphere source and target, an arrow isomorphism
   `Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫` in
   `Disc(spaces.{0} / ambientVertex ambientBG)`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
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
local notation "⟪" e "⟫" => HomotopyCategory.homMk e

set_option maxHeartbeats 2800000 in
/-- Unconditional moving `B(ℤ/2) → *` witness for the reflected boundary
isomorphism in `Disc(spaces/x)` at **arbitrary degree `i : ℕ`** (no terminality,
no `equator` hypothesis, no `hLower` hypothesis). -/
theorem degreeOne_unconditionalCartesianSourceReflectedBoundary (i : ℕ) :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    c ≫ productTranslationClass.hom ≠ c ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (Hc : pullbackRightCylinder ambientFirst F)
      (J' : nerve (modelObject R.X) ⟶ boundarySlice e₁)
      (M : OriginalStrictHemisphereDiagram ambientTriangle p q i J'),
      (∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
        (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)) ∧
      ∃ (hJ' : J' ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F),
      ∀ (τ : SphereTruncation (overcategoryVertex ambientSecond) (i + 1))
        (P : BoundarySourceProduct e₁ τ)
        (υ : SphereTruncation (overcategoryVertex e₁) i)
        (_hθ : IsLocalizationMorphism
          (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
          (SSet.yonedaEquiv.symm
            (originalSphereUnit τ (typedSlicePullback ambientFirst F)).edge))
        (sphere : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) (strictEvaluatedSphere q i)) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation))),
        let aσ := strictChartVertex J' (strictHemisphereSource p q i)
        let bσ := strictChartVertex J' (strictHemisphereTarget p q i)
        let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX F
        let F_pb := typedSlicePullback ambientFirst F
        ∃ (T : OriginalCartesianSourceClass ambientFirst F Hc
            ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
            (ambientProjection.app _ (overcategoryVertex P.evaluation))
            (originalProductCartesianSquare ambientTriangle P))
          (B : OriginalTriangleBoundary ambientTriangle τ P υ F_pb)
          (_hB : B.comparison = T.edge)
          (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice e₁ i)
          (_hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e₁ i aσ s)))
          (_hγ : IsIso (fixedSphereTransportClass ambientTriangle p q i J' (P := P)
            M.product M.product_categorical s))
          (T_tgt : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice e₁ i)
          (tAbs t : fatHemisphereTargetInSlice e₁ i ⟶
            pointRepresentable (overcategoryVertex υ.evaluation)),
          let γ := fixedSphereTransportClass ambientTriangle p q i J' (P := P)
            M.product M.product_categorical s
          let η := transportMateComponent ambientTriangle p q i B CX (ambientBased F) J' hJ'
            sphere (asIso γ)
          (∀ (T' : OriginalCartesianSourceClass ambientFirst F Hc
              ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
              (ambientProjection.app _ (overcategoryVertex P.evaluation))
              (originalProductCartesianSquare ambientTriangle P))
            (B' : OriginalTriangleBoundary ambientTriangle τ P υ F_pb),
            B'.comparison = T'.edge →
            transportMateComponent ambientTriangle p q i B' CX (ambientBased F) J' hJ'
              sphere (asIso γ) = η) ∧
          projectedPointClass ambientProjection
              ((s ≫ fatHemisphereRestrictionInSlice e₁ i) ≫ tAbs) =
            projectedPointClass ambientProjection
              ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ tAbs) ∧
          projectedPointClass ambientProjection
              ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ t) ≫
              ⟪υ.unit.map ambientProjection⟫ =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle p q (i := i) CX J' hJ').symm) ≫
              η.hom ≫ (mapHomotopyCategory F_pb).map sphere.hom ≫
              ⟪originalSphereUnit τ F_pb⟫ ≫
              ⟪B.boundary⟫ ∧
          (∃ (s_src : Edge (ambientProjection.app _ (overcategoryVertex P.evaluation))
                (strictChartVertex CX (strictHemisphereSource p q i)))
            (t_src : Edge (ambientProjection.app _ (overcategoryVertex υ.evaluation))
                (strictChartVertex CX (strictHemisphereTarget p q i)))
            (η₀ : Edge (strictChartVertex CX (strictHemisphereSource p q i))
                (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)))
            (θ₀ : Edge (strictChartVertex CX (strictHemisphereTarget p q i))
                (ambientProjection.app _ υ.object)),
            IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
            IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm η₀.edge) ∧
            IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm θ₀.edge) ∧
            ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
            ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map ambientProjection⟫ ∧
            ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫) ∧
          ∀ {A' B' : (pointSlice spaces.{0} (ambientVertex ambientBG)) _⦋0⦌}
            (η_u : Edge (strictChartVertex CX (strictHemisphereSource p q i)) A')
            (θ_u : Edge (strictChartVertex CX (strictHemisphereTarget p q i)) B')
            (hη_u : IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm η_u.edge))
            (hθ_u : IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm θ_u.edge)),
            let hA' : IsTruncatedObject 0 A' :=
              ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
            let hB' : IsTruncatedObject 0 B' :=
              ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
            ∃ (δ : Edge A' B')
              (s' : Edge (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)) A')
              (t' : Edge (ambientProjection.app _ υ.object) B'),
              IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
              ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ_u⟫ ∧
              ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
              Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) := by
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
  refine ⟨hmove, F, Hc, J', M, hHc, hJ', fun τ P υ hθ sphere => ?_⟩
  exact R.exists_cartesianSource_originalHemisphereReflectedBoundary ambientTriangle i F
    ⟨Hc, hHc⟩ J' hJ' M υ F Hc hHc hθ (ambientBased F) sphere

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
