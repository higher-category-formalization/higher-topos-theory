module

import all Examples.OriginalHemisphereRetainedCylinder
import all HigherToposTheory.Chapter6.OriginalHemisphereJointCylinder

/-! Joint transport for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve BifibrantSliceMappingComparison CartesianMonoidalCategory

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 3200000 in
/-- The two legs move with the same apex in the degree-one example. The
nonzero winding translation changes the class of their strict comparison. -/
theorem degreeOne_jointCylinder :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p' := modelMap R.p
    let q' := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{0}) R.target)
    let : Fibration (p' ≫ q') := (fibration_iff _).2 ((fibrations SSet.{0}).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
    let A := (kanPostcompose (p' ≫ q')).obj (strictHemisphereSource p' q' 0)
    let family := strictSphereEnriched p' q' A 0 (fst _ (Δ[0] : SSet.{0})) rfl
    let cone := coherentFamilyCone (A := A) (C := midBoundaryObj q') CZ
      ((pointRelabel ▷ Sphere.{1} 0) ≫ liftEnrichedFamily (equatorUniverseIso 1) family)
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    let e := triangleEdgeInSlice ambientTriangle
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0)
      (U : (Δ[1] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
      (T : (Δ[2] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
      (G : fatJoin (Δ[0] : SSet.{1}) (Sphere 0) ⊗ coherentIso.{1} ⟶ D),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      c ≫ productTranslationClass.hom ≠ c ∧
      (∃ w : identitySphereLeg p' q' 0 ≫ normalizedSphereEvaluation q' 0 = (universalLast p' q' 0).left ≫ p',
        pullback.lift _ _ w = (strictSourcePullbackComparison p' q' 0).left ∧
        trivialFibrations SSet.{0} (pullback.lift _ _ w)) ∧
      transportEnd _ coherentIso.x₀ ≫ U = (strictSliceNerveEdge (universalLast p' q' 0)).val ≫ CZ ∧
      transportEnd _ coherentIso.x₀ ≫ G = cone ∧
      (fatJoinInl _ (Sphere 0) ▷ coherentIso.{1}) ≫ G =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{1}) ≫ U ∧
      transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e (strictChartVertex J' sourceTest) ∧
      (fatJoin.map (𝟙 _) (sphereLast 0) ▷ coherentIso.{1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{1}) ≫
          (fatLastTriangle ▷ coherentIso.{1}) ≫ T ∧
      transportEnd _ coherentIso.x₁ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex ambientSecond) : Sphere 0 ⟶ D) _
          (sphereCoordinate e 0 _ s)).val := by
  intro R hp hq p' q' CZ hpq A family cone c e D
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj, Category.comp_id]
  let J'R : nerve (modelObject R.X) ⟶ boundarySlice e := J'
  have hJ'R : J'R ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J' (strictHemisphereSource p' q' 0) = strictChartVertex J' sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex J'R (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J' sourceTest := same modelMap_identity modelMap_terminal
  have h := R.exists_originalHemisphereJointCylinder ambientTriangle 0 F Hc hHc J'R hJ'R
  dsimp only at h
  rw [ha] at h
  obtain ⟨_, U, _, T, G, s, hj, hu, hap, _, _, _, _, ht, _, _, hg, _, hstart, hend, hrest⟩ := h
  exact ⟨F, J', s, U, T, G, ⟨Hc, hHc⟩, hJ', hrest, hmove, hj, hu, hstart, hap, ht, hg, hend⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
