module

import HigherToposTheory.Chapter7.RationalChartCounitGluing
import HigherToposTheory.Chapter7.SaturatedChartCounit
import all HigherToposTheory.Chapter7.ProperTopologicalMaps
import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.CalibratedValuationSheafCounit
import HigherToposTheory.Chapter7.PointChartPullbackReadback
import all HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms
import all Examples.CalibratedValuativeQuotient
import all Examples.RationalFractionSpectrum

/-!
# Compact-open inverse image on the two-point 2-adic product spectrum

The first and second projections give distinct actual calibrated valuations.
The rational domain with denominator (1,0) separates the two spectrum points
and witnesses the compact-open comparison for the calibrated map.
-/

open CategoryTheory Filter Opposite SSet Set TopCat Topology TopologicalSpace
open HigherToposTheory HigherToposTheory.BoundedSpectrum
open HigherToposTheory.CalibratedValuativeQuotient
open HigherToposTheory.CalibratedValuationSpectrumExamples
open HigherToposTheory.SpectralQuotientSheafDescent
open scoped Simplicial NNReal

namespace HigherToposTheory.CalibratedProductInverseImage.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := ℚ_[2]
private abbrev A := K × K
private abbrev laws := HigherToposTheory.RationalFractionSpectrum.Examples.padicLaws
private abbrev integral := HigherToposTheory.CalibratedValuativeQuotient.Examples.integral
private abbrev norm_comparisons :=
  HigherToposTheory.CalibratedValuativeQuotient.Examples.norm_comparisons

private def projection (b : Bool) : A →+* K :=
  b.rec (RingHom.fst K K) (RingHom.snd K K)

private abbrev v (b : Bool) : AddValuation A (WithTop ℤ) := rawValuation.comap (projection b)

private def data : CalibrationData v (diagonal K) nnNormHom (productControl laws) where
  π := twoUnit
  small := two_small
  u _ := 1
  parameter_value b := by cases b <;> exact rawValuation_two
  balls_open b g := by
    cases b
    · exact (raw_balls_open g).preimage continuous_fst
    · exact (raw_balls_open g).preimage continuous_snd
  parameter_nilpotent := product_tendsto
  Aplus := integral.prod integral
  base_integral a ha := by
    change (0 : WithTop ℤ) ≤ rawValuation a ∧ (0 : WithTop ℤ) ≤ rawValuation a
    have h := (norm_comparisons 1 a).2 (by simpa only [norm_one] using
      (show ‖a‖ ≤ 1 from NNReal.coe_le_coe.mpr ha))
    rw [rawValuation.map_one] at h
    exact ⟨h, h⟩
  integral_bound b a ha := by
    change (0 : WithTop ℤ) ≤ rawValuation a.1 ∧ (0 : WithTop ℤ) ≤ rawValuation a.2 at ha
    cases b
    · exact ha.1
    · exact ha.2
  metric_control := dist_eq_norm
  control_one := by change ‖(1 : A)‖ ≤ 1; exact norm_one.le
  inverse_bound := by
    change max ‖(↑twoUnit⁻¹ : K)‖ ‖(↑twoUnit⁻¹ : K)‖ ≤ ‖(↑twoUnit⁻¹ : K)‖
    rw [max_self]
  parameter_bound := by
    change max ‖(↑twoUnit : K)‖ ‖(↑twoUnit : K)‖ ≤ ‖(↑twoUnit⁻¹ : K)‖⁻¹
    rw [max_self]
    exact padic_unit_bound

private abbrev Y := ProductPoints laws

private theorem calibratedMap_left : data.point false = leftPoint laws :=
  data.point_eq_of_realized false _ (fun _ _ h ↦ raw_order h)

private theorem calibratedMap_right : data.point true = rightPoint laws :=
  data.point_eq_of_realized true _ (fun _ _ h ↦ raw_order h)

private theorem calibratedMap_eq_product_homeo (b : Bool) : data.point b = product_homeo laws b := by
  cases b
  · exact calibratedMap_left
  · exact calibratedMap_right

private instance : DiscreteTopology Y := (product_homeo laws).symm.isEmbedding.discreteTopology

private def calibratedMap : C(Bool, Y) :=
  ⟨data.point, continuous_of_discreteTopology⟩

private abbrev p := SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{0, 1} calibratedMap)

private def leftOpen : Opens (ULift.{1} Y) :=
  ⟨{ULift.up (leftPoint laws)}, isOpen_discrete _⟩

/-- The sheafification unit on the preimage Kan extension is invertible on
compact opens of the genuine two-point calibrated product. The coefficient
sheaf detects the two distinct calibrated points. -/
private theorem calibratedProduct_sheafification_unit_moving :
    data.point false ≠ data.point true ∧
      ULift.up (data.point false) ∈ leftOpen ∧ ULift.up (data.point true) ∉ leftOpen ∧
      IsIso ((mapHomotopyCategory ((MonoidalClosed.pre (compactOpensInclusion (ULift.{1} Bool))).app
        spaces.{0})).map ((preimageSheafificationAdjunction (X := TopCat.of (ULift.{1} Bool))).unit.app
          (HomotopyCategory.mk ((presheafInverseImage p).app (op ⦋0⦌) (openSubterminal leftOpen).val)))) := by
  rw [calibratedMap_left, calibratedMap_right]
  refine ⟨left_ne_right laws, Set.mem_singleton _, ?_, ?_⟩
  · exact fun h ↦ (left_ne_right laws) (congrArg ULift.down (Set.mem_singleton_iff.1 h)).symm
  · let e : ULift.{1} Bool ≃ₜ ULift.{1} Y :=
      Homeomorph.ulift.trans ((product_homeo laws).trans Homeomorph.ulift.symm)
    have hp (x : ULift.{1} Bool) : p x = e x :=
      congrArg ULift.up (calibratedMap_eq_product_homeo x.down)
    have hg (x : ULift.{1} Bool) : e.symm (p x) ⤳ x := by
      rw [hp, e.symm_apply_apply]
    exact isIso_preimageSheafification_unit p e.symm hg
      (fun y ↦ (hp (e.symm y)).trans (e.apply_symm_apply y)) (openSubterminal leftOpen)

private abbrev productMap := SpectralValuativeQuotient.nativeMap calibratedMap

private def productChart : Opens Bool :=
  ⟨{false}, isOpen_discrete _⟩

/-- The chosen domain is the literal rational inequality with denominator
(1,0) and numerator 1. -/
private theorem productChart_eq_rational :
    (productChart : Set Bool) =
      RationalValuationTopology.domain v (1, 0) [1] := by
  ext b
  cases b
  · have hden : v false (1, 0) = 0 := rawValuation.map_one
    simp [productChart, RationalValuationTopology.domain, hden]
  · have hden : v true (1, 0) = ⊤ := rawValuation.map_zero
    simp [productChart, RationalValuationTopology.domain, hden]

private def productAdjunction :
    mapHomotopyCategory (spaceReadbackInverseImage productMap) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage productMap) :=
  (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} calibratedMap)).nonempty_adjunction.some

/-- On the actual two-point calibrated spectrum, the rational subterminal
moves between the two raw valuations. Its counit is invertible and the
canonical readback cone at that rational domain is colimiting. -/
private theorem calibratedProduct_counit_readback_moving :
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
    IsCompact (productChart : Set Bool) ∧ false ∈ productChart ∧ true ∉ productChart ∧
      IsIso (productAdjunction.counit.app (HomotopyCategory.mk F)) ∧
      IsColimitDiagram (spaceDirectImageReadback productMap productChart F) := by
  dsimp only
  let U := Homeomorph.ulift.{1, 0}.opensCongr.symm productChart
  let F := openSubterminal U
  have hinj : Function.Injective calibratedMap := fun x y h ↦
    (product_homeo laws).injective ((calibratedMap_eq_product_homeo x).symm.trans
      (h.trans (calibratedMap_eq_product_homeo y)))
  have hc : IsClosedMap productMap := fun _ _ ↦ isClosed_discrete _
  have hc' : IsClosedMap (uliftContinuousMap.{0, 1} calibratedMap) := fun _ _ ↦ isClosed_discrete _
  have hε : IsIso (productAdjunction.counit.app (HomotopyCategory.mk F)) := by
    apply (isIso_counit_openSubterminal_iff (uliftContinuousMap.{0, 1} calibratedMap)
      hc' productAdjunction U).2
    intro x y hp hx
    exact (ULift.ext (hinj (congrArg ULift.down hp))) ▸ hx
  have hSat : IsWideNeighborhood productMap productChart productChart := by
    rintro x ⟨y, hy, h⟩
    exact hinj h ▸ hy
  refine ⟨isCompact_singleton, Set.mem_singleton _, ?_, hε, ?_⟩
  · simp [productChart]
  · exact spaceDirectImageReadback_of_isIso_counit productMap productChart productAdjunction F
      ((isColimitDiagram_spaceDirectImageReadback_iff productMap productChart hc _).2
        (isColimitDiagram_spaceWideNeighborhoodReadback_saturated productMap productChart hSat _)) hε

/-- The prescribed unit at the left rational open is the actual mixed
restriction. Its preimage contains the first raw point and omits the second. -/
private theorem calibratedProduct_presheaf_unit_mixed :
    let B := (openSubterminal leftOpen).val
    let j := preimageOpens p.hom
    let G := (functionSpaceVertexEquiv _ spaces.{0}).symm
      ((preimageCollageExtension p).app (op ⦋0⦌) B)
    ULift.up false ∈ j leftOpen ∧ ULift.up true ∉ j leftOpen ∧
      (((prescribedPresheafInverseImageUnit p).component B).map
        (evalAtVertex (posetOpVertex leftOpen) spaces.{0})).edge =
      ((nerve.edgeMk ((homOfLE
        (MonotoneCollage.target_le_source.2 (le_refl (j leftOpen)))).op)).map G).edge := by
  dsimp only
  refine ⟨?_, ?_, prescribedPresheafInverseImageUnit_eval p _ leftOpen⟩
  · change ULift.up (data.point false) ∈ leftOpen
    exact calibratedProduct_sheafification_unit_moving.2.1
  · change ULift.up (data.point true) ∉ leftOpen
    exact calibratedProduct_sheafification_unit_moving.2.2.1

private theorem calibratedProduct_pullback_fullyFaithful :
    SimplicialMap.IsFullyFaithful (sheafPullback p.hom) := by
  let e : Bool ≃ₜ Y := product_homeo laws
  have he : uliftContinuousMap.{0, 1} (e : C(Bool, Y)) = p.hom :=
    ContinuousMap.ext fun x ↦ congrArg ULift.up (calibratedMap_eq_product_homeo x.down).symm
  rw [← he]
  exact ((CellLikeFiberVsToposComparison.isToposCellLikeMap_iff _).1
    (CellLikeFiberVsToposComparison.isToposCellLikeMap_of_homeomorph e)).2

/-- The composite adjunction unit is invertible on the subterminal of the
left-hand spectrum point. Its transport is the actual chosen unit. -/
private theorem calibratedProduct_composite_unit_moving :
    let B := HomotopyCategory.mk (openSubterminal leftOpen)
    let adj := (sheafPullback_isLeftAdjoint p.hom).nonempty_adjunction.some
    ULift.up (data.point true) ∉ leftOpen ∧
    IsIso ((compositeSheafInverseImageAdjunction p).unit.app B) ∧
    (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map (adj.unit.app B) =
      (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map
        ((compositeSheafInverseImageAdjunction p).unit.app B) ≫
      (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map
        ((mapHomotopyCategory (sheafDirectImage p.hom spaces.{0})).map
          (((compositeSheafInverseImageAdjunction p).leftAdjointUniq adj).hom.app B)) := by
  dsimp only
  exact ⟨calibratedProduct_sheafification_unit_moving.2.2.1,
    isIso_compositeSheafInverseImageAdjunction_unit p calibratedProduct_pullback_fullyFaithful _,
    compositeSheafInverseImage_unit_transport p _ _⟩

/-- The left-hand open of the rank-one spectrum is a proper neighborhood of
the compact rational domain's image. Its stage is retained in the collage. -/
private theorem calibratedProduct_collage_readback_moving :
    ∃ V : RankOneImageNeighborhoods productMap productChart,
      data.point true ∉ V.val ∧
      (simplicialRightConeDiagram.app _ ≫ preimageCollageReadbackCone productMap productChart).app
        (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op V))) =
          posetOpVertex (MonotoneCollage.source
            (Homeomorph.ulift.{1, 0}.opensCongr.symm V.val)) ∧
      let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
      preimageCollageReadbackCone productMap productChart ≫
          MonotoneCollage.collapseNerve (liftedPreimageOpens productMap) ≫ sheafDiagram F =
        spaceDirectImageReadback productMap productChart F := by
  let V : Opens Y := ⟨{leftPoint laws}, isOpen_discrete _⟩
  have hV : productMap '' (productChart : Set Bool) ⊆ (V : Set Y) := by
    rintro _ ⟨b, hb, rfl⟩
    have h : b = false := Set.mem_singleton_iff.1 hb
    subst b
    exact Set.mem_singleton_iff.2 calibratedMap_left
  refine ⟨⟨V, hV⟩, ?_, preimageCollageReadbackCone_stage _ _ _,
    preimageCollageReadbackCone_collapse _ _ _⟩
  exact fun h ↦ left_ne_right laws ((Set.mem_singleton_iff.1 h).symm.trans calibratedMap_right)

/-- The general comparison supplies the readback of the chosen pullback on
the proper rational domain. The two canonical cones for its moving
subterminal detect the evaluation of the actual counit. -/
private theorem calibratedProduct_compact_counit_readback_moving :
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
    (productChart : Set Bool) = RationalValuationTopology.domain v (1, 0) [1] ∧
      false ∈ productChart ∧ true ∉ productChart ∧
      IsColimitDiagram (spaceDirectImageReadback productMap productChart F) ∧
      IsIso ((mapHomotopyCategory
        (sheafEvaluation spaces.{0} (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart))).map
        (productAdjunction.counit.app (HomotopyCategory.mk F))) := by
  dsimp only
  let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
  let e : Bool ≃ₜ Y := product_homeo laws
  have hp (x : Bool) : productMap x = e x := calibratedMap_eq_product_homeo x
  have hg (x : Bool) : e.symm (productMap x) ⤳ x := by rw [hp, e.symm_apply_apply]
  have hs (y : Y) : productMap (e.symm y) = y := (hp (e.symm y)).trans (e.apply_symm_apply y)
  have h := calibratedProduct_counit_readback_moving
  have hSource := isColimitDiagram_spaceDirectImageReadback_pullback productMap productChart
    e.symm hg hs calibratedProduct_pullback_fullyFaithful h.1
    ((spaceReadbackDirectImage productMap).app (op ⦋0⦌) F)
  have hTarget := h.2.2.2.2
  exact ⟨productChart_eq_rational, h.2.1, h.2.2.1, hTarget,
    isIso_spaceReadbackCounit_sheafEvaluation_of_readback productMap productChart productAdjunction
      calibratedProduct_pullback_fullyFaithful F hSource hTarget⟩

private theorem productRationalTopology :
    (inferInstance : TopologicalSpace Bool) = RationalValuationTopology.rationalTopology v := by
  have hAdmits (d : A) : RationalValuationTopology.Admits d [1] :=
    RationalValuationTopology.admits_unit (e := 1) (by simp)
  have hLeft := RationalValuationTopology.isOpen_domain v (hAdmits (1, 0))
  rw [← productChart_eq_rational] at hLeft
  have hRight : RationalValuationTopology.domain v (0, 1) [1] = {true} := by
    ext b
    cases b
    · have hd : v false (0, 1) = ⊤ := rawValuation.map_zero
      simp [RationalValuationTopology.domain, hd]
    · have hd : v true (0, 1) = 0 := rawValuation.map_one
      simp [RationalValuationTopology.domain, hd]
  have hopen := RationalValuationTopology.isOpen_domain v (hAdmits (0, 1))
  rw [hRight] at hopen
  exact (DiscreteTopology.eq_bot (α := Bool)).trans
    (eq_bot_of_singletons_open (fun b ↦ Bool.rec hLeft hopen b)).symm

private theorem productRealize (y : Y) : ∃ b : Bool, (v b).IsEquiv (data.rankOneRepresentative y) := by
  obtain ⟨b, hb⟩ := (product_homeo laws).surjective y
  rw [← hb, ← calibratedMap_eq_product_homeo]
  refine ⟨b, (additive_isEquiv_iff_le _ _).2 fun a c ↦ ?_⟩
  rw [data.rankOneRepresentative_le_iff]
  cases b
  · rw [calibratedMap_left]
    exact norm_comparisons a.1 c.1
  · rw [calibratedMap_right]
    exact norm_comparisons a.2 c.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Readback on all rational tests of an actual product chart follows from
the neighborhoods of its literal image. -/
private theorem calibratedProduct_rationalTraceReadback (U : Opens (TopCat.of Bool))
    (F : (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) _⦋0⦌) :
    ∀ d bs (ha : RationalValuationTopology.Admits d bs),
      CalibrationData.rationalOpen (v := v) productRationalTopology d bs ha ≤ U →
        IsColimitDiagram (data.spaceRationalWideningTraceReadback productRationalTopology U d bs ha F) := by
  intro d bs ha hle
  let q := openChartMap (SpectralValuativeQuotient.nativeMap (data.pointMap productRationalTopology)) U
  let V := (Opens.map U.inclusion').obj (CalibrationData.rationalOpen productRationalTopology d bs ha)
  have hq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    have h' : productMap x.val = productMap y.val := congrArg Subtype.val h
    exact (product_homeo laws).injective ((calibratedMap_eq_product_homeo x.val).symm.trans
      (h'.trans (calibratedMap_eq_product_homeo y.val)))
  have hU : IsCompact (U : Set Bool) := (Set.toFinite _).isCompact
  let : CompactSpace ↑((Opens.toTopCat (TopCat.of Bool)).obj U) := isCompact_iff_compactSpace.mp hU
  have hc : IsClosedMap q := q.hom.continuous.isClosedMap
  have hSat : IsWideNeighborhood q V V := by
    rintro x ⟨y, hy, h⟩
    exact hq h ▸ hy
  apply (data.isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage
    productRationalTopology productRealize U d bs ha F hU hle).2
  let F' := spaceChartRestriction (C := spaces.{0}) U F
  exact (isColimitDiagram_spaceDirectImageReadback_iff q V hc F').2
    (isColimitDiagram_spaceWideNeighborhoodReadback_saturated q V hSat F')

set_option backward.isDefEq.respectTransparency false in
/-- The left rational subterminal separates the two original valuations.
On each actual product chart, the family of colimiting rational trace cones
detects the actual counit of its restriction. -/
private theorem calibratedProduct_openChart_counit_moving (U : Opens (TopCat.of Bool)) :
    let q := openChartMap (SpectralValuativeQuotient.nativeMap (data.pointMap productRationalTopology)) U
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
    let adj := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} q.hom)).nonempty_adjunction.some
    false ∈ productChart ∧ true ∉ productChart ∧
      IsIso (adj.counit.app (HomotopyCategory.mk (spaceChartRestriction U F))) := by
  dsimp only
  refine ⟨Set.mem_singleton _, Bool.noConfusion ∘ Set.mem_singleton_iff.1, ?_⟩
  apply (data.isIso_spaceChartCounit_iff_rationalWideningTraceReadback productRationalTopology
    productRealize (hasCoveringDimLE_zero_of_discrete Y) U (Set.toFinite _).isCompact
    (fun _ _ _ _ ↦ (Set.toFinite _).isCompact) _ _).2
  exact calibratedProduct_rationalTraceReadback _ _

private def rationalCoverDenominator : Bool → A := Bool.rec (1, 0) (0, 1)

private theorem rationalCoverAdmits (b : Bool) :
    RationalValuationTopology.Admits (rationalCoverDenominator b) [1] :=
  RationalValuationTopology.admits_unit (e := 1) (by simp)

private theorem rationalCover_domain (b : Bool) :
    RationalValuationTopology.domain v (rationalCoverDenominator b) [1] = {b} := by
  cases b
  · exact productChart_eq_rational.symm
  · ext x
    cases x
    · have h : v false (0, 1) = ⊤ := rawValuation.map_zero
      simp [rationalCoverDenominator, RationalValuationTopology.domain, h]
    · have h : v true (0, 1) = 0 := rawValuation.map_one
      simp [rationalCoverDenominator, RationalValuationTopology.domain, h]

private abbrev coverChart : Opens (TopCat.of Bool) := ⊤

private abbrev coverMap :=
  openChartMap (SpectralValuativeQuotient.nativeMap (data.pointMap productRationalTopology)) coverChart

private abbrev coverOpen (b : Bool) := (Opens.map coverChart.inclusion').obj
  (CalibrationData.rationalOpen (v := v) productRationalTopology (rationalCoverDenominator b)
    [1] (rationalCoverAdmits b))

private def coverAdjunction :
    mapHomotopyCategory (spaceReadbackInverseImage coverMap) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage coverMap) :=
  (sheafPullback_isLeftAdjoint _).nonempty_adjunction.some

private def coverMemberAdjunction (b : Bool) :
    mapHomotopyCategory (spaceReadbackInverseImage (openChartMap coverMap (coverOpen b))) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage (openChartMap coverMap (coverOpen b))) :=
  (sheafPullback_isLeftAdjoint _).nonempty_adjunction.some

private theorem coverMap_injective : Function.Injective coverMap := by
  intro x y h
  apply Subtype.ext
  have h' : data.point x.val = data.point y.val := congrArg Subtype.val h
  exact (product_homeo laws).injective ((calibratedMap_eq_product_homeo x.val).symm.trans
    (h'.trans (calibratedMap_eq_product_homeo y.val)))

set_option backward.isDefEq.respectTransparency false in
private theorem coverMember_counit_isIso (b : Bool)
    (F : (sheavesOfSpace (ULift.{1} ↑((Opens.toTopCat _).obj (coverOpen b))) spaces.{0} :
      SSet.{1}).HomotopyCategory) :
    IsIso ((coverMemberAdjunction b).counit.app F) := by
  let q := openChartMap coverMap (coverOpen b)
  have hi : Function.Injective q := by
    intro x y h
    exact Subtype.ext (coverMap_injective (congrArg Subtype.val h))
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let e := (Equiv.ofBijective q ⟨hi, hs⟩).toHomeomorphOfContinuousClosed
    q.hom.continuous (fun _ _ ↦ isClosed_discrete _)
  let e' := Homeomorph.ulift.{1, 0}.trans (e.trans Homeomorph.ulift.{1, 0}.symm)
  have he : uliftContinuousMap.{0, 1} q.hom = (e' : C(_, _)) := by ext x; rfl
  have hcat : SSet.categoricalEquivalences (spaceReadbackDirectImage q) := by
    change SSet.categoricalEquivalences (sheafDirectImage (uliftContinuousMap.{0, 1} q.hom) spaces.{0})
    rw [he]
    exact ProperTopologicalMaps.categoricalEquivalences_sheafDirectImage_of_homeomorph e'
  have : (mapHomotopyCategory (spaceReadbackDirectImage q)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hcat).isEquivalence_mapHomotopyCategory
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Two proper rational opens cover the literal two-point chart. Each retains
a different projection valuation, and their actual counits glue for the
left rational subterminal. -/
private theorem calibratedProduct_rationalCover_counit_moving :
    (∀ b c : Bool, (⟨c, trivial⟩ : coverChart) ∈ coverOpen b ↔ c = b) ∧
      IsIso (coverAdjunction.counit.app (HomotopyCategory.mk
        (spaceChartRestriction coverChart
          (openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart))))) := by
  refine ⟨fun b c ↦ ?_, ?_⟩
  · change c ∈ RationalValuationTopology.domain v (rationalCoverDenominator b) [1] ↔ c = b
    rw [rationalCover_domain]
    exact Set.mem_singleton_iff
  · have hCover (x : coverChart) :
        ∃ b, x.val ∈ RationalValuationTopology.domain v (rationalCoverDenominator b) [1] :=
      ⟨x.val, (rationalCover_domain x.val).symm ▸ Set.mem_singleton x.val⟩
    have hSat (b : Bool) : IsWideNeighborhood coverMap (coverOpen b) (coverOpen b) := by
      rintro x ⟨y, hy, h⟩
      exact coverMap_injective h ▸ hy
    apply (data.isIso_calibratedChartCounit_iff_of_saturatedRationalCover productRationalTopology
      coverChart isCompact_univ rationalCoverDenominator (fun _ ↦ [1]) rationalCoverAdmits
      hCover _ hSat coverAdjunction coverMemberAdjunction).2
    intro b
    exact coverMember_counit_isIso b _

private theorem coverOpen_image_open (b : Bool) :
    IsOpen (coverMap '' (coverOpen b : Set ↑((Opens.toTopCat (TopCat.of Bool)).obj coverChart))) :=
  isOpen_discrete _

set_option backward.isDefEq.respectTransparency false in
/-- Each rational open of the two-point cover has a genuinely moving
saturation and one of the original rational widenings attains its trace. -/
private theorem calibratedProduct_saturatedHull_moving (b : Bool) :
    let H := saturatedOpenHull coverMap (coverOpen b) (coverOpen_image_open b)
    (∀ c : Bool, (⟨c, trivial⟩ : coverChart) ∈ H ↔ c = b) ∧
    ∃ n : ℕ, 0 < n ∧ (Opens.map coverChart.inclusion').obj
      (data.rationalWidening productRationalTopology (rationalCoverDenominator b) [1]
        (rationalCoverAdmits b) n) = H := by
  dsimp only
  have he : saturatedOpenHull coverMap (coverOpen b) (coverOpen_image_open b) = coverOpen b := by
    refine le_antisymm ?_ (le_saturatedOpenHull coverMap (coverOpen b) (coverOpen_image_open b))
    rintro x ⟨y, hy, he⟩
    exact coverMap_injective he ▸ hy
  refine ⟨fun c ↦ ?_, ?_⟩
  · rw [he]
    exact calibratedProduct_rationalCover_counit_moving.1 b c
  · obtain ⟨n, hn, hSet⟩ := (data.isOpen_relativeImage_iff_exists_rationalWidening_trace_eq_saturation
      productRationalTopology productRealize coverChart isCompact_univ (rationalCoverAdmits b)
      le_top).1 (coverOpen_image_open b)
    exact ⟨n, hn, Opens.ext hSet⟩

end

end HigherToposTheory.CalibratedProductInverseImage.Examples
