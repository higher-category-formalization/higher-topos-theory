module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.CalibratedValuationSheafCounit
import HigherToposTheory.Chapter7.CalibratedValuationCellLike
import HigherToposTheory.Chapter7.CoherentSpaceProperMaps
import HigherToposTheory.Chapter7.GaussPolynomialCompletion
import HigherToposTheory.Chapter7.PointFiberSheafCounit
import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.ClosedPointSheafBaseChange
import HigherToposTheory.Chapter7.SpaceRationalChartReadback
import HigherToposTheory.Chapter7.PointChartPullbackReadback
import HigherToposTheory.Chapter7.SaturatedChartCounit
import HigherToposTheory.Chapter7.SpectralValuativeCellLike
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import all HigherToposTheory.Chapter7.GaussInfinityValuationErratum

/-!
# A moving counit on the bounded Gauss fiber

On the bounded Gauss fiber of the 2-adic Tate disk, the rank-one Gauss point belongs
to the rational open `|T| ≥ 1`, while the bounded origin refinement is excluded.
Both carry the same calibrated seminorm. The space-valued counit for the calibrated
point map is therefore invertible on the whole-fiber subterminal and fails to be
invertible on the subterminal of this rational open. The same behavior is detected by
the actual counit after passing to the point square over the Gauss seminorm.
-/

open CategoryTheory Set Topology TopologicalSpace SSet NNReal
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory HigherToposTheory.BoundedSpectrum
open HigherToposTheory.CalibratedValuativeQuotient HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.GaussInfinityValuationErratum HigherToposTheory.GaussPolynomialCompletion
open HigherToposTheory.NormalizedRealCoarsening HigherToposTheory.RationalValuationTopology
open scoped Simplicial

namespace HigherToposTheory.CalibratedValuationSheafCounit.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Fiber := BoundedGaussFiber 2

private abbrev valuation (x : Fiber) := fiberValuation 2 x.val

private def calibration :
    CalibrationData valuation (scalar 2) nnNormHom (normControl 2) where
  π := pUnit 2
  small := p_nnNorm_lt_one 2
  u _ := lexUnit
  parameter_value x := fiberValuation_pUnit 2 x.val
  balls_open x := fiberValuation_balls_open 2 x.val
  parameter_nilpotent := scalar_p_nilpotent 2
  Aplus := powerBoundedSubring 2
  base_integral a ha := by
    rw [mem_powerBoundedSubring, norm_C]
    exact_mod_cast ha
  integral_bound x := x.property
  metric_control := dist_eq_norm
  control_one := (mem_powerBoundedSubring 2 1).mp (powerBoundedSubring 2).one_mem
  inverse_bound := by
    change ‖scalar 2 ((pUnit 2)⁻¹ : ℚ_[2])‖ ≤ ‖((pUnit 2)⁻¹ : ℚ_[2])‖
    rw [norm_C]
  parameter_bound := by
    change ‖scalar 2 (pUnit 2 : ℚ_[2])‖ ≤ (‖((pUnit 2)⁻¹ : ℚ_[2])‖ : ℝ)⁻¹
    rw [norm_C, norm_inv, inv_inv]

private theorem rationalTopology_fiber : (inferInstance : TopologicalSpace Fiber) =
    rationalTopology valuation := by
  change (TopologicalSpace.generateFrom (gens (fiberValuation 2))).induced
      (Subtype.val : Fiber → RawGaussFiber 2) = _
  rw [induced_generateFrom_eq]
  apply congrArg TopologicalSpace.generateFrom
  ext U
  constructor
  · rintro ⟨_, ⟨d, bs, had, rfl⟩, rfl⟩
    exact ⟨d, bs, had, rfl⟩
  · rintro ⟨d, bs, had, rfl⟩
    exact ⟨_, ⟨d, bs, had, rfl⟩, rfl⟩

private instance : CompactSpace Fiber := (boundedFiberHomeo 2).symm.compactSpace

private abbrev originPoint : RawGaussFiber 2 :=
  closedPoint 2 (Polynomial.irreducible_X (R := ZMod 2))

private def origin : Fiber :=
  ⟨originPoint, (fiberValuation_powerBounded_iff 2 originPoint).mpr (by
    intro h
    have hh := congrArg RawGaussFiber.toOption h
    change some _ = none at hh
    cases hh)⟩

private def chart : Opens (ULift.{1} Fiber) :=
  ⟨(fun x : ULift.{1} Fiber ↦ x.down.val) ⁻¹'
      domain (fiberValuation 2) (coord 2) [1, coord 2],
    (isOpen_domain (fiberValuation 2) (infChartAdmits 2)).preimage
      (continuous_subtype_val.comp continuous_uliftDown)⟩

private theorem eta_mem_chart : ULift.up (etaBounded 2) ∈ chart := by
  change etaPoint 2 ∈ domain (fiberValuation 2) (coord 2) [1, coord 2]
  rw [infChartDomain_eq_compl_origin]
  intro he
  have hh : (⊥ : Ideal (Polynomial (ZMod 2))) = Ideal.span {Polynomial.X} :=
    congrArg (fun x : RawGaussFiber 2 ↦ (x.toOption.map PrimeSpectrum.asIdeal).getD ⊥) he
  exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hh.symm)

private theorem origin_notMem_chart : ULift.up origin ∉ chart := by
  change originPoint ∉ domain (fiberValuation 2) (coord 2) [1, coord 2]
  rw [infChartDomain_eq_compl_origin]
  simp

private theorem point_eta_eq_origin : calibration.point (etaBounded 2) = calibration.point origin := by
  apply Subtype.ext
  funext f
  exact congrArg (fun t : ℝ≥0 ↦ (t : ℝ))
    ((fiberValuation_calibratedSeminorm 2 (etaPoint 2) f).trans
      (fiberValuation_calibratedSeminorm 2 originPoint f).symm)

private abbrev gaussMap := calibration.pointMap rationalTopology_fiber

private abbrev p := uliftContinuousMap.{0, 1} gaussMap

private def adjunction :
    mapHomotopyCategory (sheafPullback p) ⊣ mapHomotopyCategory (sheafDirectImage p spaces.{0}) :=
  (sheafPullback_isLeftAdjoint p).nonempty_adjunction.some

private theorem gaussCounitMoving :
    IsIso (adjunction.counit.app (HomotopyCategory.mk
      (openSubterminal (⊤ : Opens (ULift.{1} Fiber))))) ∧
    ¬ IsIso (adjunction.counit.app (HomotopyCategory.mk (openSubterminal chart))) := by
  have h := calibration.isIso_pointMap_counit_openSubterminal_iff rationalTopology_fiber adjunction
  exact ⟨(h ⊤).2 (by simp), fun hc ↦ origin_notMem_chart ((h chart).1 hc
    point_eta_eq_origin eta_mem_chart)⟩

open _root_.HigherToposTheory.ClassicalProperBaseChangeBridge (pointInclusion fiberInclusion fiberToPoint)
open _root_.HigherToposTheory.CellLikeFiberVsToposComparison
  (isToposCellLikeMap_of_homeomorph isToposCellLikeMap_iff)

private abbrev gaussPoint := calibration.point (etaBounded 2)

private abbrev i := uliftContinuousMap.{0, 1} (fiberInclusion gaussMap gaussPoint)
private abbrev j := uliftContinuousMap.{0, 1} (pointInclusion gaussPoint)
private abbrev r := uliftContinuousMap.{0, 1} (fiberToPoint gaussMap gaussPoint)

private def adjI :
    mapHomotopyCategory (sheafPullback i) ⊣ mapHomotopyCategory (sheafDirectImage i spaces.{0}) :=
  (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some

private def adjJ :
    mapHomotopyCategory (sheafPullback j) ⊣ mapHomotopyCategory (sheafDirectImage j spaces.{0}) :=
  (sheafPullback_isLeftAdjoint j).nonempty_adjunction.some

private def adjR :
    mapHomotopyCategory (sheafPullback r) ⊣ mapHomotopyCategory (sheafDirectImage r spaces.{0}) :=
  (sheafPullback_isLeftAdjoint r).nonempty_adjunction.some

private def fiberCounitWithMate (U : Opens (ULift.{1} Fiber)) :=
  let F := HomotopyCategory.mk (openSubterminal.{0} U)
  (mapHomotopyCategory (sheafPullback r)).map
      ((pushPullTransform adjJ adjI (pointFiberDirectImageIso gaussMap gaussPoint).hom).app F) ≫
    adjR.counit.app ((mapHomotopyCategory (sheafPullback i)).obj F)

private theorem gaussMap_eq_gaussPoint (x : Fiber) : gaussMap x = gaussPoint := by
  apply Subtype.ext
  funext f
  exact congrArg (fun t : ℝ≥0 ↦ (t : ℝ))
    ((fiberValuation_calibratedSeminorm 2 x.val f).trans
      (fiberValuation_calibratedSeminorm 2 (etaPoint 2) f).symm)

private def wholeGaussFiberHomeo : (gaussMap ⁻¹' {gaussPoint} : Set Fiber) ≃ₜ Fiber :=
  (IsEmbedding.subtypeVal :
      IsEmbedding (fiberInclusion gaussMap gaussPoint)).toHomeomorphOfSurjective
    (fun x ↦ ⟨⟨x, gaussMap_eq_gaussPoint x⟩, rfl⟩)

private theorem gaussFiberCounitMoving :
    IsIso (fiberCounitWithMate ⊤) ∧ ¬ IsIso (fiberCounitWithMate chart) := by
  let e := wholeGaussFiberHomeo
  have he : (e : C(_, _)) = fiberInclusion gaussMap gaussPoint :=
    ContinuousMap.ext fun _ ↦ rfl
  have hFF : SimplicialMap.IsFullyFaithful (sheafPullback i) := by
    change SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{0, 1} (fiberInclusion gaussMap gaussPoint)))
    rw [← he]
    exact ((isToposCellLikeMap_iff _).1 (isToposCellLikeMap_of_homeomorph e)).2
  let : (mapHomotopyCategory (sheafPullback i)).ReflectsIsomorphisms :=
    hFF.ordinary.some.reflectsIsomorphisms
  have h (U : Opens (ULift.{1} Fiber)) : IsIso (fiberCounitWithMate U) ↔
      IsIso (adjunction.counit.app (HomotopyCategory.mk (openSubterminal U))) := by
    unfold fiberCounitWithMate
    dsimp only
    rw [pointFiber_counit gaussMap gaussPoint adjunction adjI adjJ adjR]
    rw [isIso_comp_left_iff]
    exact ⟨fun _ ↦ isIso_of_reflects_iso _ (mapHomotopyCategory (sheafPullback i)),
      fun _ ↦ inferInstance⟩
  exact ⟨(h ⊤).2 gaussCounitMoving.1, fun hc ↦ gaussCounitMoving.2 ((h chart).1 hc)⟩

/-- The calibrated map on the bounded Gauss family is geometrically proper, and the
rational-open subterminal still has a noninvertible counit after restriction to the Gauss fiber. -/
private theorem gaussMapProper_noninvertibleFiberCounit :
    ProperGeometricMorphisms.IsProperGeometricMorphism (sheafGeometricMorphism p) ∧
      ¬ IsIso (adjR.counit.app ((mapHomotopyCategory (sheafPullback i)).obj
        (HomotopyCategory.mk (openSubterminal chart)))) := by
  let : SpectralSpace Fiber := (boundedFiberHomeo 2).isOpenEmbedding.spectralSpace
  have hp := calibration.isProperGeometricMorphism_pointMap rationalTopology_fiber
  have h := isLeftAdjointable_pointFiberDirectImageIso gaussMap gaussPoint hp
  have : IsIso (pushPullTransform adjJ adjI (pointFiberDirectImageIso gaussMap gaussPoint).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adjJ adjI _).1 h
  exact ⟨hp, fun _ ↦ gaussFiberCounitMoving.2 (by unfold fiberCounitWithMate; infer_instance)⟩

private theorem gaussGeneric_specializes (x : Fiber) : etaBounded 2 ⤳ x := by
  have h := IsInducing.induced (Subtype.val : Fiber → RawGaussFiber 2)
  exact h.specializes_iff.mp (etaPoint_specializes 2 x.val)

private theorem gaussFiberTrivialShape :
    HasTrivialSheafShape (ULift.{1} (gaussMap ⁻¹' {gaussPoint} : Set Fiber)) := by
  let : IrreducibleSpace Fiber :=
    SpectralValuativeQuotient.irred_of_generic (etaBounded 2) gaussGeneric_specializes
  let : IrreducibleSpace (gaussMap ⁻¹' {gaussPoint} : Set Fiber) :=
    wholeGaussFiberHomeo.irreducibleSpace_iff.2 inferInstance
  exact SpectralValuativeCellLike.hasTrivialSheafShape_ulift_of_irreducible _

/-- The projection of the actual Gauss fiber to the point has fully faithful inverse
image. Its counit still distinguishes the rational-open subterminal from the whole
fiber, as the former excludes the origin refinement. -/
private theorem gaussFiber_fullyFaithfulAndMovingCounit :
    SimplicialMap.IsFullyFaithful (sheafPullback r) ∧
      ¬ IsIso (adjR.counit.app ((mapHomotopyCategory (sheafPullback i)).obj
        (HomotopyCategory.mk (openSubterminal chart)))) :=
  ⟨(hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback r).1 gaussFiberTrivialShape,
    gaussMapProper_noninvertibleFiberCounit.2⟩

open CategoryTheory.Limits Opposite
open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.SpectralValuativeQuotient (nativeMap)

private def rawChart : Opens Fiber :=
  ⟨ULift.up ⁻¹' (chart : Set (ULift.{1} Fiber)), chart.isOpen.preimage continuous_uliftUp⟩

private abbrev setChartSheaf : (TopCat.of Fiber).Sheaf (Type) :=
  ⟨TopCat.presheafToTypes (TopCat.of Fiber) fun x ↦ PLift (x ∈ rawChart),
    TopCat.Presheaf.toTypes_isSheaf _ _⟩

/-- The rational open has a section of its own subterminal, but no wide
neighborhood of it has one, since each wide neighborhood contains the origin. -/
private theorem gaussChart_wideReadback_moving :
    Nonempty (setChartSheaf.presheaf.obj (op rawChart)) ∧
      ¬ Nonempty (IsColimit
        (wideNeighborhoodReadback (nativeMap gaussMap) setChartSheaf.presheaf rawChart)) := by
  let s : setChartSheaf.presheaf.obj (op rawChart) := fun x ↦ ⟨x.property⟩
  refine ⟨⟨s⟩, ?_⟩
  rintro ⟨h⟩
  obtain ⟨V, t, -⟩ := Types.jointly_surjective_of_isColimit h s
  have horigin : origin ∈ V.unop.val := V.unop.property ⟨etaBounded 2, eta_mem_chart,
    point_eta_eq_origin⟩
  have hbad : origin ∈ rawChart := (t ⟨origin, horigin⟩).down
  exact origin_notMem_chart hbad

/-- Even the actual rational enlargements of the Gauss chart contain the origin,
so their readback also misses the section of the chart subterminal. -/
private theorem gaussChart_rationalReadback_moving :
    Nonempty (setChartSheaf.presheaf.obj (op rawChart)) ∧
      ¬ Nonempty (IsColimit (calibration.rationalWideningReadback rationalTopology_fiber
          (coord 2) [1, coord 2] (infChartAdmits 2) setChartSheaf.presheaf)) := by
  let s : setChartSheaf.presheaf.obj (op rawChart) := fun x ↦ ⟨x.property⟩
  refine ⟨⟨s⟩, ?_⟩
  rintro ⟨h⟩
  obtain ⟨V, t, -⟩ := Types.jointly_surjective_of_isColimit h s
  let W := (calibration.rationalWideningInclusion rationalTopology_fiber
    (coord 2) [1, coord 2] (infChartAdmits 2)).obj V
  have horigin : origin ∈ W.unop.val := W.unop.property ⟨etaBounded 2, eta_mem_chart,
    point_eta_eq_origin⟩
  have hbad : origin ∈ rawChart := (t ⟨origin, horigin⟩).down
  exact origin_notMem_chart hbad

private abbrev GaussTarget := ↥({gaussPoint} : Set (Points (scalar 2)
  (fun c ↦ (nnNormHom c : ℝ)) (normControl 2)))

private def gaussCorestriction : C(Fiber, GaussTarget) :=
  ⟨fun x ↦ ⟨gaussMap x, gaussMap_eq_gaussPoint x⟩, gaussMap.continuous.subtype_mk _⟩

private abbrev q := nativeMap gaussCorestriction

private abbrev gaussTargetSheaf : (TopCat.of GaussTarget).Sheaf (Type) :=
  ⟨TopCat.presheafToTypes (TopCat.of GaussTarget) (fun _ ↦ Bool),
    TopCat.Presheaf.toTypes_isSheaf _ _⟩

/-- Over the actual Gauss point, wide readback succeeds for the pullback of a
two-valued sheaf, while rational readback fails for the subterminal of the same chart. -/
private theorem gaussChart_readback_contrasts :
    Nonempty (IsColimit (wideNeighborhoodReadback q
      ((TopCat.Sheaf.pullback (Type) q).obj gaussTargetSheaf).presheaf rawChart)) ∧
      ¬ Nonempty (IsColimit (calibration.rationalWideningReadback rationalTopology_fiber
        (coord 2) [1, coord 2] (infChartAdmits 2) setChartSheaf.presheaf)) := by
  let : NoetherianSpace Fiber := boundedFiberHomeo 2 |>.isInducing.noetherianSpace
  let : PrespectralSpace Fiber := (boundedFiberHomeo 2).isOpenEmbedding.prespectralSpace
  let η : GaussTarget → Fiber := fun _ ↦ etaBounded 2
  have hη (y : GaussTarget) : q (η y) = y := Subsingleton.elim _ _
  have hgen (x : Fiber) : η (q x) ⤳ x := gaussGeneric_specializes x
  refine ⟨wideNeighborhoodReadback_of_overconvergent q η hgen hη _
    gaussCorestriction.continuous.isClosedMap (overconvergent_pullback q η hgen hη gaussTargetSheaf)
    rawChart (NoetherianSpace.isCompact _), gaussChart_rationalReadback_moving.2⟩

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] private def gaussChart_sectionsUnique
    (V : Opens ↑((Opens.toTopCat (TopCat.of Fiber)).obj rawChart)) :
    Unique ((openChartRestriction rawChart setChartSheaf).presheaf.obj (op V)) := by
  let e := Opens.isOpenEmbedding (X := TopCat.of Fiber) rawChart
  change Unique ((x : ↑(e.functor.obj V)) → PLift (x.val ∈ rawChart))
  refine ⟨⟨fun x ↦ ?_⟩, fun s ↦ funext fun x ↦ Subsingleton.elim _ _⟩
  have hx : x.val ∈ rawChart := by
    obtain ⟨z, -, hz⟩ := x.property
    rw [← hz]
    exact z.property
  exact ⟨hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The subterminal has wide readback on the smaller chart, although its
ambient readback at that very chart fails. The two systems of neighborhoods
differ because the bounded origin refinement is removed by this restriction. -/
private theorem gaussChart_localReadback_moving :
    (∀ V : Opens rawChart, Nonempty (IsColimit (wideNeighborhoodReadback
      (openChartMap (nativeMap gaussMap) rawChart)
      (openChartRestriction rawChart setChartSheaf).presheaf V))) ∧
      ¬ Nonempty (IsColimit
        (wideNeighborhoodReadback (nativeMap gaussMap) setChartSheaf.presheaf rawChart)) := by
  let p' := openChartMap (nativeMap gaussMap) rawChart
  refine ⟨fun V ↦ ?_, gaussChart_wideReadback_moving.2⟩
  let top : WideNeighborhoods p' V := ⟨⊤, fun _ _ ↦ Opens.mem_top _⟩
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun s ↦ ?_) (fun W a b _ ↦ ?_)⟩
  · refine ⟨op top, (gaussChart_sectionsUnique ⊤).default, ?_⟩
    exact ((gaussChart_sectionsUnique V).uniq s).trans ((gaussChart_sectionsUnique V).uniq _).symm
  · have e : a = b := ((gaussChart_sectionsUnique W.unop.val).uniq a).trans ((gaussChart_sectionsUnique W.unop.val).uniq b).symm
    exact ⟨W, 𝟙 W, congrArg _ e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The traces of the actual enlarged rationals have local readback on
`|T| ≥ 1`. The ambient restriction cocone from the same enlargements fails. -/
private theorem gaussChart_traceRationalReadback_moving :
    Nonempty (IsColimit (calibration.rationalWideningTraceReadback rationalTopology_fiber
      rawChart (coord 2) [1, coord 2] (infChartAdmits 2) setChartSheaf)) ∧
      ¬ Nonempty (IsColimit (calibration.rationalWideningReadback rationalTopology_fiber
        (coord 2) [1, coord 2] (infChartAdmits 2) setChartSheaf.presheaf)) := by
  let K : Opens (TopCat.of Fiber) := CalibrationData.rationalOpen rationalTopology_fiber
    (coord 2) [1, coord 2] (infChartAdmits 2)
  let R := calibration.RationalWidenings rationalTopology_fiber
    (coord 2) [1, coord 2] (infChartAdmits 2)
  let c := calibration.rationalWideningTraceReadback rationalTopology_fiber
    rawChart (coord 2) [1, coord 2] (infChartAdmits 2) setChartSheaf
  have htop (W : R) : W.val = ⊤ := by
    obtain ⟨n, -, hn⟩ := W.property
    have hwide := calibration.isWideNeighborhood_rationalWidening rationalTopology_fiber
      (infChartAdmits 2) n
    rw [hn] at hwide
    apply top_le_iff.mp
    intro x _
    apply hwide
    refine ⟨etaBounded 2, eta_mem_chart, ?_⟩
    exact (gaussMap_eq_gaussPoint _).trans (gaussMap_eq_gaussPoint _).symm
  let r : R := ⟨_, 1, Nat.one_pos, rfl⟩
  let V := (Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj K
  refine ⟨⟨Types.FilteredColimit.isColimitOf _ c (fun s ↦ ?_) (fun W Z a b _ ↦ ?_)⟩,
    gaussChart_rationalReadback_moving.2⟩
  · refine ⟨op r, (gaussChart_sectionsUnique
      ((Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj r.val)).default, ?_⟩
    exact ((gaussChart_sectionsUnique V).uniq s).trans ((gaussChart_sectionsUnique V).uniq _).symm
  · have hle : Z.unop.val ≤ W.unop.val := (htop W.unop).symm ▸ le_top
    let f : W ⟶ Z := (homOfLE hle).op
    refine ⟨Z, f, 𝟙 Z, ?_⟩
    let VZ := (Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj Z.unop.val
    exact ((gaussChart_sectionsUnique VZ).uniq _).trans ((gaussChart_sectionsUnique VZ).uniq _).symm

set_option backward.isDefEq.respectTransparency false in
/-- A leg of the actual rational trace diagram sees the chart subterminal's final
section value. The ambient enlargement at the same index has no sections. -/
private theorem gaussChart_spaceTrace_moving :
    ∃ R : calibration.RationalWidenings rationalTopology_fiber
        (coord 2) [1, coord 2] (infChartAdmits 2),
      IsFinal spaces.{0} (((simplicialRightConeDiagram.app _ ≫
        calibration.spaceRationalWideningTraceReadback rationalTopology_fiber
          rawChart (coord 2) [1, coord 2] (infChartAdmits 2) (openSubterminal chart)).app
            (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj (op R)))) ∧
      IsEmpty ((sheafSections (openSubterminal chart)
        (Homeomorph.ulift.{1, 0}.opensCongr.symm R.val)) _⦋0⦌) := by
  let K : Opens (TopCat.of Fiber) := CalibrationData.rationalOpen rationalTopology_fiber
    (coord 2) [1, coord 2] (infChartAdmits 2)
  let R : calibration.RationalWidenings rationalTopology_fiber
      (coord 2) [1, coord 2] (infChartAdmits 2) := ⟨_, 1, Nat.one_pos, rfl⟩
  let W := ((calibration.rationalWideningInclusion rationalTopology_fiber
    (coord 2) [1, coord 2] (infChartAdmits 2)).obj (op R)).unop
  have htop : R.val = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact W.property ⟨etaBounded 2, eta_mem_chart,
      (gaussMap_eq_gaussPoint _).trans (gaussMap_eq_gaussPoint _).symm⟩
  refine ⟨R, ?_, isEmpty_sheafSections_openSubterminal ?_⟩
  · have he := spaceChartWideReadback_trace_stage (nativeMap gaussMap)
      rawChart K (openSubterminal chart) W
    have hfin : IsFinal spaces.{0} (sheafValue (openSubterminal chart)
        (Homeomorph.ulift.{1, 0}.opensCongr.symm (W.val ⊓ rawChart))) :=
      isFinal_sheafValue_openSubterminal (fun z hz ↦ (show z.down ∈ W.val ⊓ rawChart from hz).2)
    have ht := he.symm ▸ hfin
    unfold CalibrationData.spaceRationalWideningTraceReadback
    simp only [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map]
    exact ht
  · rw [htop]
    exact fun h ↦ origin_notMem_chart (h (Opens.mem_top _))

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The direct-image neighborhood of the literal Gauss image gives the same local
section value as the trace of the ambient whole-fiber open. -/
private theorem gaussChart_spaceDirectImage_moving :
    let b := openChartMap (nativeMap gaussMap) rawChart
    let K := (Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj rawChart
    let V : RankOneImageNeighborhoods b K := ⟨⊤, fun _ _ ↦ Opens.mem_top _⟩
    IsFinal spaces.{0} (((simplicialRightConeDiagram.app _ ≫
      spaceDirectImageReadback b K (spaceChartRestriction (X := TopCat.of Fiber) (C := spaces.{0}) rawChart (openSubterminal chart))).app
        (op ⦋0⦌)) (nerveVertex (AsSmall.up.obj (op V)))) := by
  dsimp only
  rw [spaceDirectImageReadback_stage]
  let W : WideNeighborhoods (nativeMap gaussMap) rawChart := ⟨⊤, fun _ _ ↦ Opens.mem_top _⟩
  have h := spaceChartWideReadback_trace_stage (nativeMap gaussMap) rawChart rawChart
    (openSubterminal chart) W
  rw [spaceWideNeighborhoodReadback_stage] at h
  have he : ((Opens.map (openChartMap (nativeMap gaussMap) rawChart)).obj ⊤) =
      ((Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj W.val) := by
    ext x
    exact iff_of_true (Opens.mem_top _) (Opens.mem_top _)
  change IsFinal spaces.{0} (sheafValue (spaceChartRestriction (X := TopCat.of Fiber) (C := spaces.{0}) rawChart (openSubterminal chart))
    (Homeomorph.ulift.{1, 0}.opensCongr.symm ((Opens.map
      (openChartMap (nativeMap gaussMap) rawChart)).obj ⊤)))
  change sheafValue (spaceChartRestriction (X := TopCat.of Fiber) rawChart (openSubterminal chart))
    (Homeomorph.ulift.{1, 0}.opensCongr.symm
      ((Opens.map (Opens.inclusion' (X := TopCat.of Fiber) rawChart)).obj W.val)) = _ at h
  rw [he, h]
  exact isFinal_sheafValue_openSubterminal (fun z hz ↦ (show z.down ∈ (⊤ : Opens Fiber) ⊓ rawChart from hz).2)

private instance : NoetherianSpace Fiber := (boundedFiberHomeo 2).isInducing.noetherianSpace

/-- Compact-open readback for the chosen inverse image on the bounded Gauss
chart. The test domain contains the generic point and excludes the origin in
the same fiber, so the comparison genuinely restricts the sections. -/
private theorem gaussChart_spacePullback_moving
    (B : (sheavesOfSpace (ULift.{1} GaussTarget) spaces.{0} : SSet.{1}) _⦋0⦌) :
    IsCompact (rawChart : Set Fiber) ∧
      ¬ IsWideNeighborhood q rawChart rawChart ∧
      IsColimitDiagram (spaceDirectImageReadback q rawChart
        ((spaceReadbackInverseImage q).app (op ⦋0⦌) B)) := by
  let : NoetherianSpace Fiber := (boundedFiberHomeo 2).isInducing.noetherianSpace
  let : IrreducibleSpace Fiber :=
    SpectralValuativeQuotient.irred_of_generic (etaBounded 2) gaussGeneric_specializes
  refine ⟨NoetherianSpace.isCompact _, ?_,
    isColimitDiagram_spaceDirectImageReadback_pullback_point q rawChart
      ⟨etaBounded 2, eta_mem_chart⟩ B⟩
  intro h
  exact origin_notMem_chart (h ⟨etaBounded 2, eta_mem_chart, Subsingleton.elim _ _⟩)

private def adjGaussImage :
    mapHomotopyCategory (spaceReadbackInverseImage q) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage q) :=
  (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} gaussCorestriction)).nonempty_adjunction.some

/-- The checked readback transports along the actual counit whenever it is
invertible. The rational-open subterminal has noninvertible counit for this
same map to the image. -/
private theorem gaussChart_spacePullback_counit :
    (∀ F : (sheavesOfSpace (ULift.{1} Fiber) spaces.{0} : SSet.{1}) _⦋0⦌,
      IsIso (adjGaussImage.counit.app (HomotopyCategory.mk F)) →
        IsColimitDiagram (spaceDirectImageReadback q rawChart F)) ∧
    ¬ IsIso (adjGaussImage.counit.app (HomotopyCategory.mk (openSubterminal chart))) := by
  refine ⟨fun F hε ↦ spaceDirectImageReadback_of_isIso_counit q rawChart adjGaussImage F
    (gaussChart_spacePullback_moving ((spaceReadbackDirectImage q).app (op ⦋0⦌) F)).2.2 hε, ?_⟩
  let f := uliftContinuousMap.{0, 1} gaussCorestriction
  have hf : IsClosedMap f := fun _ _ ↦ isClosed_discrete _
  intro h
  exact origin_notMem_chart ((isIso_counit_openSubterminal_iff f hf adjGaussImage chart).1 h
    (x := ULift.up (etaBounded 2)) (x' := ULift.up origin) (Subsingleton.elim _ _) eta_mem_chart)

private theorem gauss_rationalImage_open : IsOpen (q '' (rawChart : Set Fiber)) :=
  isOpen_discrete _

set_option backward.isDefEq.respectTransparency false in
private theorem gauss_saturatedHull_eq_top :
    saturatedOpenHull q rawChart gauss_rationalImage_open = ⊤ :=
  saturatedOpenHull_eq_top_of_preconnectedSpace q rawChart gauss_rationalImage_open
    (NoetherianSpace.isCompact _) ⟨etaBounded 2, eta_mem_chart⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Gauss hull retains the origin omitted by the original rational open.
Each original rational widening already gives this whole-fiber hull. -/
private theorem gauss_rationalWidening_saturatedHull_moving :
    let H := saturatedOpenHull q rawChart gauss_rationalImage_open
    origin ∉ rawChart ∧ origin ∈ H ∧ IsCompact (H : Set Fiber) ∧
      ∀ n, calibration.rationalWidening rationalTopology_fiber (coord 2) [1, coord 2]
        (infChartAdmits 2) n = H := by
  dsimp only
  refine ⟨origin_notMem_chart, gauss_saturatedHull_eq_top.symm ▸ Opens.mem_top _,
    isCompact_saturatedOpenHull q rawChart gauss_rationalImage_open
      gaussCorestriction.continuous.isProperMap (NoetherianSpace.isCompact _), ?_⟩
  intro n
  rw [gauss_saturatedHull_eq_top]
  apply top_unique
  intro x _
  exact calibration.isWideNeighborhood_rationalWidening rationalTopology_fiber (infChartAdmits 2) n
    ⟨etaBounded 2, eta_mem_chart, (gaussMap_eq_gaussPoint _).trans (gaussMap_eq_gaussPoint x).symm⟩

private abbrev gaussHullMap := saturatedOpenHullMap q rawChart gauss_rationalImage_open

private def gaussHullAdjunction :
    mapHomotopyCategory (spaceReadbackInverseImage gaussHullMap) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage gaussHullMap) :=
  (sheafPullback_isLeftAdjoint _).nonempty_adjunction.some

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The single proper Gauss rational domain covers the rank-one image.
Its saturated hull counit detects the change from the whole subterminal
to the original rational-open subterminal. -/
private theorem gauss_saturatedHull_counit_moving :
    let H := saturatedOpenHull q rawChart gauss_rationalImage_open
    IsIso (gaussHullAdjunction.counit.app
      (HomotopyCategory.mk (spaceChartRestriction H (openSubterminal ⊤)))) ∧
    ¬ IsIso (gaussHullAdjunction.counit.app
      (HomotopyCategory.mk (spaceChartRestriction H (openSubterminal chart)))) := by
  dsimp only
  have hCover (x : Fiber) : ∃ _ : Unit, q x ∈ q '' (rawChart : Set Fiber) :=
    ⟨(), etaBounded 2, eta_mem_chart, Subsingleton.elim _ _⟩
  let hIso F := isIso_saturatedOpenHullCounit_iff_of_openImageCover q adjGaussImage
    (fun _ : Unit ↦ rawChart) (fun _ ↦ gauss_rationalImage_open) hCover
    (fun _ ↦ gaussHullAdjunction) F
  let f := uliftContinuousMap.{0, 1} gaussCorestriction
  have hf : IsClosedMap f := fun _ _ ↦ isClosed_discrete _
  have hTop : IsIso (adjGaussImage.counit.app
      (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} Fiber))))) :=
    (isIso_counit_openSubterminal_iff f hf adjGaussImage ⊤).2
      (fun _ _ _ _ ↦ Opens.mem_top _)
  exact ⟨(hIso _).1 hTop (), fun h ↦ gaussChart_spacePullback_counit.2 ((hIso _).2 fun _ ↦ h)⟩

section BoundedGaussQuotient

open SpectralValuativeQuotient
open ProperGeometricMorphisms CellLikeFiberVsToposComparison

private instance : SpectralSpace Fiber := (boundedFiberHomeo 2).isOpenEmbedding.spectralSpace

private theorem boundedGaussGenerizationsChain : GenerizationsChain Fiber := by
  intro x a b ha hb
  let e := boundedFiberHomeo 2
  have ha' := (PrimeSpectrum.le_iff_specializes (e a) (e x)).2 (e.isInducing.specializes_iff.2 ha)
  have hb' := (PrimeSpectrum.le_iff_specializes (e b) (e x)).2 (e.isInducing.specializes_iff.2 hb)
  by_cases h : (e a).asIdeal = ⊥
  · left
    apply e.isInducing.specializes_iff.1
    apply (PrimeSpectrum.le_iff_specializes (e a) (e b)).1
    change (e a).asIdeal ≤ (e b).asIdeal
    rw [h]
    exact bot_le
  · right
    have ham : (e a).asIdeal.IsMaximal := IsPrime.to_maximal_ideal h
    have hax : e a = e x := PrimeSpectrum.ext
      (ham.eq_of_le (e x).isPrime.ne_top ha')
    apply e.isInducing.specializes_iff.1
    exact (PrimeSpectrum.le_iff_specializes (e b) (e a)).1 (hax.symm ▸ hb')

private theorem gaussCorestriction_surjective : Function.Surjective gaussCorestriction :=
  fun y ↦ ⟨etaBounded 2, Subsingleton.elim _ y⟩

private theorem gaussCorestriction_separates (a b : Fiber) (_ : gaussCorestriction a = gaussCorestriction b) :
    proj (genericExists_of_quasiSober (X := Fiber)) boundedGaussGenerizationsChain a =
      proj (genericExists_of_quasiSober (X := Fiber)) boundedGaussGenerizationsChain b :=
  (proj_eq_iff _ _).2 ⟨etaBounded 2, gaussGeneric_specializes a, gaussGeneric_specializes b⟩

/-- The actual bounded Gauss fibre with its inherited rational topology has the
given singleton seminorm image as its separated quotient. -/
private def gaussCorestriction_rankOneHomeomorph :
    Space (genericExists_of_quasiSober (X := Fiber)) boundedGaussGenerizationsChain ≃ₜ GaussTarget :=
  homeomorphOfSeparatingSurjective _ _ gaussCorestriction
    gaussCorestriction_surjective gaussCorestriction_separates

private theorem gaussCorestriction_rankOneHomeomorph_proj (x : Fiber) :
    gaussCorestriction_rankOneHomeomorph
      (proj (genericExists_of_quasiSober (X := Fiber)) boundedGaussGenerizationsChain x) =
        gaussCorestriction x :=
  homeomorphOfSeparatingSurjective_proj _ _ gaussCorestriction
    gaussCorestriction_surjective gaussCorestriction_separates x

private theorem gaussCorestriction_cellLike :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} gaussCorestriction)) :=
  SpectralValuativeCellLike.isToposCellLike_of_separating_surjective_t2
    boundedGaussGenerizationsChain gaussCorestriction gaussCorestriction_surjective
    gaussCorestriction_separates (hasCoveringDimLE_zero_of_discrete GaussTarget)

set_option backward.isDefEq.respectTransparency false in
/-- On the same bounded Gauss quotient the chosen counit detects the essential
image of its fully faithful inverse image. -/
private theorem gaussCorestriction_rankOne_counit
    (F : (sheavesOfSpace (ULift.{1} Fiber) spaces.{0} : SSet.{1}).HomotopyCategory) :
    IsIso (adjGaussImage.counit.app F) ↔
      (mapHomotopyCategory (spaceReadbackInverseImage q)).essImage F := by
  have hff : SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage q) :=
    gaussCorestriction_cellLike.2
  let ff := hff.ordinary.some
  let : (mapHomotopyCategory (spaceReadbackInverseImage q)).Full := ff.full
  let : (mapHomotopyCategory (spaceReadbackInverseImage q)).Faithful := ff.faithful
  exact adjGaussImage.isIso_counit_app_iff_mem_essImage

set_option backward.isDefEq.respectTransparency false in
/-- The whole-fibre subterminal descends along the original Gauss map to its
rank-one image. The proper rational-open subterminal omits the bounded origin
and its counit fails the same descent test. -/
private theorem gaussCorestriction_rankOne_counit_moving :
    (mapHomotopyCategory (spaceReadbackInverseImage q)).essImage
      (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} Fiber)))) ∧
    ¬ (mapHomotopyCategory (spaceReadbackInverseImage q)).essImage
      (HomotopyCategory.mk (openSubterminal chart)) := by
  refine ⟨(gaussCorestriction_rankOne_counit _).1 ?_,
    fun h ↦ gaussChart_spacePullback_counit.2 ((gaussCorestriction_rankOne_counit _).2 h)⟩
  let f := uliftContinuousMap.{0, 1} gaussCorestriction
  have hf : IsClosedMap f := fun _ _ ↦ isClosed_discrete _
  exact (isIso_counit_openSubterminal_iff f hf adjGaussImage ⊤).2
    (fun _ _ _ _ ↦ Opens.mem_top _)

end BoundedGaussQuotient

end
end HigherToposTheory.CalibratedValuationSheafCounit.Examples
