module

public import HigherToposTheory.Chapter7.RationalChartCounitGluing
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import all HigherToposTheory.Chapter7.RationalChartCounitGluing
import HigherToposTheory.Chapter7.TopologicalProperMaps
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Saturated hulls of calibrated charts

The inverse image of an open rank-one image is a saturated open, over the
same literal target. On a compact calibrated valuation family the actual
rational widenings attain this hull. The corresponding relative statement
uses traces on a compact chart.
-/

public section

open CategoryTheory Opposite SSet Set TopCat TopologicalSpace Topology
open scoped Simplicial NNReal

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (U : Opens X) (hW : IsOpen (p '' (U : Set X)))

/-- The inverse image of the original chart's rank-one image, as an open of the source. -/
@[expose] def saturatedOpenHull : Opens X :=
  ⟨p ⁻¹' (p '' (U : Set X)), hW.preimage p.hom.continuous⟩

theorem le_saturatedOpenHull : U ≤ saturatedOpenHull p U hW :=
  fun _ hx ↦ ⟨_, hx, rfl⟩

theorem image_saturatedOpenHull : p '' (saturatedOpenHull p U hW : Set X) = p '' (U : Set X) :=
  Set.image_preimage_eq_of_subset (Set.image_subset_range _ _)

theorem isWideNeighborhood_saturatedOpenHull :
    IsWideNeighborhood p (saturatedOpenHull p U hW) (saturatedOpenHull p U hW) := by
  intro x hx
  change p x ∈ p '' (saturatedOpenHull p U hW : Set X) at hx
  change p x ∈ p '' (U : Set X)
  rwa [image_saturatedOpenHull p U hW] at hx

/-- Properness makes the hull of a compact chart compact. -/
theorem isCompact_saturatedOpenHull (hp : IsProperMap p) (hU : IsCompact (U : Set X)) :
    IsCompact (saturatedOpenHull p U hW : Set X) :=
  hp.isCompact_preimage (hU.image p.hom.continuous)

/-- A nonempty compact chart with open image in a preconnected Hausdorff target
has the whole source as its saturated hull. -/
theorem saturatedOpenHull_eq_top_of_preconnectedSpace [T2Space Y] [PreconnectedSpace Y]
    (hU : IsCompact (U : Set X)) (hNonempty : (U : Set X).Nonempty) :
    saturatedOpenHull p U hW = ⊤ := by
  have hAll : p '' (U : Set X) = Set.univ :=
    IsClopen.eq_univ ⟨(hU.image p.hom.continuous).isClosed, hW⟩ (hNonempty.image p)
  apply Opens.ext
  change p ⁻¹' (p '' (U : Set X)) = Set.univ
  rw [hAll, Set.preimage_univ]

include hW in
theorem isOpenEmbedding_openChartImageInclusion :
    IsOpenEmbedding (openChartImageInclusion p U) :=
  hW.isOpenEmbedding_subtypeVal

/-- The hull map takes values in the original chart image, with its subspace topology. -/
@[expose] def saturatedOpenHullMap :
    (Opens.toTopCat X).obj (saturatedOpenHull p U hW) ⟶ TopCat.of (p '' (U : Set X)) :=
  TopCat.ofHom (p.hom.restrictPreimage (p '' (U : Set X)))

/-- The literal chart image of the hull has the same relative topology as the
image of the starting chart. -/
def saturatedOpenHullImageHomeomorph :
    (p '' (saturatedOpenHull p U hW : Set X)) ≃ₜ (p '' (U : Set X)) :=
  Homeomorph.setCongr (image_saturatedOpenHull p U hW)

theorem openChartMap_saturatedOpenHull_comp :
    openChartMap p (saturatedOpenHull p U hW) ≫
      TopCat.ofHom ((saturatedOpenHullImageHomeomorph p U hW : C(_, _))) =
      saturatedOpenHullMap p U hW := by
  ext x
  rfl

section BaseChange

open Limits

set_option backward.isDefEq.respectTransparency false in
/-- The hull over the original image is the topological pullback of its
inclusion along the given map. -/
theorem isPullback_saturatedOpenHull :
    IsPullback (saturatedOpenHullMap p U hW) (saturatedOpenHull p U hW).inclusion'
      (TopCat.ofHom (openChartImageInclusion p U)) p := by
  let H := saturatedOpenHull p U hW
  let W := TopCat.of (p '' (U : Set X))
  let j : W ⟶ Y := TopCat.ofHom (openChartImageInclusion p U)
  let w : CommSq (saturatedOpenHullMap p U hW) H.inclusion' j p := ⟨rfl⟩
  have hx (s : PullbackCone j p) (x : s.pt) : s.snd x ∈ H := by
    change p (s.snd x) ∈ p '' (U : Set X)
    exact (CategoryTheory.congr_fun s.condition x) ▸ (s.fst x).property
  apply IsPullback.of_isLimit' w
  refine PullbackCone.IsLimit.mk w.w
    (fun s ↦ TopCat.ofHom ⟨fun x ↦ ⟨s.snd x, hx s x⟩, s.snd.hom.continuous.subtype_mk _⟩)
    ?_ ?_ ?_
  · intro s
    apply TopCat.ext
    intro x
    exact Subtype.ext (CategoryTheory.congr_fun s.condition x).symm
  · intro s
    rfl
  · intro s m _ hSecond
    apply TopCat.ext
    intro x
    exact Subtype.ext (CategoryTheory.congr_fun hSecond x)

/-- The same hull map is proper by topological base change. -/
theorem isProperMap_saturatedOpenHullMap (hp : IsProperMap p) :
    IsProperMap (saturatedOpenHullMap p U hW) :=
  TopologicalProperMaps.isProperMap_of_isPullback (isPullback_saturatedOpenHull p U hW) hp

private abbrev hullInclusion :=
  uliftContinuousMap.{u, u + 1} (saturatedOpenHull p U hW).inclusion'.hom

private abbrev hullMap :=
  uliftContinuousMap.{u, u + 1} (saturatedOpenHullMap p U hW).hom

private abbrev hullImageInclusion :=
  uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U)

noncomputable section

/-- The canonical square of direct images over the original rank-one image. -/
def saturatedOpenHullDirectImageIso :
    mapHomotopyCategory (sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (saturatedOpenHull p U hW).inclusion'.hom) spaces.{u}) ⋙
      mapHomotopyCategory (spaceReadbackDirectImage p) ≅
    mapHomotopyCategory (spaceReadbackDirectImage (saturatedOpenHullMap p U hW)) ⋙
      mapHomotopyCategory (sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U)) spaces.{u}) :=
  strictSquareIso (sheafDirectImage_square spaces.{u}
    (p := uliftContinuousMap.{u, u + 1} p.hom) (p' := hullMap p U hW)
    (i := hullImageInclusion p U) (i' := hullInclusion p U hW) fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical Beck–Chevalley mate for the saturated hull is invertible. -/
theorem isIso_saturatedOpenHullPushPullTransform :
    IsIso (pushPullTransform (openChartImageAdjunction p U)
      (openChartRestrictionAdjunction (saturatedOpenHull p U hW))
      (saturatedOpenHullDirectImageIso p U hW).hom) := by
  apply (isLeftAdjointable_iff_isIso_pushPullTransform _ _ _).1
  change IsLeftAdjointableSquare (saturatedOpenHullDirectImageIso p U hW)
  unfold saturatedOpenHullDirectImageIso
  refine isLeftAdjointableSquare_sheafDirectImage_open
    (p := uliftContinuousMap.{u, u + 1} p.hom) (p' := hullMap p U hW)
    (j := hullImageInclusion p U) (j' := hullInclusion p U hW) spaces.{u}
    (isOpenEmbedding_openChartImageInclusion p U hW).uliftMap
    (saturatedOpenHull p U hW).isOpenEmbedding.uliftMap (fun _ ↦ rfl) ?_
  intro x y h
  have hxy : p x.down = y.down.val := congrArg ULift.down h
  have hx : x.down ∈ saturatedOpenHull p U hW := by
    change p x.down ∈ p '' (U : Set X)
    exact hxy.symm ▸ y.down.property
  exact ⟨ULift.up ⟨x.down, hx⟩, rfl, ULift.ext (Subtype.ext hxy)⟩

variable
  (adj : mapHomotopyCategory (spaceReadbackInverseImage p) ⊣
    mapHomotopyCategory (spaceReadbackDirectImage p))
  (adjH : mapHomotopyCategory (spaceReadbackInverseImage (saturatedOpenHullMap p U hW)) ⊣
    mapHomotopyCategory (spaceReadbackDirectImage (saturatedOpenHullMap p U hW)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The actual counits intertwine via the mate and the canonical comparison of
the composite chosen inverse images. -/
theorem saturatedOpenHull_counit
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    let adjI := openChartRestrictionAdjunction (saturatedOpenHull p U hW)
    let adjJ := openChartImageAdjunction p U
    let square := saturatedOpenHullDirectImageIso p U hW
    let θ := ((adjJ.comp adjH).ofNatIsoRight square.symm).leftAdjointUniq (adj.comp adjI)
    (mapHomotopyCategory (spaceReadbackInverseImage (saturatedOpenHullMap p U hW))).map
        ((pushPullTransform adjJ adjI square.hom).app F) ≫
      adjH.counit.app ((hoOpenChartRestriction (saturatedOpenHull p U hW)).obj F) =
      θ.hom.app ((mapHomotopyCategory (spaceReadbackDirectImage p)).obj F) ≫
        (hoOpenChartRestriction (saturatedOpenHull p U hW)).map (adj.counit.app F) :=
  pushPullTransform_counit adj (openChartRestrictionAdjunction (saturatedOpenHull p U hW))
    (openChartImageAdjunction p U) adjH (saturatedOpenHullDirectImageIso p U hW) F

/-- Restricting the ambient counit to the hull and using the actual hull
counit over the original target give equivalent invertibility tests. -/
theorem isIso_saturatedOpenHull_counit_iff
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso ((hoOpenChartRestriction (saturatedOpenHull p U hW)).map (adj.counit.app F)) ↔
      IsIso (adjH.counit.app ((hoOpenChartRestriction (saturatedOpenHull p U hW)).obj F)) := by
  have := isIso_saturatedOpenHullPushPullTransform p U hW
  let θ := (((openChartImageAdjunction p U).comp adjH).ofNatIsoRight
    (saturatedOpenHullDirectImageIso p U hW).symm).leftAdjointUniq
    (adj.comp (openChartRestrictionAdjunction (saturatedOpenHull p U hW)))
  rw [← isIso_comp_left_iff (θ.hom.app ((mapHomotopyCategory (spaceReadbackDirectImage p)).obj F)),
    ← saturatedOpenHull_counit p U hW adj adjH F]
  exact isIso_comp_left_iff _ _

omit adjH in
/-- An open cover of the image detects the ambient counit on the actual hulls.
The original chart domains need only cover the rank-one image. -/
theorem isIso_saturatedOpenHullCounit_iff_of_openImageCover
    {ι : Type*} (V : ι → Opens X) (hV : ∀ a, IsOpen (p '' (V a : Set X)))
    (hCover : ∀ x, ∃ a, p x ∈ p '' (V a : Set X))
    (adjV : ∀ a, mapHomotopyCategory (spaceReadbackInverseImage (saturatedOpenHullMap p (V a) (hV a))) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage (saturatedOpenHullMap p (V a) (hV a))))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso (adj.counit.app (HomotopyCategory.mk F)) ↔
      ∀ a, IsIso ((adjV a).counit.app
        (HomotopyCategory.mk (spaceChartRestriction (saturatedOpenHull p (V a) (hV a)) F))) := by
  let ε := adj.counit.app (HomotopyCategory.mk F)
  have hLoc (a : ι) := isIso_saturatedOpenHull_counit_iff p (V a) (hV a) adj (adjV a)
    (HomotopyCategory.mk F)
  constructor
  · intro h a
    exact (hLoc a).1 ((hoOpenChartRestriction _).map_isIso ε)
  · intro h
    change IsIso ε
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ε
    rw [← he]
    refine isIso_of_forall_openEmbeddingRestrictions (fun a ↦ hullInclusion p (V a) (hV a))
      (fun a ↦ (saturatedOpenHull p (V a) (hV a)).isOpenEmbedding.uliftMap) ?_ e ?_
    · intro x
      obtain ⟨a, ha⟩ := hCover x.down
      exact ⟨a, ULift.up ⟨x.down, ha⟩, rfl⟩
    · intro a
      rw [← SSet.mapHomotopyCategory_map_homMk, he]
      exact (hLoc a).2 (h a)

end

end BaseChange

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [CompactSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ y : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative y))

/-- The natural calibrated map from a compact valuation family is
topologically proper. -/
theorem isProperMap_pointMap :
    IsProperMap (nativeMap (D.pointMap hTop)) :=
  (D.pointMap hTop).continuous.isProperMap

include realize in
set_option backward.isDefEq.respectTransparency false in
/-- A rational domain with open rank-one image has a saturated hull given by
one of its original rational widenings. -/
theorem exists_rationalWidening_eq_saturatedOpenHull {d : A} {bs : List A} (ha : Admits d bs)
    (hW : IsOpen ((nativeMap (D.pointMap hTop)) '' domain v d bs)) :
    ∃ n : ℕ, 0 < n ∧ D.rationalWidening hTop d bs ha n =
      saturatedOpenHull (nativeMap (D.pointMap hTop)) (rationalOpen (v := v) hTop d bs ha) hW := by
  let p := nativeMap (D.pointMap hTop)
  let R := rationalOpen (v := v) hTop d bs ha
  let V := saturatedOpenHull p R hW
  have hV : IsWideNeighborhood p R V := le_rfl
  obtain ⟨n, hn, hle⟩ := D.exists_rationalWidening_le hTop realize ha hV
  exact ⟨n, hn, le_antisymm hle (D.isWideNeighborhood_rationalWidening hTop ha n)⟩

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- Relative to a compact chart, one actual rational widening has trace equal
to the hull over the open relative rank-one image. -/
theorem exists_rationalWidening_trace_eq_saturatedOpenHull
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X))
    {d : A} {bs : List A} (ha : Admits d bs) (hle : rationalOpen (v := v) hTop d bs ha ≤ U) :
    let p := nativeMap (D.pointMap hTop)
    let q := openChartMap p U
    let R := (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha)
    ∀ hW : IsOpen (q '' (R : Set ↑((Opens.toTopCat (TopCat.of X)).obj U))), ∃ n : ℕ, 0 < n ∧
      (Opens.map U.inclusion').obj (D.rationalWidening hTop d bs ha n) =
        saturatedOpenHull q R hW := by
  dsimp only
  intro hW
  let p := nativeMap (D.pointMap hTop)
  let q := openChartMap p U
  let K := rationalOpen (v := v) hTop d bs ha
  let R := (Opens.map U.inclusion').obj K
  let V := saturatedOpenHull q R hW
  let B : (WideNeighborhoods q R)ᵒᵖ := op ⟨V, le_rfl⟩
  let := wideNeighborhoodTrace_final p U K hU hle
  obtain ⟨a⟩ : Nonempty (StructuredArrow B (wideNeighborhoodTrace p U K)) := inferInstance
  have hTrace : (Opens.map U.inclusion').obj a.right.unop.val ≤ V := a.hom.unop.le
  obtain ⟨n, hn, hn'⟩ := D.exists_rationalWidening_le hTop realize ha a.right.unop.property
  refine ⟨n, hn, le_antisymm (((Opens.map U.inclusion').map (homOfLE hn')).le.trans hTrace) ?_⟩
  exact isWideNeighborhood_trace p U K (D.isWideNeighborhood_rationalWidening hTop ha n)

include realize in
set_option backward.isDefEq.respectTransparency false in
/-- Openness of the rank-one image is exactly the condition for the saturation
to be attained by an actual positive-exponent rational widening. -/
theorem isOpen_image_iff_exists_rationalWidening_eq_saturation {d : A} {bs : List A}
    (ha : Admits d bs) :
    let p := nativeMap (D.pointMap hTop)
    IsOpen (p '' domain v d bs) ↔ ∃ n : ℕ, 0 < n ∧
      (D.rationalWidening hTop d bs ha n : Set X) = p ⁻¹' (p '' domain v d bs) := by
  dsimp only
  let p := nativeMap (D.pointMap hTop)
  constructor
  · intro hW
    obtain ⟨n, hn, hEq⟩ := D.exists_rationalWidening_eq_saturatedOpenHull hTop realize ha hW
    exact ⟨n, hn, congrArg (fun V : Opens X ↦ (V : Set X)) hEq⟩
  · rintro ⟨n, _, hEq⟩
    have hs : Function.Surjective p := fun y ↦
      ⟨D.rankOneSection realize y, D.point_rankOneSection realize y⟩
    have hq := (D.isProperMap_pointMap hTop).isClosedMap.isQuotientMap p.hom.continuous hs
    exact hq.isCoinducing.isOpen_preimage.1 (hEq ▸ (D.rationalWidening hTop d bs ha n).isOpen)

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- On the literal compact chart, a rational widening attains the saturation
after taking its trace exactly when the relative rank-one image is open. -/
theorem isOpen_relativeImage_iff_exists_rationalWidening_trace_eq_saturation
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X))
    {d : A} {bs : List A} (ha : Admits d bs) (hle : rationalOpen (v := v) hTop d bs ha ≤ U) :
    let q := openChartMap (nativeMap (D.pointMap hTop)) U
    let S := ↑((Opens.toTopCat (TopCat.of X)).obj U)
    let R := ((Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha) : Set S)
    IsOpen (q '' R) ↔ ∃ n : ℕ, 0 < n ∧
      ((Opens.map U.inclusion').obj (D.rationalWidening hTop d bs ha n) : Set S) =
        q ⁻¹' (q '' R) := by
  dsimp only
  let q := openChartMap (nativeMap (D.pointMap hTop)) U
  constructor
  · intro hW
    obtain ⟨n, hn, hEq⟩ := D.exists_rationalWidening_trace_eq_saturatedOpenHull
      hTop realize U hU ha hle hW
    let S := ↑((Opens.toTopCat (TopCat.of X)).obj U)
    have hSet := congrArg (fun V : Opens S ↦ (V : Set S)) hEq
    exact ⟨n, hn, hSet⟩
  · rintro ⟨n, _, hEq⟩
    let : CompactSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) :=
      isCompact_iff_compactSpace.mp hU
    have hs : Function.Surjective q := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hq := q.hom.continuous.isClosedMap.isQuotientMap q.hom.continuous hs
    exact hq.isCoinducing.isOpen_preimage.1 (hEq ▸
      ((Opens.map U.inclusion').obj (D.rationalWidening hTop d bs ha n)).isOpen)

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
