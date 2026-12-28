module

public import HigherToposTheory.Chapter7.CalibratedSpaceChartCounit
public import HigherToposTheory.Chapter7.PointFiberSheafCounit
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Gluing the actual counit on calibrated charts

For an open chart and its literal image, the canonical direct-image square
gives a comparison with the smaller chart counit. Saturation and openness of
the image make this an open base-change square. Restrictions to an open cover
of the source then detect invertibility of the counit on such charts.
-/

public section

open CategoryTheory Opposite SSet Set TopCat TopologicalSpace Topology
open scoped Simplicial NNReal

universe u v w

namespace HigherToposTheory.SpectralQuotientSheafDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Open embeddings whose ranges cover the original space jointly detect
isomorphisms of sheaves, using the basis of opens contained in a range. -/
theorem isIso_of_forall_openEmbeddingRestrictions
    {X : Type v} [TopologicalSpace X] {ι : Type w} {V : ι → Type v}
    [∀ i, TopologicalSpace (V i)] (j : ∀ i, C(V i, X)) (hj : ∀ i, IsOpenEmbedding (j i))
    (hCover : ∀ x, ∃ i, x ∈ Set.range (j i))
    {C : SSet.{v}} [C.Quasicategory]
    {F G : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌}
    (e : Edge F G)
    (he : ∀ i, IsIso (HomotopyCategory.homMk (e.map (sheafOpenRestriction (hj i) C)))) :
    IsIso (HomotopyCategory.homMk e) := by
  let U (i : ι) := imageOpens (hj i) ⊤
  let B : Set (Opens X) := { W | ∃ i, W ≤ U i }
  have hB : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, y, rfl⟩ := hCover x
    exact ⟨W ⊓ U i, ⟨i, inf_le_right⟩, ⟨hx, y, Opens.mem_top _, rfl⟩, inf_le_left⟩
  refine isIso_homMk_of_forall_mem_basis hB ?_ ?_
  · rintro W ⟨i, hi⟩ T _
    exact ⟨i, inf_le_left.trans hi⟩
  · rintro W ⟨i, hi⟩
    let O := preimageOpens (j i) W
    have hW : imageOpens (hj i) O = W := imageOpens_preimageOpens_of_le (hj i) hi
    have hIso := (mapHomotopyCategory (sheafEvaluation C O)).map_isIso
      (HomotopyCategory.homMk (e.map (sheafOpenRestriction (hj i) C)))
    rw [SSet.mapHomotopyCategory_map_homMk] at hIso
    refine isIso_homMk_of_edge_eq _ _ ?_ hIso
    change (e.map (sheafOpenRestriction (hj i) C ≫ sheafEvaluation C O)).edge =
      (sheafValueMap e W).edge
    rw [sheafOpenRestriction_sheafEvaluation, hW]
    rfl

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (U : Opens X)

/-- The inclusion of the literal rank-one image of the chart. -/
def openChartImageInclusion : C(p '' (U : Set X), Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private abbrev sourceInclusion := uliftContinuousMap.{u, u + 1} U.inclusion'.hom
private abbrev imageInclusion := uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U)
private abbrev localMap := uliftContinuousMap.{u, u + 1} (openChartMap p U).hom

/-- Open restriction on the literal source chart, on homotopy categories. -/
abbrev hoOpenChartRestriction :=
  mapHomotopyCategory (sheafOpenRestriction (j := uliftContinuousMap.{u, u + 1} U.inclusion'.hom)
    U.isOpenEmbedding.uliftMap spaces.{u})

/-- The same-site open restriction adjunction for the literal source chart. -/
def openChartRestrictionAdjunction :
    hoOpenChartRestriction U ⊣ mapHomotopyCategory (sheafDirectImage
      (uliftContinuousMap.{u, u + 1} U.inclusion'.hom) spaces.{u}) :=
  (sheafOpenRestriction_isLeftAdjoint (j := sourceInclusion U)
    U.isOpenEmbedding.uliftMap spaces.{u}).nonempty_adjunction.some

/-- The chosen inverse image for the inclusion of the literal image, with its direct image. -/
def openChartImageAdjunction :
    mapHomotopyCategory (sheafPullback
      (uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U))) ⊣
    mapHomotopyCategory (sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U)) spaces.{u}) :=
  (sheafPullback_isLeftAdjoint (imageInclusion p U)).nonempty_adjunction.some

/-- The two original composite direct images on the literal chart square agree. -/
def openChartDirectImageIso :
    mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} U.inclusion'.hom) spaces.{u}) ⋙
      mapHomotopyCategory (spaceReadbackDirectImage p) ≅
    mapHomotopyCategory (spaceReadbackDirectImage (openChartMap p U)) ⋙
      mapHomotopyCategory (sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (openChartImageInclusion p U)) spaces.{u}) :=
  strictSquareIso (sheafDirectImage_square spaces.{u}
    (p := uliftContinuousMap.{u, u + 1} p.hom) (p' := localMap p U)
    (i := imageInclusion p U) (i' := sourceInclusion U) fun _ ↦ rfl)

variable
  (adj : mapHomotopyCategory (spaceReadbackInverseImage p) ⊣
    mapHomotopyCategory (spaceReadbackDirectImage p))
  (adjU : mapHomotopyCategory (spaceReadbackInverseImage (openChartMap p U)) ⊣
    mapHomotopyCategory (spaceReadbackDirectImage (openChartMap p U)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The actual counit restricts to the smaller chart counit composed with the
inverse image of the canonical Beck–Chevalley mate. -/
theorem openChart_counit
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    let square := openChartDirectImageIso p U
    let θ := (((openChartImageAdjunction p U).comp adjU).ofNatIsoRight square.symm).leftAdjointUniq
      (adj.comp (openChartRestrictionAdjunction U))
    (mapHomotopyCategory (spaceReadbackInverseImage (openChartMap p U))).map
        ((pushPullTransform (openChartImageAdjunction p U) (openChartRestrictionAdjunction U)
          square.hom).app F) ≫ adjU.counit.app ((hoOpenChartRestriction U).obj F) =
      θ.hom.app ((mapHomotopyCategory (spaceReadbackDirectImage p)).obj F) ≫
        (hoOpenChartRestriction U).map (adj.counit.app F) :=
  pushPullTransform_counit adj (openChartRestrictionAdjunction U)
    (openChartImageAdjunction p U) adjU (openChartDirectImageIso p U) F

/-- An open, saturated image gives a genuine open base-change square, so its
Beck–Chevalley mate is invertible for the chosen adjoints. -/
theorem isIso_openChartPushPullTransform (hImage : IsOpen (p '' (U : Set X)))
    (hSat : IsWideNeighborhood p U U) :
    IsIso (pushPullTransform (openChartImageAdjunction p U) (openChartRestrictionAdjunction U)
      (openChartDirectImageIso p U).hom) := by
  apply (isLeftAdjointable_iff_isIso_pushPullTransform _ _ _).1
  change IsLeftAdjointableSquare (openChartDirectImageIso p U)
  unfold openChartDirectImageIso
  refine isLeftAdjointableSquare_sheafDirectImage_open
    (p := uliftContinuousMap.{u, u + 1} p.hom) (p' := localMap p U)
    (j := imageInclusion p U) (j' := sourceInclusion U) spaces.{u}
    hImage.isOpenEmbedding_subtypeVal.uliftMap U.isOpenEmbedding.uliftMap (fun _ ↦ rfl) ?_
  intro x y h
  have hx : x.down ∈ U := by
    obtain ⟨z, hz, he⟩ := y.down.property
    exact hSat ⟨z, hz, he.trans (congrArg ULift.down h).symm⟩
  refine ⟨ULift.up ⟨x.down, hx⟩, rfl, ULift.ext (Subtype.ext ?_)⟩
  exact congrArg ULift.down h

/-- On an open saturated chart, the restriction of the actual ambient counit
is invertible exactly when the actual smaller chart counit is invertible. -/
theorem isIso_openChart_counit_iff (hImage : IsOpen (p '' (U : Set X)))
    (hSat : IsWideNeighborhood p U U)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso ((hoOpenChartRestriction U).map (adj.counit.app F)) ↔
      IsIso (adjU.counit.app ((hoOpenChartRestriction U).obj F)) := by
  have := isIso_openChartPushPullTransform p U hImage hSat
  let square := openChartDirectImageIso p U
  let θ := (((openChartImageAdjunction p U).comp adjU).ofNatIsoRight square.symm).leftAdjointUniq
    (adj.comp (openChartRestrictionAdjunction U))
  rw [← isIso_comp_left_iff (θ.hom.app ((mapHomotopyCategory (spaceReadbackDirectImage p)).obj F)),
    ← openChart_counit p U adj adjU F]
  exact isIso_comp_left_iff _ _

/-- Under a closed surjection, a saturated source open has open image. -/
theorem isOpen_openChartImage_of_saturated (hc : IsClosedMap p) (hs : Function.Surjective p)
    (hSat : IsWideNeighborhood p U U) : IsOpen (p '' (U : Set X)) := by
  have h : (p '' (U : Set X))ᶜ = p '' ((U : Set X)ᶜ) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, fun hx ↦ hy ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, h⟩
      exact hx (hSat ⟨z, hz, h⟩)
  exact isClosed_compl_iff.mp (h.symm ▸ hc _ U.isOpen.isClosed_compl)

omit adjU in
/-- For a cover by saturated original opens, the smaller chart counits jointly
detect the given ambient counit. No disjointness of the images is needed. -/
theorem isIso_openChartCounit_iff_of_saturatedOpenCover
    {ι : Type w} (W : ι → Opens X) (hCover : ∀ x, ∃ i, x ∈ W i)
    (hc : IsClosedMap p) (hs : Function.Surjective p)
    (hSat : ∀ i, IsWideNeighborhood p (W i) (W i))
    (adjW : ∀ i, mapHomotopyCategory (spaceReadbackInverseImage (openChartMap p (W i))) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage (openChartMap p (W i))))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso (adj.counit.app (HomotopyCategory.mk F)) ↔
      ∀ i, IsIso ((adjW i).counit.app (HomotopyCategory.mk (spaceChartRestriction (W i) F))) := by
  let ε := adj.counit.app (HomotopyCategory.mk F)
  have hLoc (i : ι) := isIso_openChart_counit_iff p (W i) adj (adjW i)
    (isOpen_openChartImage_of_saturated p (W i) hc hs (hSat i)) (hSat i) (HomotopyCategory.mk F)
  constructor
  · intro h i
    exact (hLoc i).1 ((hoOpenChartRestriction (W i)).map_isIso ε)
  · intro h
    change IsIso ε
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ε
    rw [← he]
    refine isIso_of_forall_openEmbeddingRestrictions (fun i ↦ sourceInclusion (W i))
      (fun i ↦ (W i).isOpenEmbedding.uliftMap) ?_ e ?_
    · intro x
      obtain ⟨i, hi⟩ := hCover x.down
      exact ⟨i, ULift.up ⟨x.down, hi⟩, rfl⟩
    · intro i
      rw [← SSet.mapHomotopyCategory_map_homMk, he]
      exact (hLoc i).2 (h i)

end

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)

variable {A k X : Type u} {G : X → Type u}
  [CommRing A] [Field k] [PseudoMetricSpace A] [IsTopologicalRing A] [TopologicalSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : k →+* A}
  {rk : k →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = rationalTopology v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- On an actual compact calibrated chart, a covering family of saturated
rational traces detects the chosen counit by the counits on their literal
smaller charts. -/
theorem isIso_calibratedChartCounit_iff_of_saturatedRationalCover
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X))
    {ι : Type w} (d : ι → A) (bs : ι → List A) (ha : ∀ a, Admits (d a) (bs a))
    (hCover : ∀ x : U, ∃ a, x.val ∈ domain v (d a) (bs a))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let q := openChartMap (nativeMap (D.pointMap hTop)) U
    let W := fun a ↦ (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop (d a) (bs a) (ha a))
    ∀ (_hSat : ∀ a, IsWideNeighborhood q (W a) (W a))
      (adj : mapHomotopyCategory (spaceReadbackInverseImage q) ⊣
        mapHomotopyCategory (spaceReadbackDirectImage q))
      (adjW : ∀ a, mapHomotopyCategory (spaceReadbackInverseImage (openChartMap q (W a))) ⊣
        mapHomotopyCategory (spaceReadbackDirectImage (openChartMap q (W a)))),
      IsIso (adj.counit.app (HomotopyCategory.mk (spaceChartRestriction U F))) ↔
        ∀ a, IsIso ((adjW a).counit.app
          (HomotopyCategory.mk (spaceChartRestriction (W a) (spaceChartRestriction U F)))) := by
  dsimp only
  intro hSat adj adjW
  let q := openChartMap (nativeMap (D.pointMap hTop)) U
  let W := fun a ↦ (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop (d a) (bs a) (ha a))
  have : CompactSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) := isCompact_iff_compactSpace.mp hU
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact isIso_openChartCounit_iff_of_saturatedOpenCover q adj W hCover
    q.hom.continuous.isClosedMap hs hSat adjW (spaceChartRestriction U F)

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
