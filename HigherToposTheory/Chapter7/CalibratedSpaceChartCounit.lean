module

public import HigherToposTheory.Chapter7.CompactOpenPullbackReadback
public import HigherToposTheory.Chapter7.CalibratedValuationCellLike
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter7.SpectralValuativeCellLike
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import all HigherToposTheory.Chapter7.SpaceRationalChartReadback

/-!
# The actual counit on a compact calibrated chart

A compact open chart with a chosen generic in each point fiber has a fully
faithful inverse image when the Hausdorff rank-one target has finite covering
dimension. Colimit readback on all rational domains of the chart detects
invertibility of the actual counit of the smaller chart map.
-/

public section

open CategoryTheory MonoidalClosed Opposite Set SSet TopCat TopologicalSpace Topology
open SSet.HomotopyCategory (homMk)
open scoped Simplicial NNReal

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

section Readback

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- If the two canonical compact-image readback cones are colimiting, the actual
counit is invertible on sections at their common test open. The right triangle
makes the counit invertible at each preimage of a target neighborhood. -/
theorem isIso_spaceReadbackCounit_sheafEvaluation_of_readback (K : Opens X)
    (adj : mapHomotopyCategory (spaceReadbackInverseImage p) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage p))
    (hp : SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage p))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hSource : IsColimitDiagram (spaceDirectImageReadback p K
      ((spaceReadbackDirectImage p ≫ spaceReadbackInverseImage p).app (op ⦋0⦌) F)))
    (hTarget : IsColimitDiagram (spaceDirectImageReadback p K F)) :
    IsIso ((mapHomotopyCategory
      (sheafEvaluation spaces.{u} (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K))).map
      (adj.counit.app (HomotopyCategory.mk F))) := by
  let L := spaceReadbackInverseImage p
  let R := spaceReadbackDirectImage p
  let G := (R ≫ L).app (op ⦋0⦌) F
  let ε := adj.counit.app (HomotopyCategory.mk F)
  have hff := hp.ordinary.some
  let : (mapHomotopyCategory L).Full := hff.full
  let : (mapHomotopyCategory L).Faithful := hff.faithful
  have hR : IsIso ((mapHomotopyCategory R).map ε) :=
    isIso_of_hom_comp_eq_id _ (adj.right_triangle_components (HomotopyCategory.mk F))
  change HomotopyCategory.mk G ⟶ HomotopyCategory.mk F at ε
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ε
  let C := spaces.{u}
  let N := nerve (Opens (ULift.{u + 1} X))ᵒᵖ
  let e' : Edge ((functorSimplicialSetVertexEquiv N C).symm (sheafDiagram G))
      ((functorSimplicialSetVertexEquiv N C).symm (sheafDiagram F)) :=
    (e.map (sheavesOfSpace (ULift.{u + 1} X) C).ι).ofEq
      (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        sheafDiagram, Equiv.apply_symm_apply]; rfl)
      (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        sheafDiagram, Equiv.apply_symm_apply]; rfl)
  let H := functorSimplicialSetEdgeEquiv (sheafDiagram G) (sheafDiagram F) e'
  have hEval (W : Opens (ULift.{u + 1} X)) :
      LeftKanExtensionComparison.IsIsoAt H.h (posetOpVertex W) ↔
      IsIso ((mapHomotopyCategory (sheafEvaluation C W)).map ε) := by
    have hEdge : cylinderEdge H.h (posetOpVertex W) = (e.map (sheafEvaluation C W)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [cylinderEdge, Equiv.symm_apply_apply]
      exact ((SSet.yonedaEquiv_symm_comp (X := (ihom N).obj C)
        e'.edge (evalAtVertex (posetOpVertex W) C)).symm.trans
        (comp_evalAtVertex (posetOpVertex W) _)).symm
    rw [← he, SSet.mapHomotopyCategory_map_homMk]
    exact ⟨isIso_homMk_of_edge_eq _ _ hEdge, isIso_homMk_of_edge_eq _ _ hEdge.symm⟩
  let J := nerve (AsSmall.{u + 1} (RankOneImageNeighborhoods p K)ᵒᵖ)
  let c : simplicialRightCone J ⟶ N :=
    simplicialRightConeFunctor.map (nerveMap (wideReadbackLiftIndex (wideNeighborhoodPreimage p K))) ≫
      nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K)
  have h₀ : IsColimitDiagram (c ≫ ι₀ ≫ H.h) := by
    rw [H.h₀]
    exact hSource
  have h₁ : IsColimitDiagram (c ≫ ι₁ ≫ H.h) := by
    rw [H.h₁]
    exact hTarget
  have hApex := LeftKanExtensionComparison.isIsoAt_colimitConeApex h₀ h₁ (by
    intro k
    obtain ⟨k, rfl⟩ := nerveVertex_surjective k
    let V := (AsSmall.down.obj k).unop
    let W := Homeomorph.ulift.{u + 1, u}.opensCongr.symm V.val
    have hk : (simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) (nerveVertex k) =
        posetOpVertex (preimageOpens (uliftContinuousMap.{u, u + 1} p.hom) W) := by
      dsimp only [c]
      simp only [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map]
      change (_ ≫ simplicialJoinInl _ Δ[0] ≫ nerveCoconeDiagram _).app _ _ = _
      simp only [nerveCoconeDiagram_inl]
      exact ComposableArrows.ext₀ rfl
    rw [hk]
    apply (hEval _).2
    rw [← sheafDirectImage_sheafEvaluation]
    have h := (mapHomotopyCategory (sheafEvaluation C W)).map_isIso ((mapHomotopyCategory R).map ε)
    rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at h
    rw [← he, SSet.mapHomotopyCategory_map_homMk]
    exact h)
  have hc : colimitConeApex c =
      posetOpVertex (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K) := by
    change SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ c) = _
    change SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫
      simplicialJoinBifunctor.map (Prod.mkHom
        (nerveMap (wideReadbackLiftIndex (wideNeighborhoodPreimage p K))) (𝟙 _)) ≫
      nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K)) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, nerveCoconeDiagram_inr,
      Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  rw [hc] at hApex
  exact (hEval _).1 hApex

end Readback

variable {X Y : TopCat.{u}} [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y]
    (p : X ⟶ Y) (U : Opens X)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the actual compact open chart to its literal
image is fully faithful, using the original generic points of its fibers. -/
theorem isFullyFaithful_sheafPullback_openChartMap {n : ℕ} (hDim : HasCoveringDimLE Y n)
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hs : ∀ y, p (η y) = y)
    (hU : IsCompact (U : Set X)) :
    SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage (openChartMap p U)) := by
  let q := openChartMap p U
  let S := ↑((Opens.toTopCat X).obj U)
  have hImage : IsCompact (p '' (U : Set X)) := hU.image p.hom.continuous
  have : CompactSpace (p '' (U : Set X)) := isCompact_iff_compactSpace.mp hImage
  have : CompactSpace S := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace S := U.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace S := U.isOpenEmbedding.prespectralSpace
  have hp := SpectralValuativeCellLike.isProperGeometricMorphism_of_coherent_to_locallyCompact_t2 q.hom
  apply ((CellLikeProperMorphisms.isToposCellLike_iff_hasFiberwiseTrivialShape
    (p := q.hom) (hDim.of_isClosed hImage.isClosed) hp).2 ?_).2
  intro y
  let z : (q.hom ⁻¹' {y} : Set U) :=
    ⟨openChartGeneric p U η hg y, openChartMap_generic p U η hg hs y⟩
  have hz (x : (q.hom ⁻¹' {y} : Set U)) : z ⤳ x := by
    apply (subtype_specializes_iff _ _).2
    have hq : q x.val = y := x.property
    let t : U := x.val
    exact (congrArg (fun y ↦ openChartGeneric p U η hg y ⤳ t) hq).mp
      (openChartGeneric_specializes p U η hg t)
  have : IrreducibleSpace (q.hom ⁻¹' {y} : Set U) :=
    SpectralValuativeQuotient.irred_of_generic z hz
  exact SpectralValuativeCellLike.hasTrivialSheafShape_ulift_of_irreducible _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical readback of a pulled-back sheaf at the trace of a compact open. -/
private theorem isColimitDiagram_spaceDirectImageReadback_pullback_openChart
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hs : ∀ y, p (η y) = y)
    (hU : IsCompact (U : Set X)) {W : Opens X} (hWU : W ≤ U) (hW : IsCompact (W : Set X))
    (hp : SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage (openChartMap p U)))
    (B : (sheavesOfSpace (ULift.{u + 1} (p '' (U : Set X))) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceDirectImageReadback (openChartMap p U) ((Opens.map U.inclusion').obj W)
      ((spaceReadbackInverseImage (openChartMap p U)).app (op ⦋0⦌) B)) := by
  have : QuasiSeparatedSpace ↑((Opens.toTopCat X).obj U) :=
    U.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace ↑((Opens.toTopCat X).obj U) :=
    U.isOpenEmbedding.prespectralSpace
  have : CompactSpace (p '' (U : Set X)) :=
    isCompact_iff_compactSpace.mp (hU.image p.hom.continuous)
  have hV : IsCompact (((Opens.map U.inclusion').obj W) : Set ↑((Opens.toTopCat X).obj U)) := by
    apply U.isOpenEmbedding.isInducing.isCompact_preimage' hW
    rw [Opens.set_range_inclusion' U]
    exact hWU
  exact isColimitDiagram_spaceDirectImageReadback_pullback _ _
    (openChartGeneric p U η hg) (openChartGeneric_specializes p U η hg)
    (openChartMap_generic p U η hg hs) hp hV B

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ y : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative y))

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The trace of the canonical rational widening cone is colimiting when the
actual smaller-chart counit on the restricted sheaf is invertible. -/
theorem spaceRationalTraceCounitComparison_of_coveringDim {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n)
    (U : Opens (TopCat.of X)) (d : A) (bs : List A) (ha : Admits d bs)
    (hU : IsCompact (U : Set X)) (hle : rationalOpen (v := v) hTop d bs ha ≤ U)
    (hc : IsCompact (domain v d bs))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let q := openChartMap (nativeMap (D.pointMap hTop)) U
    ∀ adj : mapHomotopyCategory (spaceReadbackInverseImage q) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage q),
      IsIso (adj.counit.app (HomotopyCategory.mk (spaceChartRestriction U F))) →
      IsColimitDiagram (D.spaceRationalWideningTraceReadback hTop U d bs ha F) := by
  dsimp only
  intro adj hε
  apply (D.isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage
    hTop realize U d bs ha F hU hle).2
  apply spaceDirectImageReadback_of_isIso_counit _ _ adj _ _ hε
  let p := nativeMap (D.pointMap hTop)
  let η := D.rankOneSection realize
  have hg := D.rankOneSection_specializes hTop realize
  have hs := D.point_rankOneSection realize
  exact isColimitDiagram_spaceDirectImageReadback_pullback_openChart p U η hg hs hU hle hc
    (isFullyFaithful_sheafPullback_openChartMap p U hDim η hg hs hU) _

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- On the same compact calibrated chart, the actual counit is invertible exactly
when the canonical rational trace cones are colimiting for all admitted rational
domains contained in the chart. -/
theorem isIso_spaceChartCounit_iff_rationalWideningTraceReadback {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n)
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X))
    (hCompact : ∀ d bs (ha : Admits d bs),
      rationalOpen (v := v) hTop d bs ha ≤ U → IsCompact (domain v d bs))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let q := openChartMap (nativeMap (D.pointMap hTop)) U
    ∀ adj : mapHomotopyCategory (spaceReadbackInverseImage q) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage q),
      IsIso (adj.counit.app (HomotopyCategory.mk (spaceChartRestriction U F))) ↔
        ∀ d bs (ha : Admits d bs), rationalOpen (v := v) hTop d bs ha ≤ U →
          IsColimitDiagram (D.spaceRationalWideningTraceReadback hTop U d bs ha F) := by
  dsimp only
  intro adj
  refine ⟨fun h d bs ha hle ↦ D.spaceRationalTraceCounitComparison_of_coveringDim hTop realize
    hDim U d bs ha hU hle (hCompact d bs ha hle) F adj h, ?_⟩
  intro h
  let p := nativeMap (D.pointMap hTop)
  let q := openChartMap p U
  let η := D.rankOneSection realize
  have hg := D.rankOneSection_specializes hTop realize
  have hs := D.point_rankOneSection realize
  have hff := isFullyFaithful_sheafPullback_openChartMap p U hDim η hg hs hU
  let S := ↑((Opens.toTopCat (TopCat.of X)).obj U)
  let φ := (Homeomorph.ulift.{u + 1, u} (X := S)).opensCongr
  let B : Set (Opens S) := {V | ∃ d bs, ∃ ha : Admits d bs,
    rationalOpen (v := v) hTop d bs ha ≤ U ∧
      (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha) = V}
  have hB : Opens.IsBasis B := rational_open_basis_in_chart (v := v) hTop U
  have hLift : Opens.IsBasis {V | φ V ∈ B} := by
    refine Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ ?_
    obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.1 hB
      (show x.down ∈ (φ V : Set S) from hx)
    refine ⟨φ.symm W, ?_, hxW, ?_⟩
    · change φ (φ.symm W) ∈ B
      simpa only [φ.apply_symm_apply] using hW
    · simpa only [φ.symm_apply_apply] using φ.symm.monotone hWV
  have hInf : ∀ V W : Opens S, V ∈ B → W ∈ B → V ⊓ W ∈ B := by
    rintro _ _ ⟨d, bs, ha, hle, rfl⟩ ⟨e, cs, hb, hle', rfl⟩
    obtain ⟨f, ns, hf, he⟩ := rationalDomains_inf_mem (v := v) hTop
      _ ⟨d, bs, ha, rfl⟩ _ ⟨e, cs, hb, rfl⟩
    exact ⟨f, ns, hf, he.trans_le (inf_le_left.trans hle), by rw [he]; rfl⟩
  let F' := spaceChartRestriction U F
  let ε := adj.counit.app (HomotopyCategory.mk F')
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ε
  change IsIso ε
  rw [← he]
  refine isIso_homMk_of_forall_mem_basis hLift (fun V hV W hW ↦ ?_) fun V hV ↦ ?_
  · change φ (V ⊓ W) ∈ B
    rw [φ.map_inf]
    exact hInf _ _ hV hW
  · obtain ⟨d, bs, ha, hle, hV⟩ := hV
    have hV' : φ.symm ((Opens.map U.inclusion').obj
        (rationalOpen (v := v) hTop d bs ha)) = V :=
      (congrArg φ.symm hV).trans (φ.symm_apply_apply V)
    have hTarget := (D.isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage
      hTop realize U d bs ha F hU hle).1 (h d bs ha hle)
    have hSource := isColimitDiagram_spaceDirectImageReadback_pullback_openChart p U η hg hs
      hU hle (hCompact d bs ha hle) hff ((spaceReadbackDirectImage q).app (op ⦋0⦌) F')
    have hEval := isIso_spaceReadbackCounit_sheafEvaluation_of_readback q _ adj hff F' hSource hTarget
    change IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} (φ.symm _))).map ε) at hEval
    rw [hV', ← he, SSet.mapHomotopyCategory_map_homMk] at hEval
    exact isIso_homMk_of_edge_eq (e.map (sheafEvaluation spaces.{u} V)) (sheafValueMap e V) rfl hEval

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
