module

public import HigherToposTheory.Chapter7.RationalChartSheafRestriction
public import HigherToposTheory.Chapter7.OpenRestriction
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.InverseImageSheaves

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter7.SheafGerms
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Space-valued readback on a smaller rational chart

The restriction cocone on the actual wide neighborhoods has its apex at the
original test open. The two final functors from the set-valued comparison, from
rational enlargements to ambient wide neighborhoods and from ambient to chart
wide neighborhoods, have cofinal nerves. The second property uses filtered
comma categories and therefore detects colimits in any quasicategory.

We use the universe-lifted opens of the actual chart, as in the Book's sheaf
inverse image. The traced diagram is a restriction of the specified intrinsic
cocone, retaining its apex and the restriction maps.
-/

public section

open CategoryTheory Limits Opposite SSet TopCat TopologicalSpace Topology
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory
namespace SpectralQuotientSheafDescent

noncomputable section

private theorem isCofinal_nerveMap_of_filtered_final {J L : Type v}
    [SmallCategory J] [SmallCategory L] [Quiver.IsThin L]
    [IsFilteredOrEmpty J] (f : J ⥤ L) [f.Final] : IsCofinal (nerveMap f) := by
  refine (isCofinal_nerveMap_iff f).2 fun l ↦ ?_
  have : CategoryTheory.IsFiltered (StructuredArrow l f) :=
    isFiltered_structuredArrow_of_isFiltered_of_exists f l
      (let ⟨a⟩ := (inferInstance : Nonempty (StructuredArrow l f)); ⟨a.right, ⟨a.hom⟩⟩)
      (fun {_} g h ↦ ⟨_, 𝟙 _, congrArg (fun k ↦ k ≫ _) (Subsingleton.elim g h)⟩)
  exact isWeaklyContractible_nerve_of_isFiltered

/-- The same indexing functor after raising the universe of its objects and morphisms. -/
abbrev wideReadbackLiftIndex {J L : Type u} [SmallCategory J] [SmallCategory L] (f : J ⥤ L) :
    AsSmall.{v} J ⥤ AsSmall.{v} L :=
  AsSmall.down ⋙ f ⋙ AsSmall.up

private theorem isCofinal_nerveMap_liftedIndex {J L : Type u}
    [SmallCategory J] [SmallCategory L] [Quiver.IsThin L] [IsFilteredOrEmpty J]
    (f : J ⥤ L) [f.Final] : IsCofinal (nerveMap (wideReadbackLiftIndex.{u, v} f)) := by
  let : IsFilteredOrEmpty (AsSmall.{v} J) :=
    IsFilteredOrEmpty.of_final (AsSmall.equiv (C := J)).functor
  let : Quiver.IsThin (AsSmall.{v} L) := fun _ _ ↦ ⟨fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩
  let : (wideReadbackLiftIndex.{u, v} f).Final :=
    Functor.final_equivalence_comp (F := (AsSmall.equiv (C := J)).inverse)
      (G := f ⋙ (AsSmall.equiv (C := L)).functor)
  exact isCofinal_nerveMap_of_filtered_final _

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

abbrev wideReadbackLiftOpens (X : TopCat.{u}) :
    AsSmall.{u + 1} (Opens X)ᵒᵖ ⥤ (Opens (ULift.{u + 1} X))ᵒᵖ :=
  { obj U := op (Homeomorph.ulift.{u + 1, u}.opensCongr.symm (AsSmall.down.obj U).unop)
    map f := (homOfLE (Homeomorph.ulift.opensCongr.symm.monotone (AsSmall.down.map f).unop.le)).op }

/-- The cocone of actual restrictions to `K`, before applying the sheaf diagram. -/
def spaceWideNeighborhoodIndexCone (K : Opens X) :
    Cocone (AsSmall.down ⋙
      (Monotone.functor (f := fun W : WideNeighborhoods p K ↦ W.val) (fun _ _ h ↦ h)).op ⋙
      AsSmall.up ⋙ wideReadbackLiftOpens X) where
  pt := op (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K)
  ι.app W := (homOfLE
    (Homeomorph.ulift.opensCongr.symm.monotone ((AsSmall.down.obj W).unop.property.le p))).op
  ι.naturality _ _ _ := Subsingleton.elim _ _

/-- The specified right cone of space-valued sections over the wide neighborhoods. -/
abbrev spaceWideNeighborhoodReadback (K : Opens X) {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightCone (nerve (AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ)) ⟶ C :=
  nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K) ≫ sheafDiagram F

set_option backward.isDefEq.respectTransparency false in
/-- The apex is the section value on the original test domain. -/
theorem spaceWideNeighborhoodReadback_apex (K : Opens X) {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    colimitConeApex (spaceWideNeighborhoodReadback p K F) =
      sheafValue F (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K) := by
  change SSet.yonedaEquiv (simplicialJoinInr (nerve (AsSmall (WideNeighborhoods p K)ᵒᵖ)) Δ[0] ≫
    nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K) ≫ sheafDiagram F) = _
  rw [nerveCoconeDiagram_inr_assoc, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a wide-neighborhood vertex the base of the cone is the actual section value. -/
theorem spaceWideNeighborhoodReadback_stage (K : Opens X) {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌)
    (W : WideNeighborhoods p K) :
    ((simplicialRightConeDiagram.app _ ≫ spaceWideNeighborhoodReadback p K F).app
      (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op W)))) =
      sheafValue F (Homeomorph.ulift.{u + 1, u}.opensCongr.symm W.val) := by
  change (simplicialJoinInl (nerve (AsSmall (WideNeighborhoods p K)ᵒᵖ)) Δ[0] ≫
    nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K) ≫ sheafDiagram F).app _ _ = _
  rw [nerveCoconeDiagram_inl_assoc]
  rfl

variable (K : Opens X)

/-- The open neighborhoods of the rank-one image of the test domain. -/
abbrev RankOneImageNeighborhoods :=
  {V : Opens Y // p '' (K : Set X) ⊆ (V : Set Y)}

/-- The actual inverse images of these neighborhoods are wide neighborhoods. -/
abbrev wideNeighborhoodPreimage :
    (RankOneImageNeighborhoods p K)ᵒᵖ ⥤ (WideNeighborhoods p K)ᵒᵖ :=
  (Monotone.functor (f := fun V : RankOneImageNeighborhoods p K ↦
      ⟨(Opens.map p).obj V.val, fun _ hx ↦ V.property hx⟩)
    (fun _ _ h ↦ ((Opens.map p).map (homOfLE h)).le)).op

/-- When the map is closed, inverse images of the neighborhoods of the rank-one
image are cofinal in the actual wide neighborhoods. -/
theorem isCofinal_wideNeighborhoodPreimage (hc : IsClosedMap p) :
    IsCofinal (nerveMap (wideReadbackLiftIndex.{u, u + 1} (wideNeighborhoodPreimage p K))) := by
  let g := wideNeighborhoodPreimage p K
  let : IsFilteredOrEmpty (RankOneImageNeighborhoods p K)ᵒᵖ :=
    (isFiltered_openNbhds (p '' (K : Set X))).toIsFilteredOrEmpty
  let : g.Final := Functor.final_of_exists_of_isFiltered _ (fun W ↦ by
      obtain ⟨V, hKV, hVW⟩ := (isWideNeighborhood_iff_exists_preimage p hc).1 W.unop.property
      let V' : RankOneImageNeighborhoods p K := ⟨V, by
        rintro _ ⟨x, hx, rfl⟩
        exact hKV hx⟩
      exact ⟨op V', ⟨(homOfLE hVW).op⟩⟩)
    (fun {_ Z} f f' ↦ ⟨Z, 𝟙 Z, congrArg (fun k ↦ k ≫ _) (Subsingleton.elim f f')⟩)
  exact isCofinal_nerveMap_liftedIndex g

/-- The restriction cocone from sections of the direct image on neighborhoods
of the rank-one image to sections on the original test open. -/
abbrev spaceDirectImageReadback {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightCone (nerve (AsSmall.{u + 1} (RankOneImageNeighborhoods p K)ᵒᵖ)) ⟶ C :=
  simplicialRightConeFunctor.map (nerveMap (wideReadbackLiftIndex (wideNeighborhoodPreimage p K))) ≫
    spaceWideNeighborhoodReadback p K F

set_option backward.isDefEq.respectTransparency false in
/-- This cone has the actual direct-image diagram over the indicated neighborhoods
as its base. Its legs are the same restriction maps as for wide neighborhoods. -/
theorem spaceDirectImageReadback_base {C : SSet.{u + 1}} [C.Quasicategory]
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeDiagram.app _ ≫ spaceDirectImageReadback p K F =
      nerveMap (AsSmall.down ⋙ (openNbhdsInclusion (p '' (K : Set X))) ⋙
        AsSmall.up ⋙ wideReadbackLiftOpens Y) ≫
      sheafDiagram ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p.hom) C).app (op ⦋0⦌) F) := by
  let pr := preimageOpens (uliftContinuousMap.{u, u + 1} p.hom)
  have hP : sheafDiagram
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p.hom) C).app (op ⦋0⦌) F) =
      nerveMap pr.monotone.functor.op ≫ sheafDiagram F := by
    change (functionSpaceVertexEquiv _ C).symm
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p.hom) C ≫
        (sheavesOfSpace (ULift.{u + 1} Y) C).ι).app (op ⦋0⦌) F) = _
    rw [sheafDirectImage_ι, Equiv.symm_apply_eq]
    change ((MonoidalClosed.pre (nerveMap pr.monotone.functor.op)).app C).app
      (op ⦋0⦌) F.val = _
    exact (congrArg
      (fun x ↦ ((MonoidalClosed.pre (nerveMap pr.monotone.functor.op)).app C).app (op ⦋0⦌) x)
      ((functionSpaceVertexEquiv _ C).apply_symm_apply F.val)).symm.trans
      (functionSpaceVertexEquiv_pre _ _)
  rw [hP]
  unfold spaceDirectImageReadback spaceWideNeighborhoodReadback
  simp only [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map]
  change (_ ≫ simplicialJoinInl (nerve (AsSmall (WideNeighborhoods p K)ᵒᵖ)) Δ[0] ≫
    nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K) ≫ sheafDiagram F) = _
  rw [nerveCoconeDiagram_inl_assoc]
  have h : wideReadbackLiftIndex (wideNeighborhoodPreimage p K) ⋙
      AsSmall.down ⋙
      (Monotone.functor (f := fun W : WideNeighborhoods p K ↦ W.val) (fun _ _ h ↦ h)).op ⋙
        AsSmall.up ⋙ wideReadbackLiftOpens X =
      (AsSmall.down ⋙ openNbhdsInclusion (p '' (K : Set X)) ⋙ AsSmall.up ⋙ wideReadbackLiftOpens Y) ⋙
        pr.monotone.functor.op := by
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact congrArg (fun g ↦ nerveMap g ≫ sheafDiagram F) h

/-- The canonical direct-image germ cocone and the wide cocone detect the same readback condition. -/
theorem isColimitDiagram_spaceDirectImageReadback_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (hc : IsClosedMap p) (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceDirectImageReadback p K F) ↔
      IsColimitDiagram (spaceWideNeighborhoodReadback p K F) :=
  (isColimitDiagram_restrict_iff (isCofinal_wideNeighborhoodPreimage p K hc) _).symm

set_option maxHeartbeats 500000 in
/-- Direct-image readback is invariant under an equivalence of the sheaf. -/
theorem spaceDirectImageReadback_iff_of_iso {C : SSet.{u + 1}} [C.Quasicategory]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌}
    (e : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) :
    IsColimitDiagram (spaceDirectImageReadback p K F) ↔
      IsColimitDiagram (spaceDirectImageReadback p K G) := by
  have h : AreHomotopic (sheafDiagram F) (sheafDiagram G) := by
    rw [sheafDiagram, sheafDiagram, AreHomotopic,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨(mapHomotopyCategory (sheavesOfSpace (ULift.{u + 1} X) C).ι).mapIso e⟩
  let k := simplicialRightConeFunctor.map
      (nerveMap (wideReadbackLiftIndex.{u, u + 1} (wideNeighborhoodPreimage p K))) ≫
    nerveCoconeDiagram (spaceWideNeighborhoodIndexCone p K)
  have hk (H : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
      k ≫ sheafDiagram H = spaceDirectImageReadback p K H :=
    Category.assoc _ _ _
  rw [← hk F, ← hk G]
  exact isColimitDiagram_iff_of_areHomotopic (h.comp_left k)

abbrev spaceReadbackInverseImage := sheafPullback (uliftContinuousMap.{u, u + 1} p.hom)

abbrev spaceReadbackDirectImage :=
  sheafDirectImage (uliftContinuousMap.{u, u + 1} p.hom) spaces.{u}

/-- Readback for the counit's source transfers along an invertible actual counit.
The source hypothesis asks for the canonical compact-image readback cocone of
the actual pullback of the direct image to be colimiting. -/
theorem spaceDirectImageReadback_of_isIso_counit
    (adj : mapHomotopyCategory (spaceReadbackInverseImage p) ⊣ mapHomotopyCategory (spaceReadbackDirectImage p))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hSource : IsColimitDiagram (spaceDirectImageReadback p K
      ((spaceReadbackDirectImage p ≫ spaceReadbackInverseImage p).app (op ⦋0⦌) F)))
    (hε : IsIso (adj.counit.app (HomotopyCategory.mk F))) :
    IsColimitDiagram (spaceDirectImageReadback p K F) := by
  let L := spaceReadbackInverseImage p
  let R := spaceReadbackDirectImage p
  have hobj : (mapHomotopyCategory L).obj
      ((mapHomotopyCategory R).obj (HomotopyCategory.mk F)) =
      HomotopyCategory.mk ((R ≫ L).app (op ⦋0⦌) F) :=
    (congrArg (mapHomotopyCategory L).obj (mapHomotopyCategory_obj_mk R F)).trans
      (mapHomotopyCategory_obj_mk L (R.app (op ⦋0⦌) F))
  exact (spaceDirectImageReadback_iff_of_iso p K
    (eqToIso hobj.symm ≪≫ asIso (adj.counit.app (HomotopyCategory.mk F)))).1 hSource

variable (U K : Opens X)

/-- The nerve of the actual ambient-to-chart trace is cofinal after the universe lift. -/
theorem isCofinal_wideNeighborhoodTrace [T2Space Y] (hU : IsCompact (U : Set X)) (hKU : K ≤ U) :
    IsCofinal (nerveMap (wideReadbackLiftIndex.{u, u + 1} (wideNeighborhoodTrace p U K))) := by
  let := wideNeighborhoodTrace_final p U K hU hKU
  exact isCofinal_nerveMap_liftedIndex _

/-- The canonical restriction cocone on the smaller chart. Its coefficient sheaf is the
Book's open restriction of the ambient space-valued sheaf. -/
abbrev spaceChartRestriction {C : SSet.{u + 1}} [C.Quasicategory]
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :=
  (sheafOpenRestriction (j := uliftContinuousMap.{u, u + 1} U.inclusion'.hom)
    U.isOpenEmbedding.uliftMap C).app (op ⦋0⦌) F

/-- The intrinsic wide-neighborhood cocone for the open restriction. -/
abbrev spaceChartWideReadback {C : SSet.{u + 1}} [C.Quasicategory]
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :=
  spaceWideNeighborhoodReadback (openChartMap p U) ((Opens.map U.inclusion').obj K)
    (spaceChartRestriction U F)

set_option backward.isDefEq.respectTransparency false in
/-- The value at the trace of an ambient wide neighborhood is the original
section value on its intersection with the chart. -/
theorem spaceChartWideReadback_trace_stage {C : SSet.{u + 1}} [C.Quasicategory]
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌)
    (W : WideNeighborhoods p K) :
    ((simplicialRightConeDiagram.app _ ≫ spaceChartWideReadback p U K F).app (op ⦋0⦌)
      (nerveVertex (AsSmall.up.obj ((wideNeighborhoodTrace p U K).obj (op W))))) =
      sheafValue F (Homeomorph.ulift.{u + 1, u}.opensCongr.symm (W.val ⊓ U)) := by
  rw [spaceWideNeighborhoodReadback_stage]
  refine (sheafEvaluation_app_vertex _ _).symm.trans ?_
  change (sheafOpenRestriction (j := uliftContinuousMap.{u, u + 1} U.inclusion'.hom)
      U.isOpenEmbedding.uliftMap C ≫ sheafEvaluation C _).app (op ⦋0⦌) F = _
  rw [sheafOpenRestriction_sheafEvaluation, sheafEvaluation_app_vertex]
  apply congrArg (sheafValue F)
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    have hx : z.down.val = x.down := congrArg ULift.down he
    change x.down ∈ W.val ⊓ U
    exact hx ▸ ⟨hz, z.down.property⟩
  · intro hx
    exact ⟨ULift.up ⟨x.down, hx.2⟩, hx.1, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A direct-image neighborhood vertex evaluates on the actual preimage of that
neighborhood. -/
theorem spaceDirectImageReadback_stage {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌)
    (V : RankOneImageNeighborhoods p K) :
    ((simplicialRightConeDiagram.app _ ≫ spaceDirectImageReadback p K F).app
      (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op V)))) =
      sheafValue F (Homeomorph.ulift.{u + 1, u}.opensCongr.symm ((Opens.map p).obj V.val)) := by
  unfold spaceDirectImageReadback
  simp only [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map]
  exact spaceWideNeighborhoodReadback_stage p K F
    ((wideNeighborhoodPreimage p K).obj (op V)).unop

end

end SpectralQuotientSheafDescent
end HigherToposTheory

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)
open scoped NNReal

noncomputable section

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)]
  [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative q))

include realize in
/-- The nerve of the original inclusion of rational enlargements is cofinal. -/
theorem isCofinal_rationalWideningInclusion [CompactSpace X] (d : A) (bs : List A)
    (ha : Admits d bs) :
    IsCofinal (nerveMap (wideReadbackLiftIndex.{u, u + 1}
      (D.rationalWideningInclusion hTop d bs ha))) := by
  let f := D.rationalWideningInclusion hTop d bs ha
  let : f.Full := ⟨fun h ↦ ⟨(homOfLE h.unop.le).op, Subsingleton.elim _ _⟩⟩
  let : f.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  let : f.Final := D.rationalWideningInclusion_final hTop realize d bs ha
  let : IsFilteredOrEmpty (WideNeighborhoods (nativeMap (D.pointMap hTop))
      (rationalOpen (v := v) hTop d bs ha))ᵒᵖ :=
    instIsFilteredOrEmptyOppositeWideNeighborhoods _ _
  have : IsFilteredOrEmpty (D.RationalWidenings hTop d bs ha)ᵒᵖ :=
    IsFilteredOrEmpty.of_exists_of_isFiltered_of_fullyFaithful f fun W ↦ by
      obtain ⟨n, hn, hle⟩ := D.exists_rationalWidening_le hTop realize ha W.unop.property
      exact ⟨op ⟨_, n, hn, rfl⟩, ⟨(homOfLE hle).op⟩⟩
  exact SpectralQuotientSheafDescent.isCofinal_nerveMap_liftedIndex f

variable (U : Opens (TopCat.of X)) (d : A) (bs : List A) (ha : Admits d bs)
  {C : SSet.{u + 1}} [C.Quasicategory]
  (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌)

/-- The original rational enlargements traced to the smaller chart, with the
canonical section restrictions of the actual open restriction of `F`. -/
abbrev spaceRationalWideningTraceReadback :
    simplicialRightCone (nerve (AsSmall.{u + 1} (D.RationalWidenings hTop d bs ha)ᵒᵖ)) ⟶ C :=
  simplicialRightConeFunctor.map (nerveMap (wideReadbackLiftIndex
    (D.rationalWideningInclusion hTop d bs ha))) ≫
  simplicialRightConeFunctor.map (nerveMap (wideReadbackLiftIndex
    (wideNeighborhoodTrace (nativeMap (D.pointMap hTop)) U (rationalOpen (v := v) hTop d bs ha)))) ≫
  spaceChartWideReadback (nativeMap (D.pointMap hTop)) U (rationalOpen (v := v) hTop d bs ha) F

include realize in
/-- The canonical rational trace cocone is a colimit exactly when the
intrinsic space-valued wide-neighborhood cocone is a colimit. -/
theorem isColimitDiagram_spaceRationalWideningTraceReadback_iff [CompactSpace X]
    (hU : IsCompact (U : Set X)) (hle : rationalOpen (v := v) hTop d bs ha ≤ U) :
    IsColimitDiagram (D.spaceRationalWideningTraceReadback hTop U d bs ha F) ↔
    IsColimitDiagram (spaceChartWideReadback (nativeMap (D.pointMap hTop)) U
      (rationalOpen (v := v) hTop d bs ha) F) :=
  ((isColimitDiagram_restrict_iff (D.isCofinal_rationalWideningInclusion hTop realize d bs ha) _).symm.trans
    (isColimitDiagram_restrict_iff
      (isCofinal_wideNeighborhoodTrace (nativeMap (D.pointMap hTop)) U _ hU hle) _).symm)

include realize in
/-- Classical rational trace readback is colimit readback from the actual
smaller direct image at the rank-one image of the test open. -/
theorem isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage [CompactSpace X]
    (hU : IsCompact (U : Set X)) (hle : rationalOpen (v := v) hTop d bs ha ≤ U) :
    IsColimitDiagram (D.spaceRationalWideningTraceReadback hTop U d bs ha F) ↔
    IsColimitDiagram (spaceDirectImageReadback (openChartMap (nativeMap (D.pointMap hTop)) U)
      ((Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha))
      (spaceChartRestriction U F)) := by
  let : CompactSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) := isCompact_iff_compactSpace.mp hU
  have hc : IsClosedMap (openChartMap (nativeMap (D.pointMap hTop)) U) :=
    (openChartMap (nativeMap (D.pointMap hTop)) U).hom.continuous.isClosedMap
  exact (D.isColimitDiagram_spaceRationalWideningTraceReadback_iff hTop realize U d bs ha F hU hle).trans
    (isColimitDiagram_spaceDirectImageReadback_iff _ _ hc _).symm

end

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
