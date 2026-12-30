module

public import HigherToposTheory.Chapter7.ProOpenCollapseUnit
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison


import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter7.CoherentGlobalSections
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter7.ProOpenCollapseUnit
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Restriction to a smaller pro-open core

This is the nested-core comparison for the compact-neighbourhood formula of Hub #4676,
toward HTT Remark 7.3.6.12. The trace sends each original ambient neighbourhood to its
intersection with the intermediate core, with the original shrinking order.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set SSet TopologicalSpace Topology
open scoped Simplicial

universe u

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)

/-- The direct inclusion of the nested core into the ambient space. -/
@[expose] def nestedInclusion : C(𝓖.core, X) := 𝓕.inclusion.comp 𝓖.inclusion

/-- The compact-open filter of ambient neighbourhoods of the nested core. -/
def nestedFilter : CompactOpenFilter X where
  carrier := {U | IsOpen U ∧ IsCompact U ∧ Set.range (𝓕.nestedInclusion 𝓖) ⊆ U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨univ, isOpen_univ, isCompact_univ, subset_univ _⟩
  inter_mem _ hU _ hV := ⟨hU.1.inter hV.1, hU.2.1.inter_of_isOpen hV.2.1 hU.1 hV.1,
    subset_inter hU.2.2 hV.2.2⟩
  mem_of_subset _ hU _ hVo hVc hUV := ⟨hVo, hVc, hU.2.2.trans hUV⟩

/-- The ambient core is the image of the original nested core. -/
theorem core_nestedFilter : (𝓕.nestedFilter 𝓖).core = Set.range (𝓕.nestedInclusion 𝓖) := by
  refine subset_antisymm (fun x hx ↦ ?_) fun x hx ↦ (𝓕.nestedFilter 𝓖).mem_core.2
    fun _ hU ↦ hU.2.2 hx
  have hx' := (𝓕.nestedFilter 𝓖).mem_core.1 hx
  have hxF : x ∈ 𝓕.core := 𝓕.mem_core.2 fun U hU ↦ hx' U
    ⟨𝓕.isOpen_of_mem U hU, 𝓕.isCompact_of_mem U hU,
      fun _ ⟨y, hy⟩ ↦ hy ▸ 𝓕.core_subset hU y.1.2⟩
  refine ⟨⟨⟨x, hxF⟩, 𝓖.mem_core.2 fun V hV ↦ ?_⟩, rfl⟩
  obtain ⟨U, hUo, hUc, -, hUV⟩ := 𝓕.exists_trace_subset
    (𝓖.isOpen_of_mem V hV) (𝓖.isCompact_of_mem V hV) isOpen_univ (subset_univ _)
  have hmem : Set.range (𝓕.nestedInclusion 𝓖) ⊆ U := by
    rintro _ ⟨y, rfl⟩
    change y.1 ∈ (↑) ⁻¹' U
    rw [hUV]
    exact 𝓖.core_subset hV y.2
  have h : (⟨x, hxF⟩ : 𝓕.core) ∈ (↑) ⁻¹' U := hx' U ⟨hUo, hUc, hmem⟩
  exact hUV ▸ h

/-- The nested subtype has the same topology as its ambient image. -/
noncomputable def nestedCoreHomeomorph : 𝓖.core ≃ₜ (𝓕.nestedFilter 𝓖).core :=
  ((IsEmbedding.subtypeVal (p := fun x ↦ x ∈ 𝓕.core)).comp
    (IsEmbedding.subtypeVal (p := fun x ↦ x ∈ 𝓖.core))).toHomeomorph.trans
      (Homeomorph.setCongr (𝓕.core_nestedFilter 𝓖).symm)

/-- The ambient core inclusion composed with the homeomorphism is the direct nested inclusion. -/
theorem inclusion_comp_nestedCoreHomeomorph :
    (𝓕.nestedFilter 𝓖).inclusion.comp ⟨𝓕.nestedCoreHomeomorph 𝓖, (𝓕.nestedCoreHomeomorph 𝓖).continuous⟩ =
      𝓕.nestedInclusion 𝓖 := by
  ext x
  rfl

/-- The neighbourhoods of `K` in the ambient compact-open poset. -/
abbrev ambientNbhds (K : CompactOpen 𝓖.core) :=
  posetSub (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))

/-- The neighbourhoods of `K` in the intermediate compact-open poset. -/
abbrev coreNbhds (K : CompactOpen 𝓖.core) :=
  posetSub (fun V : CompactOpen 𝓕.core ↦ K ≤ 𝓖.trace V)

/-- Trace on the intermediate core, with the actual compact-open neighbourhood predicates. -/
@[expose] def traceNbhds (K : CompactOpen 𝓖.core) :
    𝓕.ambientNbhds 𝓖 K →o coreNbhds 𝓕 𝓖 K where
  toFun U := ⟨𝓕.trace U.1, U.2⟩
  monotone' _ _ h := 𝓕.trace.monotone h

/-- Taking the intermediate trace is cofinal for the actual shrinking index. -/
theorem isCofinal_traceNbhds (K : CompactOpen 𝓖.core) :
    IsCofinal (nerveMap (𝓕.traceNbhds 𝓖 K).monotone.functor.op) := by
  refine isCofinal_nerveMap_op_of_directedOn _ fun V ↦ ⟨?_, .inr ?_⟩
  · obtain ⟨U, hUo, hUc, -, hUV⟩ := 𝓕.exists_trace_subset
      V.1.1.isOpen V.1.2 isOpen_univ (subset_univ _)
    let U' : CompactOpen X := ⟨⟨U, hUo⟩, hUc⟩
    have he : 𝓕.trace U' = V.1 := Subtype.ext (SetLike.coe_injective hUV)
    have hK : K ≤ 𝓖.trace (𝓕.trace U') := by rw [he]; exact V.2
    refine ⟨⟨U', hK⟩, ?_⟩
    exact he.le
  · intro U hU U' hU'
    have h : K ≤ 𝓖.trace (𝓕.trace (U.1 ⊓ U'.1)) := by
      rw [𝓕.trace_inf, 𝓖.trace_inf]
      exact le_inf U.2 U'.2
    refine ⟨⟨U.1 ⊓ U'.1, h⟩, ?_, show U.1 ≥ U.1 ⊓ U'.1 from inf_le_left,
      show U'.1 ≥ U.1 ⊓ U'.1 from inf_le_right⟩
    exact (𝓕.trace.monotone inf_le_left).trans hU


section Pullback

variable [Small.{u} X]

local instance sheafQuasicategory (Y : Type (u + 1)) [TopologicalSpace Y] :
    (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory _

open HomotopyCategory (homMk)

omit [SpectralSpace X] [Small.{u} X] in
/-- The specified right functors compose by the equality of direct images. -/
theorem nestedDirectImage_eq :
    sheafDirectImage 𝓖.inclusion spaces.{u} ≫ sheafDirectImage 𝓕.inclusion spaces.{u} =
      sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u} :=
  (sheafDirectImage_comp 𝓖.inclusion spaces.{u} 𝓕.inclusion).symm

omit [SpectralSpace X] in
/-- The comparison of chosen inverse images for the nested and direct inclusions
is represented by a natural transformation. Its comparison with the specified units
is via the strict equality of right functors. -/
theorem exists_nestedPullbackComparison
    {η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})} (hη : η.IsUnit)
    {ζ : AdjunctionUnitTransformation (sheafPullback 𝓖.inclusion)
      (sheafDirectImage 𝓖.inclusion spaces.{u})} (hζ : ζ.IsUnit)
    {ε : AdjunctionUnitTransformation (sheafPullback (𝓕.nestedInclusion 𝓖))
      (sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u})} (hε : ε.IsUnit) :
    ∃ (θ : AdjunctionUnitTransformation
        (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
        (sheafDirectImage 𝓖.inclusion spaces.{u} ≫ sheafDirectImage 𝓕.inclusion spaces.{u}))
      (α : SSet.Homotopy
        (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
        (sheafPullback (𝓕.nestedInclusion 𝓖))),
      θ.IsUnit ∧ IsIso (natTransHom α) ∧
      (∀ F, IsIso (homMk (SliceClassification.homEdge α F))) ∧
      (∀ F, homMk (η.component F) ≫
        homMk ((ζ.component ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F)).map
          (sheafDirectImage 𝓕.inclusion spaces.{u})) = homMk (θ.component F)) ∧
      (∀ F, homMk ((θ.ofEqRight (𝓕.nestedDirectImage_eq 𝓖)).component F) ≫
        homMk ((SliceClassification.homEdge α F).map
          (sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u})) = homMk (ε.component F)) := by
  obtain ⟨θ, hθ, hcomp⟩ := hη.exists_comp hζ
  obtain ⟨α, -, hα, hαF, hεF⟩ :=
    (hθ.ofEqRight (𝓕.nestedDirectImage_eq 𝓖)).exists_comparison_homotopy hε
  exact ⟨θ, α, hθ, hα, hαF, hcomp, hεF⟩

end Pullback


/-- The same compact open, regarded as a compact open in the ambient model of the smaller core. -/
noncomputable def nestedCoreOpen (K : CompactOpen 𝓖.core) :
    CompactOpen (𝓕.nestedFilter 𝓖).core :=
  let e := (𝓕.nestedCoreHomeomorph 𝓖).symm
  ⟨⟨e ⁻¹' (K.1 : Set 𝓖.core), K.1.isOpen.preimage e.continuous⟩,
    e.isCompact_preimage.mpr K.2⟩

/-- The two presentations of the ambient neighbourhood predicate agree on every original open. -/
theorem le_trace_nestedCoreOpen_iff (K : CompactOpen 𝓖.core) (U : CompactOpen X) :
    𝓕.nestedCoreOpen 𝓖 K ≤ (𝓕.nestedFilter 𝓖).trace U ↔ K ≤ 𝓖.trace (𝓕.trace U) := by
  let e := 𝓕.nestedCoreHomeomorph 𝓖
  have he (x : 𝓖.core) : ((e x).1 : X) = x.1.1 := rfl
  constructor
  · intro h x hx
    have h' : e x ∈ ((𝓕.nestedFilter 𝓖).trace U).1 := h
      (show e.symm (e x) ∈ K.1 by rwa [e.symm_apply_apply])
    change ((e x).1 : X) ∈ U.1 at h'
    change x.1.1 ∈ U.1
    rwa [← he x]
  · intro h x hx
    have h' : (e.symm x).1.1 ∈ U.1 := h (show e.symm x ∈ K.1 from hx)
    rw [← he, e.apply_symm_apply] at h'
    exact h'

section Cocones

variable [Small.{u} X]

noncomputable abbrev ambientNeighborhoodDiagram
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ ⟶ spaces.{u} :=
  nerveMap (posetSubIncl _) ≫ compactOpensInclusion X ≫ sheafDiagram F

noncomputable abbrev coreNeighborhoodDiagram
    (F : (sheavesOfSpace 𝓕.core spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ ⟶ spaces.{u} :=
  nerveMap (posetSubIncl _) ≫ compactOpensInclusion 𝓕.core ≫ sheafDiagram F

abbrev neighborhoodTrace (K : CompactOpen 𝓖.core) :=
  nerveMap (𝓕.traceNbhds 𝓖 K).monotone.functor.op

/-- The mounted #2114 cone for the inner pullback restricts along the actual trace map,
retaining the chosen iterated pullback as its apex. -/
theorem exists_isColimitDiagram_nestedTrace_of_ambientSheaf
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    let F' := (sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F
    ∃ q : simplicialRightCone (nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = 𝓕.coreNeighborhoodDiagram 𝓖 F' K ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K) ≫ q) ∧
      colimitConeApex (simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K) ≫ q) =
        sheafValue ((sheafPullback 𝓖.inclusion).app (op ⦋0⦌) F') K.1 := by
  obtain ⟨q, hbase, hcolim, hapex⟩ :=
    𝓖.exists_isColimitDiagram_sheafPullback ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K
  refine ⟨q, hbase, (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) q).1 hcolim, ?_⟩
  have h := (simplicialRightConePoint.naturality (𝓕.neighborhoodTrace 𝓖 K)).symm
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
    (simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K) ≫ q)) = _
  rw [← Category.assoc, h]
  exact hapex

private theorem nestedCoreHomeomorph_sheafPullback
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    Nonempty (HomotopyCategory.mk
      (sheafValue ((sheafPullback (𝓕.nestedFilter 𝓖).inclusion).app (op ⦋0⦌) F)
        (𝓕.nestedCoreOpen 𝓖 K).1) ≅
      HomotopyCategory.mk
        (sheafValue ((sheafPullback (𝓕.nestedInclusion 𝓖)).app (op ⦋0⦌) F) K.1)) := by
  let e := 𝓕.nestedCoreHomeomorph 𝓖
  let p : C(𝓖.core, (𝓕.nestedFilter 𝓖).core) := ⟨e, e.continuous⟩
  let q : C((𝓕.nestedFilter 𝓖).core, 𝓖.core) := ⟨e.symm, e.symm.continuous⟩
  have hpq : p.comp q = ContinuousMap.id _ := by
    exact ContinuousMap.ext e.apply_symm_apply
  have hqp : q.comp p = ContinuousMap.id _ := by
    exact ContinuousMap.ext e.symm_apply_apply
  have hAdj : IsQuasicategoryLeftAdjoint (sheafDirectImage q spaces.{u})
      (sheafDirectImage p spaces.{u}) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [← sheafDirectImage_comp, hpq, sheafDirectImage_id]; exact AreHomotopic.refl _)
      (by rw [← sheafDirectImage_comp, hqp, sheafDirectImage_id]; exact AreHomotopic.refl _)
  let i := (𝓕.nestedFilter 𝓖).inclusion
  have hR : sheafDirectImage p spaces.{u} ≫ sheafDirectImage i spaces.{u} =
      sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u} := by
    rw [← sheafDirectImage_comp, 𝓕.inclusion_comp_nestedCoreHomeomorph 𝓖]
  have hL : IsQuasicategoryLeftAdjoint (sheafPullback i ≫ sheafDirectImage q spaces.{u})
      (sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u}) :=
    hR ▸ isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint i) hAdj
  have hh := hL.areHomotopic_of_commonRightAdjoint
    (sheafPullback_isLeftAdjoint (𝓕.nestedInclusion 𝓖))
  -- Evaluate the comparison on the original compact open of the nested core.
  have hφ := (hh.comp_right (sheafEvaluation spaces.{u} K.1)).nonempty_vertex_iso F
  have hK : preimageOpens q K.1 = (𝓕.nestedCoreOpen 𝓖 K).1 := by ext x; rfl
  rw [Category.assoc, sheafDirectImage_sheafEvaluation, hK] at hφ
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, sheafEvaluation_app_vertex, sheafValue, sheafDiagram, i]
    using hφ

/-- The mounted ambient cone has the original ambient index and the actual direct
inverse-image value, now on the nested subtype itself. -/
theorem exists_isColimitDiagram_nestedDirect
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    ∃ q : simplicialRightCone (nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = 𝓕.ambientNeighborhoodDiagram 𝓖 F K ∧
      IsColimitDiagram q ∧
      colimitConeApex q =
        sheafValue ((sheafPullback (𝓕.nestedInclusion 𝓖)).app (op ⦋0⦌) F) K.1 := by
  obtain ⟨q, hbase, hcolim, hapex⟩ :=
    (𝓕.nestedFilter 𝓖).exists_isColimitDiagram_sheafPullback_of_iff F
      (𝓕.nestedCoreOpen 𝓖 K) _ fun U ↦ (𝓕.le_trace_nestedCoreOpen_iff 𝓖 K U).symm
  obtain ⟨e⟩ := 𝓕.nestedCoreHomeomorph_sheafPullback 𝓖 F K
  obtain ⟨q', hbase', hcolim', hapex'⟩ :=
    hcolim.exists_apex_eq (eqToIso (congrArg HomotopyCategory.mk hapex) ≪≫ e)
  exact ⟨q', hbase'.trans hbase, hcolim', hapex'⟩

end Cocones

section NeighborhoodUnit

theorem ambientNeighborhoodDiagram_sheafDirectImage
    (G : (sheavesOfSpace 𝓕.core spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (K : CompactOpen 𝓖.core) :
    𝓕.ambientNeighborhoodDiagram 𝓖 ((sheafDirectImage 𝓕.inclusion spaces.{u}).app (op ⦋0⦌) G) K =
      𝓕.neighborhoodTrace 𝓖 K ≫ 𝓕.coreNeighborhoodDiagram 𝓖 G K := by
  rw [ambientNeighborhoodDiagram, sheafDiagram_sheafDirectImage]
  rfl

variable [Small.{u} X]

omit [SpectralSpace X] [Small.{u} X] in
private theorem sheafDiagram_vertex
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) F =
      (functorSimplicialSetVertexEquiv _ spaces.{u}).symm (sheafDiagram F) := by
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, sheafDiagram,
    Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The outer pullback unit on the actual ambient neighbourhood diagram. Its target is the
intermediate diagram restricted along the trace of every ambient neighbourhood. -/
noncomputable def ambientNeighborhoodUnit
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    SSet.Homotopy (𝓕.ambientNeighborhoodDiagram 𝓖 F K)
      (𝓕.neighborhoodTrace 𝓖 K ≫ 𝓕.coreNeighborhoodDiagram 𝓖
        ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K) := by
  let F' := (sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F
  let R := (sheafDirectImage 𝓕.inclusion spaces.{u}).app (op ⦋0⦌) F'
  let e := ((η.component F).map (sheavesOfSpace X spaces.{u}).ι).ofEq
    (sheafDiagram_vertex F) (sheafDiagram_vertex R)
  let a := nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ≫
    compactOpensInclusion X
  let H := SliceClassification.homotopyPrecomp a
    (functorSimplicialSetEdgeEquiv (sheafDiagram F) (sheafDiagram R) e)
  refine LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder H.h ?_ ?_
  · exact H.h₀.trans (Category.assoc _ _ _)
  · exact H.h₁.trans ((Category.assoc _ _ _).trans
      (𝓕.ambientNeighborhoodDiagram_sheafDirectImage 𝓖 F' K))

set_option backward.isDefEq.respectTransparency false in
/-- At each original ambient stage the diagram transformation is the specified unit edge. -/
theorem ambientNeighborhoodUnit_component
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)
    (U : 𝓕.ambientNbhds 𝓖 K) :
    (SliceClassification.homEdge (𝓕.ambientNeighborhoodUnit 𝓖 η F K) (posetOpVertex U)).edge =
      (𝓕.chosenPullbackUnitAtStage η F U.1).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda]
  let i := (sheavesOfSpace X spaces.{u}).ι
  let a := nerveMap (posetSubIncl (fun V : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace V))) ≫
    compactOpensInclusion X
  let e := (η.component F).map i
  change vertexEvaluation (posetOpVertex U) ((a ▷ (Δ[1] : SSet.{u + 1})) ≫
    uncurry (SSet.yonedaEquiv.symm e.edge)) =
    SSet.yonedaEquiv.symm (((η.component F).map
      (i ≫ evalAtVertex (posetOpVertex U.1.1) spaces.{u})).edge)
  rw [vertexEvaluation_whiskerRight]
  have ha : a.app (op ⦋0⦌) (posetOpVertex U) = posetOpVertex U.1.1 := rfl
  rw [ha]
  conv_rhs => rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
  change _ = SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex (posetOpVertex U.1.1) spaces.{u}
  rw [comp_evalAtVertex]
  rfl

end NeighborhoodUnit

section CoconePrism

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitPrism {J : SSet.{u + 1}} [J.Quasicategory]
    [FunctorToTypes.Small.{u} J]
    {D D' : J ⟶ spaces.{u}} (f : SSet.Homotopy D D')
    {q q' : simplicialRightCone J ⟶ spaces.{u}}
    (hb : simplicialRightConeDiagram.app J ≫ q = D)
    (hb' : simplicialRightConeDiagram.app J ≫ q' = D')
    (hc : IsColimitDiagram q) (hc' : IsColimitDiagram q') :
    ∃ H : SSet.Homotopy q q',
      (simplicialRightConeDiagram.app J ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h = f.h := by
  let i : J ⟶ simplicialRightCone J := simplicialJoinInl J Δ[0]
  let v (c : simplicialRightCone J ⟶ spaces.{u}) (h : IsColimitDiagram c) :
      (colimitCones J spaces.{u} : SSet.{u + 1}) _⦋0⦌ := by
    refine ⟨(functorSimplicialSetVertexEquiv _ _).symm c,
      (mem_fullSubcategory_obj_zero _ _).2 ?_⟩
    change IsColimitDiagram ((functionSpaceVertexEquiv _ spaces.{u}).symm
      ((functorSimplicialSetVertexEquiv _ spaces.{u}).symm c))
    rwa [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.symm_apply_apply]
  let r := completeColimitRestriction J spaces.{u}
  have hbase (c : simplicialRightCone J ⟶ spaces.{u}) (h : IsColimitDiagram c) :
      r.app (op ⦋0⦌) (v c h) =
        (functorSimplicialSetVertexEquiv J spaces.{u}).symm (i ≫ c) := by
    apply (functorSimplicialSetVertexEquiv J spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    let x := (functorSimplicialSetVertexEquiv (simplicialRightCone J) spaces.{u}).symm c
    change functorSimplicialSetVertexEquiv J spaces.{u}
      (((MonoidalClosed.pre i).app spaces.{u}).app (op ⦋0⦌) x) = _
    rw [← show functorSimplicialSetVertexEquiv _ spaces.{u} x = c from Equiv.apply_symm_apply _ _,
      functorVertex_eq_simplex J, functorSimplex_pre i ⦋0⦌ x,
      functorVertex_eq_simplex (simplicialRightCone J)]
    simp only [← Category.assoc]
    congr 1
  have h₀ := (hbase q hc).trans (congrArg (functorSimplicialSetVertexEquiv J spaces.{u}).symm hb)
  have h₁ := (hbase q' hc').trans (congrArg (functorSimplicialSetVertexEquiv J spaces.{u}).symm hb')
  let e := (functorSimplicialSetEdgeEquiv D D').symm f
  have hR := trivial_colimitRestriction_quasicategory
    (fun d : J ⟶ spaces.{u} ↦ admitsSmallColimits_spaces d)
  obtain ⟨m, hm⟩ := exists_edge_lift_of_trivialKanFibrations hR
    (v q hc) (v q' hc') (e.ofEq h₀.symm h₁.symm)
  let H := functorSimplicialSetEdgeEquiv q q' (m.map (colimitCones J spaces.{u}).ι)
  refine ⟨H, ?_⟩
  have h := congrArg (functorSimplicialSetSimplexEquiv J spaces.{u} ⦋1⦌) hm
  change functorSimplicialSetSimplexEquiv J spaces.{u} ⦋1⦌
    (((MonoidalClosed.pre i).app spaces.{u}).app (op ⦋1⦌) m.edge.val) = _ at h
  rw [functorSimplex_pre i ⦋1⦌ m.edge.val] at h
  exact h.trans (congrArg SSet.RelativeMorphism.Homotopy.h
    ((functorSimplicialSetEdgeEquiv D D').apply_symm_apply f))

variable [Small.{u} X]

/-- The outer unit induces a coherent transformation from the ambient colimit cone to the
actual trace restriction of the intermediate colimit cone. Both apices are the respective
chosen inverse-image values. -/
theorem exists_nestedCoconePrism
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let t := simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K)
    let F' := (sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (r : simplicialRightCone J' ⟶ spaces.{u})
      (H : SSet.Homotopy q (t ≫ r)),
      (simplicialRightConeDiagram.app J ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h =
        (𝓕.ambientNeighborhoodUnit 𝓖 η F K).h ∧
      IsColimitDiagram q ∧ IsColimitDiagram (t ≫ r) ∧
      colimitConeApex q =
        sheafValue ((sheafPullback (𝓕.nestedInclusion 𝓖)).app (op ⦋0⦌) F) K.1 ∧
      colimitConeApex (t ≫ r) =
        sheafValue ((sheafPullback 𝓖.inclusion).app (op ⦋0⦌) F') K.1 := by
  let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
  let t := 𝓕.neighborhoodTrace 𝓖 K
  let : Small.{u} (𝓕.ambientNbhds 𝓖 K) := inferInstanceAs (Small.{u} (Subtype _))
  let : FunctorToTypes.Small.{u} J := small_nerve_op
  obtain ⟨q, hq, hqc, hqa⟩ := 𝓕.exists_isColimitDiagram_nestedDirect 𝓖 F K
  obtain ⟨r, hr, hrc, hra⟩ := 𝓕.exists_isColimitDiagram_nestedTrace_of_ambientSheaf 𝓖 F K
  have hr' : simplicialRightConeDiagram.app J ≫ (simplicialRightConeFunctor.map t ≫ r) =
      t ≫ 𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality t, Category.assoc, hr]
    rfl
  obtain ⟨H, hH⟩ := exists_colimitPrism (𝓕.ambientNeighborhoodUnit 𝓖 η F K) hq hr' hqc hrc
  exact ⟨q, r, H, hH, hqc, hrc, hqa, hra⟩

end CoconePrism

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
