module

public import HigherToposTheory.Chapter5.AccessibleFunctorSmallGeneration
public import HigherToposTheory.Chapter5.AccessibilityRankRecognition
public import HigherToposTheory.Chapter5.IndUniversalProperty
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.FilteredSections
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# The Ind extension into the original functor category

The small model of the functor category of compact values gives the map to be
extended. The extension uses the original Yoneda corestriction and lands in
the original function space.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint IsKappaSmall)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.FunctorAccessibility

open IndUniversalProperty (toRepresentables
  toRepresentables_ι categoricalEquivalences_toRepresentables)

/-- Relative small filtered colimits in the original functor category are
formed pointwise. -/
private theorem hasSmallKappaFilteredColimits_functor {C : SSet.{u + 1}} [C.Quasicategory]
    (K : SSet.{u + 1}) {τ : Cardinal.{v}} (hC :
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} C τ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u}
      ((ihom K).obj C) τ := by
  intro L _ hL d
  exact exists_colimitDiagram_functorSimplicialSet d (fun x ↦
    hC hL (d ≫ evalAtVertex x C))

/-- Once small filtered colimits exist, the space-valued compact objects are
the native compact objects of `main`. -/
private theorem smallKappaCompactObjects_eq_kappaCompactObjectSubcategory
    {C : SSet.{u + 1}} {τ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C τ) :
    smallKappaCompactObjects.{u + 1, v, u} C τ =
      kappaCompactObjectSubcategory.{u + 1, v, u} C τ := by
  refine congrArg (fullSubcategory C) (funext fun x ↦ propext ?_)
  rw [isSmallKappaCompact_iff_isKappaCompactObject hC, SSet.yonedaEquiv_const]

/-- The larger-rank compact model of `sharpRank_compactModel_and_generates`,
stated with `main`'s compact objects and filtered-colimit predicate. -/
private theorem sharpRank_kappaCompactModel_and_generates
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} C τ ∧
    (∀ x : C _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1}))
      (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c =
        d ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ).ι ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x) ∧
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (g : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1})),
      categoricalEquivalences g := by
  obtain ⟨hC, hgen, B, hB, g, hg⟩ := h.sharpRank_compactModel_and_generates hκ hτ hlt hsharp
  have hC' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hτ).2 hC
  rw [← smallKappaCompactObjects_eq_kappaCompactObjectSubcategory hC']
  exact ⟨hC', hgen, B, hB, g, hg⟩

/-- The generator category of the original functors with compact values
has a small model at the enlarged rank. -/
theorem exists_sharpRank_smallModel_compactGeneratorFunctors
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ τ : Cardinal.{u}} (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ)
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hDensity : ∀ (A : SSet.{u}) [A.Quasicategory] (x : (printedPresheaves A) _⦋0⦌),
      IsIndObject A κ x → IsKappaFiltered (printedYonedaDensityIndex A x) κ) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (b : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (ihom K).obj (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1})),
      categoricalEquivalences b := by
  let _ := hDensity
  obtain ⟨_, _, A, hA, a, ha⟩ := sharpRank_kappaCompactModel_and_generates h hκ hτ hlt hsharp
  let : A.Quasicategory := hA
  exact exists_smallModel_compactGeneratorFunctors a ha

set_option backward.isDefEq.respectTransparency false in
/-- Extend the original functor-category generator map from the full
essential image of the literal printed Yoneda map. Its restriction factors
through the original generator inclusion by a categorical equivalence. -/
theorem exists_indExtension_of_smallModel_compactGeneratorFunctors
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C τ)
    (hDensity : ∀ (B : SSet.{u}) [B.Quasicategory] (x : (printedPresheaves B) _⦋0⦌),
      IsIndObject B τ x → IsKappaFiltered (printedYonedaDensityIndex B x) τ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (kappaCompactObjectSubcategory.{u + 1, v, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g) :
    let i := (kappaCompactObjectSubcategory.{u + 1, v, u} C τ).ι
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (E : (indObjects B τ : SSet.{u + 1}) ⟶ (ihom K).obj C)
      (q : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (ihom K).obj (kappaCompactObjectSubcategory.{u + 1, v, u} C τ : SSet.{u + 1})),
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} E τ ∧
        categoricalEquivalences q ∧ printedIndYoneda B hτ ≫ E = q ≫ (ihom K).map i := by
  let _ := hDensity
  let i := (kappaCompactObjectSubcategory.{u + 1, v, u} C τ).ι
  obtain ⟨B, hB, b, hb⟩ := exists_smallModel_compactGeneratorFunctors (K := K) g hg
  let : B.Quasicategory := hB
  let L := (SSet.uliftFunctor.{u + 1, u}).obj B
  let : L.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 hB
  let R := IndUniversalProperty.representables B hτ
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let y := toRepresentables (A := B) hτ
  have hy := categoricalEquivalences_toRepresentables (A := B) hτ
  obtain ⟨y', hyy', hy'y⟩ := (categoricalEquivalences_iff_exists_inverse y).1 hy
  have hy' := (categoricalEquivalences_iff_exists_inverse y').2 ⟨y, hy'y, hyy'⟩
  let q := y ≫ y' ≫ b
  let f := y' ≫ b ≫ (ihom K).map i
  obtain ⟨E, hE, hKan⟩ := IndUniversalProperty.exists_isPointwiseLeftKan
    hτ (hasSmallKappaFilteredColimits_functor K
      ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hτ).1 hC)) f
  refine ⟨B, hB, E, q, ?_, categoricalEquivalences.comp_mem _ _ hy
    (categoricalEquivalences.comp_mem _ _ hy' hb), ?_⟩
  · intro J _ hJ c hc
    exact IndUniversalProperty.preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hτ hKan hJ c hc
  · rw [← toRepresentables_ι (A := B) hτ, Category.assoc, hE]
    simp only [f, q, Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.4.4.3 on the original functor category, given
filteredness of the original Ind-Yoneda comma indices. The chosen regular
rank is sharply above the input rank in the universe of the small shapes. -/
theorem exists_sharpRank_indEquivalence_functor_of_densityFiltered
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ)
    (hDensity : ∀ {τ : Cardinal.{u}}, τ.IsRegular →
      ∀ (B : SSet.{u}) [B.Quasicategory] (x : (printedPresheaves B) _⦋0⦌),
        IsIndObject B τ x → IsKappaFiltered (printedYonedaDensityIndex B x) τ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ ∧
      AccessibleCompactEmbedding.IsIndKappaAccessible ((ihom K).obj C) τ := by
  obtain ⟨τ, hτ, hlt, hsharp, hK⟩ := exists_sharpCardinalForSmallShape K hκ
  obtain ⟨A, hA, a, ha⟩ := h
  let : A.Quasicategory := hA
  let E := (indObjects A κ : SSet.{u + 1})
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let : E.Quasicategory := fullSubcategory_quasicategory _
  let : FunctorToTypes.Small.{u} O := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  obtain ⟨e, hae, hea⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have he : categoricalEquivalences e := (categoricalEquivalences_iff_exists_inverse e).2 ⟨a, hea, hae⟩
  have hκC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun hJ d ↦ exists_colimitDiagram_of_categoricalEquivalences ha
      ((hasSmallKappaFilteredColimits_indObjects A hκ).exists_colimit hJ) d⟩
  have hC := (show AccessibleCompactEmbedding.IsIndKappaAccessible C κ from ⟨A, hA, a, ha⟩)
  obtain ⟨hτC, hgen, G, hG, g, hg⟩ := sharpRank_kappaCompactModel_and_generates hC hκ hτ hlt hsharp
  let : G.Quasicategory := hG
  let P : ObjectProperty C.HomotopyCategory := fun y ↦
    IsKappaCompactObject.{u + 1, u, u} τ (SSet.HomotopyCategory.objEquiv y)
  let D := (fullSubcategory C P : SSet.{u + 1})
  let i := (fullSubcategory C P).ι
  let i' := (ihom K).map i
  let X := (ihom K).obj C
  let : D.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨B, hB, F, q, hF, hq, hrestriction⟩ :=
    exists_indExtension_of_smallModel_compactGeneratorFunctors (K := K) hτ hτC (hDensity hτ) g hg
  let : B.Quasicategory := hB
  let L := (SSet.uliftFunctor.{u + 1, u}).obj B
  let : L.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 hB
  let f := printedIndYoneda B hτ ≫ F
  have hf : f = q ≫ i' := hrestriction
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (fullyFaithful_iff_geometric f).2
    intro x y
    rw [hf, rightMappingSpaceMap_comp_book]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((fullyFaithful_iff_geometric q).1
        ((isCategoricalEquivalence_iff_ff_essSurj q).1
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq)).1 x y)
      ((fullyFaithful_iff_geometric i').1 (isFullyFaithful_ihom_map_fullSubcategory K C P) _ _)
  have hcompact (x : L _⦋0⦌) :
      IsKappaCompactVertex.{u, u, u + 1} τ (f.app (op ⦋0⦌) x) := by
    rw [hf]
    let z := q.app (op ⦋0⦌) x
    let diagram := (functionSpaceVertexEquiv K D).symm z
    have hz : SSet.const ((q ≫ i').app (op ⦋0⦌) x) = diagramPoint (diagram ≫ i) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change i'.app (op ⦋0⦌) z = functionSpaceVertexEquiv K C (diagram ≫ i)
      rw [← functionSpaceVertexEquiv_post, show functionSpaceVertexEquiv K D diagram = z from
        Equiv.apply_symm_apply _ _]
    have hc : IsSmallKappaCompact.{u + 1, u, u} (SSet.const ((q ≫ i').app (op ⦋0⦌) x)) τ := by
      have hd := isKappaCompactObject_compactGeneratorDiagram hK hτC diagram
      rw [hz, diagramPoint_eq_functionSpaceDiagramPoint,
        isSmallKappaCompact_iff_isKappaCompactObject hd.1]
      exact hd
    intro J _ hJ c hc'
    let : J.Quasicategory := hJ.1
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).1 (hc hJ c hc')
  have hgenerate : GeneratesUnderSmallKappaFilteredColimits.{u, u, u + 1} f τ := by
    intro S hreplete hclosed himage x
    let H := (functionSpaceVertexEquiv K C).symm x
    obtain ⟨_, _, _, T, hT, r, hFilter, _, hc, hbase, htip⟩ :=
      smallGeneration_of_sharpRank (indObjects A κ).ι e he hκ hτ hlt hsharp hK hκC g hg H
        (fun w ↦ by simpa only [SSet.const_comp] using hgen (H.app (op ⦋0⦌) w))
    let p := functionSpaceDiagramPoint H
    let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i' p
    have hx : colimitConeApex c = x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app T ≫ c) = x
      rw [htip]
      exact Equiv.apply_symm_apply _ _ |>.trans (Equiv.apply_symm_apply _ _)
    rw [← hx]
    let : FunctorToTypes.Small.{u} T := hT
    apply hclosed hFilter c hc
    intro z
    rw [hbase]
    let d := (r ≫ pullback.snd (simplicialOvercategoryProjection p) i').app (op ⦋0⦌) z
    let : (SSet.mapHomotopyCategory q).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hq
    obtain ⟨v, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory q)
      (SSet.HomotopyCategory.mk d)
    let y := SSet.HomotopyCategory.objEquiv v
    exact hreplete ⟨(eqToIso (congrArg (fun k : L ⟶ X ↦
      SSet.HomotopyCategory.mk (k.app (op ⦋0⦌) y)) hf)) ≪≫
        (SSet.mapHomotopyCategory i').mapIso iso⟩ (himage y)
  have hPres (z : (indObjects B τ : SSet.{u + 1}) _⦋0⦌) : HasIndYonedaPresentation hτ z :=
    hasIndYonedaPresentation_of_filteredDensity hτ z ((hDensity hτ B) z.val
      ((mem_indObjects_obj_zero _ _ _).1 z.property))
  have hEq := (printedInd_equivalenceCriterion_of_presentations hτ F
    (hasSmallKappaFilteredColimits_functor K
      ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hτ).1 hτC)) hF hPres).2.2
    ⟨hff, fun x ↦ hcompact (ULift.up x), hgenerate⟩
  exact ⟨τ, hτ, hlt, hsharp, hK, B, hB, F, hEq.categoricalEquivalences⟩

/-- The comparison between the opposite of the original density index
and the original pointed classifier suffices for the printed functor
category proposition. -/
theorem exists_sharpRank_indEquivalence_functor_of_classifierComparison
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ)
    (compare : ∀ (A : SSet.{u}) [A.Quasicategory] (X : (printedPresheaves A) _⦋0⦌),
      LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection A X)))
        (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap A X)))) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ ∧
      AccessibleCompactEmbedding.IsIndKappaAccessible ((ihom K).obj C) τ :=
  exists_sharpRank_indEquivalence_functor_of_densityFiltered hκ h
    (fun _ A _ x hx ↦ (isKappaFiltered_densityIndex_iff_of_classifierComparison (compare A x)).2 hx)

/-- HTT Proposition 5.4.4.3 at a regular rank sharply above the input rank.
The equivalence witnessing accessibility has codomain the original
function space on `K` and `C`. -/
theorem exists_sharpRank_indEquivalence_functor
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ ∧
      AccessibleCompactEmbedding.IsIndKappaAccessible ((ihom K).obj C) τ :=
  exists_sharpRank_indEquivalence_functor_of_classifierComparison hκ h
    (fun _ _ x ↦ IndDensityClassifierComparison.printedYonedaDensity_classifierComparison x)

/-- The functor quasicategory from a small simplicial set to an accessible
quasicategory is accessible (HTT Proposition 5.4.4.3, printed p. 434). -/
theorem isAccessibleQuasicategory_functor
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (h : ∃ κ : Cardinal.{u}, κ.IsRegular ∧ AccessibleCompactEmbedding.IsIndKappaAccessible C κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ AccessibleCompactEmbedding.IsIndKappaAccessible ((ihom K).obj C) τ := by
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨τ, hτ, _, _, _, hFun⟩ :=
    exists_sharpRank_indEquivalence_functor (K := K) hκ h
  exact ⟨τ, hτ, hFun⟩

private noncomputable def liftedSmallShapeIso (K : SSet.{max (u + 1) w})
    [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{w, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents (fun d ↦
    (Equiv.ulift.trans (Equiv.ulift.trans (equivShrink (K.obj d)).symm)).toIso) (by
    intro d e f
    ext x
    exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

private theorem exists_liftedIndEquivalence_functor
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C)
    (he : categoricalEquivalences e) :
    ∃ (τ : Cardinal.{u}) (_ : τ.IsRegular) (B : SSet.{u}) (_ : B.Quasicategory)
      (F : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects B τ : SSet.{u + 1}) ⟶ (ihom K).obj C),
      categoricalEquivalences F := by
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let U := SSet.uliftFunctor.{w, u + 1}
  let : (U.obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  let S := FunctorToTypes.shrink.{u} K
  let K₀ := (SSet.uliftFunctor.{u + 1, u}).obj S
  let : FunctorToTypes.Small.{u} K₀ := fun d ↦
    inferInstanceAs (Small.{u} (ULift.{u + 1} (S.obj d)))
  let shape : U.obj K₀ ≅ K := liftedSmallShapeIso K
  have h : AccessibleCompactEmbedding.IsIndKappaAccessible D κ :=
    ⟨A, inferInstance, 𝟙 D, categoricalEquivalences.id_mem D⟩
  obtain ⟨τ, hτ, _, _, _, B, hB, q, hq⟩ :=
    exists_sharpRank_indEquivalence_functor (K := K₀) (C := D) hκ h
  let m := simplicialULiftExpComparison.{u + 1, w} K₀ D
  let res := (MonoidalClosed.pre shape.inv).app (U.obj D)
  let : IsIso m := isIso_simplicialULiftExpComparison K₀ D
  have hr : IsIso res := by
    let α := (MonoidalClosed.internalHom (C := SSet.{max (u + 1) w})).map shape.inv.op
    let : IsIso α := Functor.map_isIso _ _
    exact NatIso.isIso_app_of_isIso α _
  refine ⟨τ, hτ, B, hB, U.map q ≫ m ≫ res ≫ (ihom K).map e, ?_⟩
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hq) ?_
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) (he.ihom_map K)

private theorem indObjects_cardinal_lift (A : SSet.{u}) (κ : Cardinal.{v}) :
    indObjects A (Cardinal.lift.{w} κ) = indObjects A κ :=
  congrArg (fullSubcategory (printedPresheaves A))
    (funext fun _ ↦ propext (isKappaFiltered_lift_iff _ κ))

/-- HTT Proposition 5.4.4.3 (printed p. 434) in an arbitrary ambient universe.
A lifted Ind-presentation of `C` at a small regular rank gives a lifted
Ind-presentation of the original function space on `K` and `C`. The old rank
can be represented in an independent universe, with the same smallness bound
`u` for `K`, the ranks and the generators. -/
theorem isAccessibleQuasicategory_functor_of_liftedIndPresentation
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}} [Small.{u} κ.out] (hκ : κ.IsRegular)
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C)
    (he : categoricalEquivalences e) :
    ∃ (τ : Cardinal.{u}) (_ : τ.IsRegular) (B : SSet.{u}) (_ : B.Quasicategory)
      (F : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects B τ : SSet.{u + 1}) ⟶ (ihom K).obj C),
      categoricalEquivalences F := by
  let κ₀ := Cardinal.mk (Shrink.{u} κ.out)
  have hk : Cardinal.lift.{v} κ₀ = Cardinal.lift.{u} κ := by
    simp only [κ₀, Cardinal.lift_mk_shrink', Cardinal.mk_out]
  have hκ₀ : κ₀.IsRegular := Cardinal.isRegular_lift_iff.mp (hk.symm ▸ hκ.lift)
  have hd : indObjects A κ₀ = indObjects A κ := by
    calc
      _ = indObjects A (Cardinal.lift.{v} κ₀) := (indObjects_cardinal_lift A κ₀).symm
      _ = indObjects A (Cardinal.lift.{u} κ) := congrArg (indObjects A) hk
      _ = _ := indObjects_cardinal_lift A κ
  let U := SSet.uliftFunctor.{w, u + 1}
  let eqAmbient : U.obj (indObjects A κ₀ : SSet.{u + 1}) = U.obj (indObjects A κ : SSet.{u + 1}) :=
    congrArg (fun (J : (printedPresheaves A).Subcomplex) ↦ U.obj (J : SSet.{u + 1})) hd
  exact exists_liftedIndEquivalence_functor (K := K) hκ₀ (eqToHom eqAmbient ≫ e)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he)

end HigherToposTheory.FunctorAccessibility
