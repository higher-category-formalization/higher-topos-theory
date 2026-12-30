module

public import HigherToposTheory.Chapter5.AccessibilityRankChangeCover
public import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
public import HigherToposTheory.Chapter5.IndUniversalProperty
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
public import HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter5.FilteredSections
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Raising the accessibility rank

[HTT Proposition 5.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444).
The sharp-rank cover gives colimits of larger-rank compact objects. Restricting
the given Ind-equivalence identifies the actual compact subcategory, and the
Yoneda extension into the original category supplies its new Ind-presentation.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

open IndUniversalProperty (representables)

set_option backward.isDefEq.respectTransparency false in
/-- The recognition direction of HTT 5.4.2.2 on the original category,
with the literal Yoneda density slices of Ind-objects. The resulting
pointwise left Kan extension is a continuous equivalence. -/
theorem exists_printedInd_equivalence_of_small_compact_model
    {A : SSet.{u}} [A.Quasicategory] {C : SSet.{u + 1}} [C.Quasicategory]
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} C τ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g)
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (d : K ⟶ (smallKappaCompactObjects.{u + 1, v, u} C τ : SSet.{u + 1})) (c : simplicialRightCone K ⟶ C),
      IsKappaFiltered K τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = d ≫ (smallKappaCompactObjects.{u + 1, v, u} C τ).ι ∧
      simplicialRightConePoint.app K ≫ c = SSet.const x) :
    ∃ F : (indObjects A τ : SSet.{u + 1}) ⟶ C,
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} F τ ∧ categoricalEquivalences F := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj A
  let P : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u + 1, v, u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let Q := fullSubcategory C P
  let R := representables A hτ
  let D := (indObjects A τ : SSet.{u + 1})
  let : B.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : (Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let j := IndUniversalProperty.toRepresentables (A := A) hτ
  have hj : categoricalEquivalences j := IndUniversalProperty.categoricalEquivalences_toRepresentables hτ
  have hj' : j ≫ R.ι = printedIndYoneda A hτ := IndUniversalProperty.toRepresentables_ι hτ
  obtain ⟨k, hkj, hjk⟩ := (SSet.categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (SSet.categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hjk, hkj⟩
  let f₀ := k ≫ g ≫ Q.ι
  obtain ⟨F, hF, hKan⟩ := IndUniversalProperty.exists_isPointwiseLeftKan hτ hC f₀
  have hcont : PreservesSmallKappaFilteredColimits.{u + 1, v, u} F τ := by
    intro K _ hK c hc
    exact IndUniversalProperty.preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hτ hKan hK c hc
  let f := printedIndYoneda A hτ ≫ F
  let q := j ≫ k ≫ g
  have hq : categoricalEquivalences q :=
    categoricalEquivalences.comp_mem _ _ hj (categoricalEquivalences.comp_mem _ _ hk hg)
  have hf : f = q ≫ Q.ι := by
    dsimp only [f, q, f₀]
    rw [← hj', Category.assoc, hF]
    simp only [f₀, Category.assoc]
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (fullyFaithful_iff_geometric f).2
    intro x y
    rw [hf, rightMappingSpaceMap_comp_book]
    have h := (isCategoricalEquivalence_iff_ff_essSurj q).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq) |>.1
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ ((fullyFaithful_iff_geometric q).1 h x y)
      ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _)
  have hvertices (x : B _⦋0⦌) :
      IsKappaCompactVertex.{u, v, u + 1} τ (f.app (op ⦋0⦌) x) := by
    rw [hf]
    let y := q.app (op ⦋0⦌) x
    have hsmall : IsSmallKappaCompact.{u + 1, v, u} (SSet.const y.val : Δ[0] ⟶ C) τ :=
      (mem_fullSubcategory_obj_zero P y.val).1 y.property
    intro K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const y.val) c).1 (hsmall hK c hc)
  have hgenerate : GeneratesUnderSmallKappaFilteredColimits.{u, v, u + 1} f τ := by
    intro S hreplete hclosed himage x
    obtain ⟨K, _, d, c, hK, hc, hd, htip⟩ := hgen x
    have hx : colimitConeApex c = x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = x
      rw [htip, SSet.yonedaEquiv_const]
    rw [← hx]
    apply hclosed hK c hc
    intro z
    rw [hd]
    let y := d.app (op ⦋0⦌) z
    let : (SSet.mapHomotopyCategory q).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hq
    obtain ⟨w, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory q)
      (SSet.HomotopyCategory.mk y)
    let z' := SSet.HomotopyCategory.objEquiv w
    have h := (SSet.mapHomotopyCategory Q.ι).mapIso e
    exact hreplete ⟨(eqToIso (congrArg (fun t : B ⟶ C ↦
      SSet.HomotopyCategory.mk (t.app (op ⦋0⦌) z')) hf)) ≪≫ h⟩ (himage z')
  have he := (printedInd_equivalenceCriterion hτ F hC hcont).2.2
    ⟨hff, fun x ↦ hvertices (ULift.up x), hgenerate⟩
  exact ⟨F, hcont, he.categoricalEquivalences⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sharpRank_compact_presentation_in_ind {A : SSet.{u}} [A.Quasicategory]
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) :
    let D := (indObjects A κ : SSet.{u + 1})
    let Q := smallKappaCompactObjects.{u + 1, u, u} D τ
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} D τ ∧
    (∀ x : D _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (e : simplicialRightCone J ⟶ D),
      IsKappaFiltered J τ ∧ IsColimitDiagram e ∧
      simplicialRightConeDiagram.app J ≫ e = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ e = SSet.const x) ∧
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (g : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ (Q : SSet.{u + 1})), categoricalEquivalences g := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let G := U.obj A
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : FunctorToTypes.Small.{u} G := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.obj d)))
  let : FunctorToTypes.Small.{u} (U.obj A.op) := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.op.obj d)))
  let i := printedIndYoneda A hκ
  have hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} D κ :=
    IndUniversalProperty.admitsSmallKappaFilteredColimits_indObjects A κ
  have hsmall : HasSmallFixedVertexSimplices D :=
    hasSmallFixedVertexSimplices_of_monoToPresheaves (O := U.obj A.op) (indObjects A κ).ι
  have hi (x : G _⦋0⦌) : IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ i) κ := by
    rw [SSet.const_comp]
    intro L _ hL c hc
    let : L.Quasicategory := hL.1
    apply (isColimitDiagram_corepresentingSpaces_iff _ _).2
    exact printedIndYoneda_compactVertex hκ x.down hL c hc
  have hgen (x : D _⦋0⦌) : ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (p : K ⟶ G) (c : simplicialRightCone K ⟶ D),
      IsKappaFiltered K κ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = p ≫ i ∧
      simplicialRightConePoint.app K ≫ c = SSet.const x := by
    have hInd := (mem_indObjects_obj_zero A κ _).1 x.property
    have hd := hInd.isKappaFiltered_printedYonedaDensityIndex
    obtain ⟨K, hK, hF, p, c, hbase, hc, hx⟩ := hasIndYonedaPresentation_of_filteredDensity hκ x hd
    refine ⟨K, hK, p, c, hF, hc, hbase, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact hx
  obtain ⟨B, g, hB, hg⟩ :=
    exists_small_model_smallKappaCompactObjects_of_sharpRank hκ hτ hsharp hsmall hC i hi hgen
  let : B.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).1 hB
  have hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} D τ :=
    fun hL d ↦ hC (hL.of_le hκ hlt.le) d
  let Q := smallKappaCompactObjects.{u + 1, u, u} D τ
  have hgenτ (x : D _⦋0⦌) : ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (e : simplicialRightCone J ⟶ D),
      IsKappaFiltered J τ ∧ IsColimitDiagram e ∧
      simplicialRightConeDiagram.app J ≫ e = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ e = SSet.const x := by
    obtain ⟨K, _, p, c, hK, hc, hb, ht⟩ := hgen x
    obtain ⟨J, _, d, e, hJ, he, hb', ht', _⟩ :=
      exists_sharpRankCompactPresentation hτ hsharp hC hK i hi p c hc hb
    exact ⟨J, ‹FunctorToTypes.Small.{u} J›, d, e, hJ, he, hb', ht'.trans ht⟩
  exact ⟨hCτ, hgenτ, B, inferInstance, g, hg⟩

private theorem exists_colimit_with_apex_of_iso {K C : SSet.{u + 1}} [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) (x : C _⦋0⦌)
    (iso : SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) :
    ∃ d : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ d = simplicialRightConeDiagram.app K ≫ c ∧
      simplicialRightConePoint.app K ≫ d = SSet.const x ∧ IsColimitDiagram d := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let π := simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hv : (simplicialUndercategoryVertexEquiv p v).val = c :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, rfl⟩)
  have hπ : π.app (op ⦋0⦌) v = colimitConeApex c := by
    rw [← colimit_apex_eq_projection, hv]
  obtain ⟨b, hb₀, hb₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (x := π.app (op ⦋0⦌) v) (hπ.symm ▸ iso)
  have hSq : CommSq (SSet.const v) coherentIso.sourceInclusion π b := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hb₀]⟩
  have hi := quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection p)
  obtain ⟨l⟩ := (((quasicategoryIsofibrations_iff π).1 hi).2.sq_hasLift hSq).exists_lift
  let w := l.l.app (op ⦋0⦌) coherentIso.x₁
  have hwπ : π.app (op ⦋0⦌) w = x :=
    (congrArg (fun k : coherentIso.{u + 1} ⟶ C ↦ k.app (op ⦋0⦌) coherentIso.x₁)
      l.fac_right).trans hb₁
  have hv₀ : l.l.app (op ⦋0⦌) coherentIso.x₀ = v := by
    calc
      _ = SSet.yonedaEquiv (SSet.const coherentIso.x₀ ≫ l.l) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
      _ = SSet.yonedaEquiv (SSet.const v) := congrArg SSet.yonedaEquiv
        ((congrArg (· ≫ l.l) coherentIso.sourceInclusion_eq_const.symm).trans l.fac_left)
      _ = _ := SSet.yonedaEquiv_const _
  let edge := (coherentIso.hom.map l.l).ofEq hv₀ (rfl : l.l.app (op ⦋0⦌) coherentIso.x₁ = w)
  let : IsIso (SSet.HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨(coherentIso.invStructHom.map l.l).ofEq rfl⟩
  have hvc : IsInfinityColimit p v := (isInfinityColimit_iff_isColimitDiagram _ _).2 (hv ▸ hc)
  have hwc : IsInfinityColimit p w := (isInfinityColimit_iff_isHInitial _ _).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (SSet.HomotopyCategory.homMk edge))).1
      ((isInfinityColimit_iff_isHInitial _ _).1 hvc))
  let d := (simplicialUndercategoryVertexEquiv p w).val
  refine ⟨d, (simplicialUndercategoryVertexEquiv p w).property, ?_,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hwc⟩
  apply SSet.yonedaEquiv.injective
  change colimitConeApex d = SSet.yonedaEquiv (SSet.const x)
  rw [SSet.yonedaEquiv_const, colimit_apex_eq_projection]
  exact hwπ

/-- A small model of the larger-rank compact objects, with colimit existence
and generation in the original category. The generating cone over a specified
vertex ends at that vertex itself. -/
theorem AccessibleCompactEmbedding.IsIndKappaAccessible.sharpRank_compactModel_and_generates
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) :
    let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C τ ∧
    (∀ x : C _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x) ∧
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (g : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ (Q : SSet.{u + 1})), categoricalEquivalences g := by
  obtain ⟨A, _, e, he⟩ := h
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hD, hgen, B, hB, g, hg⟩ :=
    sharpRank_compact_presentation_in_ind (A := A) hκ hτ hlt hsharp
  obtain ⟨m, hEquiv, hm⟩ := exists_equivalence_smallKappaCompactObjects (τ := τ) e he
  refine ⟨?_, ?_, B, hB, g ≫ m, categoricalEquivalences.comp_mem _ _ hg hEquiv⟩
  · intro J _ hJ d
    exact exists_colimitDiagram_of_categoricalEquivalences he (hD hJ) d
  · intro x
    let : (SSet.mapHomotopyCategory e).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
    obtain ⟨z, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory e)
      (SSet.HomotopyCategory.mk x)
    let y := SSet.HomotopyCategory.objEquiv z
    obtain ⟨J, hJ, d, c, hJτ, hc, hbase, htip⟩ := hgen y
    have hc' := (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
    have hx : colimitConeApex (c ≫ e) = e.app (op ⦋0⦌) y := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ (c ≫ e)) = _
      rw [← Category.assoc, htip, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    obtain ⟨b, hbBase, hbTip, hb⟩ := exists_colimit_with_apex_of_iso (c ≫ e) hc' x (hx.symm ▸ iso)
    refine ⟨J, hJ, d ≫ m, b, hJτ, hb, ?_, hbTip⟩
    rw [hbBase, ← Category.assoc, hbase, Category.assoc, ← hm, Category.assoc]

/-- HTT Proposition 5.4.2.9 (printed p. 426). An accessible quasicategory
is accessible at every regular larger rank satisfying the sharp cardinal
bound. The larger Ind-presentation lands in the given quasicategory. -/
theorem AccessibleCompactEmbedding.IsIndKappaAccessible.of_sharpRank
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) :
    AccessibleCompactEmbedding.IsIndKappaAccessible C τ := by
  obtain ⟨hC, hgen, B, hB, g, hg⟩ := h.sharpRank_compactModel_and_generates hκ hτ hlt hsharp
  obtain ⟨F, _, hF⟩ := exists_printedInd_equivalence_of_small_compact_model hτ hC g hg hgen
  exact ⟨B, hB, F, hF⟩

/-- Lifting the rank leaves the literal Ind subcomplex and accessibility
predicate unchanged. -/
theorem isKappaAccessibleQuasicategoryInd_lift_iff
    {C : SSet.{u + 1}} (κ : Cardinal.{v}) :
    AccessibleCompactEmbedding.IsIndKappaAccessible C (Cardinal.lift.{w} κ) ↔
      AccessibleCompactEmbedding.IsIndKappaAccessible C κ := by
  have h (A : SSet.{u}) : indObjects A (Cardinal.lift.{w} κ) = indObjects A κ := by
    exact congrArg (fullSubcategory (printedPresheaves A))
      (funext fun _ ↦ propext (isKappaFiltered_lift_iff _ κ))
  constructor
  · rintro ⟨A, hA, e, he⟩
    refine ⟨A, hA, ?_⟩
    rw [← h A]
    exact ⟨e, he⟩
  · rintro ⟨A, hA, e, he⟩
    refine ⟨A, hA, ?_⟩
    rw [h A]
    exact ⟨e, he⟩

/-- The same rank change for cardinals in an independent universe. The upper
rank has a representative in the universe of small diagrams, which suffices
for both ranks. The Ind equivalences have their original sources and target. -/
theorem AccessibleCompactEmbedding.IsIndKappaAccessible.of_sharpRank_of_small
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Small.{u} τ.out]
    (h : AccessibleCompactEmbedding.IsIndKappaAccessible C κ) (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) :
    AccessibleCompactEmbedding.IsIndKappaAccessible C τ := by
  obtain ⟨e⟩ : Nonempty (κ.out ↪ τ.out) :=
    (Cardinal.le_def _ _).1 (by simpa only [Cardinal.mk_out] using hlt.le)
  let : Small.{u} κ.out := small_of_injective e.injective
  let κ' : Cardinal.{u} := Cardinal.mk (Shrink.{u} κ.out)
  let τ' : Cardinal.{u} := Cardinal.mk (Shrink.{u} τ.out)
  have hk : Cardinal.lift.{v} κ' = Cardinal.lift.{u} κ := by
    simp only [κ', Cardinal.lift_mk_shrink', Cardinal.mk_out]
  have ht : Cardinal.lift.{v} τ' = Cardinal.lift.{u} τ := by
    simp only [τ', Cardinal.lift_mk_shrink', Cardinal.mk_out]
  have hκ' : κ'.IsRegular := Cardinal.isRegular_lift_iff.mp (hk.symm ▸ hκ.lift)
  have hτ' : τ'.IsRegular := Cardinal.isRegular_lift_iff.mp (ht.symm ▸ hτ.lift)
  have hlt' : κ' < τ' := Cardinal.lift_lt.mp (by rw [hk, ht, Cardinal.lift_lt]; exact hlt)
  have hs := HasSharpCardinalBound.lift.{v, u} hsharp
  rw [← hk, ← ht] at hs
  have hs' : HasSharpCardinalBound κ' τ' := fun a ha b hb ↦ Cardinal.lift_lt.mp (by
    rw [Cardinal.lift_power]
    exact hs _ (Cardinal.lift_lt.mpr ha) _ (Cardinal.lift_lt.mpr hb))
  have h' : AccessibleCompactEmbedding.IsIndKappaAccessible C κ' :=
    (isKappaAccessibleQuasicategoryInd_lift_iff κ').mp
      (hk.symm ▸ (isKappaAccessibleQuasicategoryInd_lift_iff κ).mpr h)
  exact (isKappaAccessibleQuasicategoryInd_lift_iff τ).mp
    (ht ▸ (isKappaAccessibleQuasicategoryInd_lift_iff τ').mpr (h'.of_sharpRank hκ' hτ' hlt' hs'))

/-- Raising the accessibility rank in a larger ambient universe preserves the smallness
bound. The new presentation into the given target composes through the supplied
equivalence from the original Ind-category. -/
theorem exists_indEquivalence_of_sharpRank_of_ulift {A : SSet.{u}} [A.Quasicategory]
    {C : SSet.{max (u + 1) w}} {κ τ : Cardinal.{v}} [Small.{u} τ.out]
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ C)
    (he : categoricalEquivalences e)
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (q : (indObjects B τ : SSet.{u + 1}) ⟶ (indObjects A κ : SSet.{u + 1})),
      categoricalEquivalences q ∧
        categoricalEquivalences ((SSet.uliftFunctor.{w, u + 1}).map q ≫ e) := by
  let D := (indObjects A κ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  have h : AccessibleCompactEmbedding.IsIndKappaAccessible D κ :=
    ⟨A, inferInstance, 𝟙 D, categoricalEquivalences.id_mem D⟩
  obtain ⟨B, hB, q, hq⟩ := h.of_sharpRank_of_small hκ hτ hlt hsharp
  exact ⟨B, hB, q, hq, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hq) he⟩

end

end HigherToposTheory
