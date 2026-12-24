module

public import HigherToposTheory.Chapter5.CompactGeneratorFilteredSlices
public import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
public import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

public section

open CategoryTheory Limits MorphismProperty MonoidalClosed SSet
open LeanFormalizations.Quasicategories (IsKappaSmall functionSpaceDiagramPoint)
open scoped Simplicial

universe u v shape

namespace HigherToposTheory.FunctorAccessibility

/-- Feed the canonical slices of the original vertices to the original
section-space comparison and to literal pointwise evaluation. -/
theorem filtered_joinDiagramComma_of_smallCompactPresentations {C K : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (F : K ⟶ C) {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, u, shape} C τ)
    (hcompact : ∀ z : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsSmallKappaCompact.{u, u, shape} (z ≫ (fullSubcategory C P).ι) τ)
    (hgen : ∀ x : K _⦋0⦌, ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{shape} J)
      (d : J ⟶ (fullSubcategory C P : SSet.{u})) (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ (fullSubcategory C P).ι ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x ≫ F)
    (hcolim : AdmitsSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ)
    (htransport : PreservesSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ) :
    let i := (fullSubcategory C P).ι
    IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ ∧
      (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval i F x)) ∧
      IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  let i := (fullSubcategory C P).ι
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hq := isCocartesianFibration_projection i F
  have hslice (x : K _⦋0⦌) :
      IsKappaFiltered (joinComma i (SSet.const x ≫ F)) τ ∧
        IsColimitDiagram (joinCommaCone i (SSet.const x ≫ F)) := by
    obtain ⟨J, hsmall, d, c, hJ, hc, hbase, htip⟩ := hgen x
    let _ : FunctorToTypes.Small.{shape} J := hsmall
    have h := filteredCanonicalSlice_of_smallCompactPresentation P _ d c hbase htip hC hJ hc hcompact
    exact ⟨h.1, h.2.2⟩
  apply filtered_joinDiagramComma_and_colimit i F hκ hτ hκτ hsharp hK
    hq _ hcolim htransport (fun x ↦ (hslice x).2)
  intro x
  let z := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let : InnerFibration (pullback.snd (projection i F) z) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isCocartesianFibration_iff_shared _).1 hq).1)
  let : (pullback (projection i F) z).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (projection i F) z)
  let : (joinComma i (z ≫ F)).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection (z ≫ F)))).1
  have he := categoricalEquivalences_joinCommaToArrow i (SSet.const x ≫ F)
  exact (isKappaFiltered_iff_of_categoricalEquivalence
    (categoricalEquivalences.comp_mem _ _ he
      (categoricalEquivalences.of_isIso (fiberIso i F x).hom))).1 (hslice x).1

open Opposite

/-- The relative compact-colimit closure supplies a marked colimit on
each of the given small filtered ambient diagrams. -/
theorem hasMarkedColimit_compactObjects {C : SSet.{u}} [C.Quasicategory]
    {L : SSet.{u}} [FunctorToTypes.Small.{shape} L] {κ τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hL : IsKappaSmall L τ) (hLκ : IsKappaFiltered L κ)
    (d : L ⟶ (smallKappaCompactObjects.{u, v, shape} C τ : SSet.{u})) :
    HasMarkedColimit
      (fun x ↦ IsSmallKappaCompact.{u, v, shape}
        (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ) d := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsSmallKappaCompact.{u, v, shape} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let i := (fullSubcategory C P).ι
  obtain ⟨c, hcBase, hc⟩ := hC hLκ (d ≫ i)
  have hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C τ :=
    fun hJ a ↦ hC (hJ.of_le hκ hle) a
  have hRange := hc.range_le_smallKappaCompactObjects hτ hCτ hL (by
    rw [hcBase]
    exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι]))
  exact ⟨c, hcBase, hc, (mem_fullSubcategory_obj_zero P _).1
    (hRange _ ⟨simplicialRightConeVertex L, rfl⟩)⟩

/-- CoCartesian transport of the given `τ`-small `κ`-filtered cones in the
literal compact arrow family for any simplicial parameter. -/
theorem preservesSmallFilteredFiberColimits_projection {C K : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ C) {κ τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hsize : ∀ {L : SSet.{u}}, IsKappaSmall L τ → FunctorToTypes.Small.{shape} L) :
    PreservesSmallFilteredFiberColimits (projection (smallKappaCompactObjects.{u, v, shape} C τ).ι F) κ τ :=
  preservesSmallFilteredFiberColimits_projection_of_markedColimits _ F (fun {L} hL hLκ d ↦ by
    let : FunctorToTypes.Small.{shape} L := hsize hL
    exact hasMarkedColimit_compactObjects hκ hτ hle hC hL hLκ d)

/-- The compact-object generation step on the original parameter. The
cofinal maps and the colimit cone are the literal comma evaluations. -/
theorem filtered_joinDiagramComma_of_compactObjectPresentations {C K : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ C) {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, u, shape} C κ)
    (hsize : ∀ {L : SSet.{u}}, IsKappaSmall L τ → FunctorToTypes.Small.{shape} L)
    (hgen : ∀ x : K _⦋0⦌, ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{shape} J)
      (d : J ⟶ (smallKappaCompactObjects.{u, u, shape} C τ : SSet.{u}))
      (c : simplicialRightCone J ⟶ C), IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app J ≫ c = d ≫ (smallKappaCompactObjects.{u, u, shape} C τ).ι ∧
        simplicialRightConePoint.app J ≫ c = SSet.const x ≫ F) :
    let i := (smallKappaCompactObjects.{u, u, shape} C τ).ι
    IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ ∧
      (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval i F x)) ∧
      IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun a ↦ IsSmallKappaCompact.{u, u, shape} (SSet.const (SSet.HomotopyCategory.objEquiv a)) τ
  have hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, u, shape} C τ :=
    fun hL a ↦ hC (hL.of_le hκ hκτ.le) a
  have hCol : AdmitsSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ :=
    admitsSmallFilteredFiberColimits_projection_of_markedColimits P F (fun {L} hL hLκ d ↦ by
      let : FunctorToTypes.Small.{shape} L := hsize hL
      exact hasMarkedColimit_compactObjects hκ hτ hκτ.le hC hL hLκ d)
  apply filtered_joinDiagramComma_of_smallCompactPresentations P F hκ hτ hκτ hsharp hK hCτ
    _ hgen hCol (preservesSmallFilteredFiberColimits_projection F hκ hτ hκτ.le hC hsize)
  intro z
  let v := SSet.yonedaEquiv z
  have hv : (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) = z ≫ (fullSubcategory C P).ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  rw [← hv]
  have h : IsSmallKappaCompact.{u, u, shape} (SSet.const v.val : Δ[0] ⟶ C) τ :=
    (mem_fullSubcategory_obj_zero P v.val).1 v.property
  exact fun {L} _ hL c hc ↦ h hL c hc

/-- Each original diagram of compact objects is compact in the actual
functor category, with independent cardinal and colimit indexing bounds. -/
theorem isSmallKappaCompact_compactGeneratorDiagram {C K : SSet.{u}} [C.Quasicategory]
    {τ : Cardinal.{v}} (hτ : τ.IsRegular) (hK : IsKappaSmall K τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C τ)
    (G : K ⟶ (smallKappaCompactObjects.{u, v, shape} C τ : SSet.{u})) :
    IsSmallKappaCompact.{u, v, shape}
      (diagramPoint (G ≫ (smallKappaCompactObjects.{u, v, shape} C τ).ι)) τ := by
  have hC' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hτ).2 hC
  apply (isSmallKappaCompact_iff_isKappaCompactObject (hC'.diagramCategory K) _).2
  rw [diagramPoint_eq_functionSpaceDiagramPoint]
  refine isSmallKappaCompact_diagramPoint_of_vertexwise hC' hK _ fun x ↦ ?_
  have hx : IsSmallKappaCompact.{u, v, shape}
      (SSet.const x ≫ G ≫ (smallKappaCompactObjects.{u, v, shape} C τ).ι) τ := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    exact (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) x).property
  have h := (isSmallKappaCompact_iff_isKappaCompactObject hC' _).1 hx
  simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply] using h

end HigherToposTheory.FunctorAccessibility
