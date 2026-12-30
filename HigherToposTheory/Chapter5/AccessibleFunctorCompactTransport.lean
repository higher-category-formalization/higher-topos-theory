module

public import HigherToposTheory.Chapter5.CompactGeneratorFilteredSlices
public import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
public import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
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
    (hC : HasSmallKappaFilteredColimits.{u, u, shape} C τ)
    (hcompact : ∀ z : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsKappaCompactObject.{u, u, shape} τ (SSet.yonedaEquiv (z ≫ (fullSubcategory C P).ι)))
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
    (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hL : IsKappaSmall L τ) (hLκ : IsKappaFiltered L κ)
    (d : L ⟶ (kappaCompactObjectSubcategory.{u, v, shape} C τ : SSet.{u})) :
    HasMarkedColimit
      (fun x ↦ IsKappaCompactObject.{u, v, shape} τ (SSet.HomotopyCategory.objEquiv x)) d := by
  let i := (kappaCompactObjectSubcategory.{u, v, shape} C τ).ι
  obtain ⟨c, hcBase, hc⟩ := hC.exists_colimit hLκ (d ≫ i)
  have hz := hc.isKappaCompactObject_of_vertexwise (hC.of_le hτ hle) hL (fun x ↦ by
    rw [hcBase]
    exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) x).property)
  refine ⟨c, hcBase, hc, ?_⟩
  change IsKappaCompactObject.{u, v, shape} τ (c.app (op ⦋0⦌) (simplicialRightConeVertex L))
  have e : c.app (op ⦋0⦌) (simplicialRightConeVertex L) =
      SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ c) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [e]
  exact hz

/-- CoCartesian transport of the given `τ`-small `κ`-filtered cones in the
literal compact arrow family for any simplicial parameter. -/
theorem preservesSmallFilteredFiberColimits_projection {C K : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ C) {κ τ : Cardinal.{v}} (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (hsize : ∀ {L : SSet.{u}}, IsKappaSmall L τ → FunctorToTypes.Small.{shape} L) :
    PreservesSmallFilteredFiberColimits
      (projection (kappaCompactObjectSubcategory.{u, v, shape} C τ).ι F) κ τ :=
  preservesSmallFilteredFiberColimits_projection_of_markedColimits _ F (fun {L} hL hLκ d ↦ by
    let : FunctorToTypes.Small.{shape} L := hsize hL
    exact hasMarkedColimit_compactObjects hτ hle hC hL hLκ d)

/-- The compact-object generation step on the original parameter. The
cofinal maps and the colimit cone are the literal comma evaluations. -/
theorem filtered_joinDiagramComma_of_compactObjectPresentations {C K : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ C) {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K τ)
    (hC : HasSmallKappaFilteredColimits.{u, u, shape} C κ)
    (hsize : ∀ {L : SSet.{u}}, IsKappaSmall L τ → FunctorToTypes.Small.{shape} L)
    (hgen : ∀ x : K _⦋0⦌, ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{shape} J)
      (d : J ⟶ (kappaCompactObjectSubcategory.{u, u, shape} C τ : SSet.{u}))
      (c : simplicialRightCone J ⟶ C), IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app J ≫ c = d ≫ (kappaCompactObjectSubcategory.{u, u, shape} C τ).ι ∧
        simplicialRightConePoint.app J ≫ c = SSet.const x ≫ F) :
    let i := (kappaCompactObjectSubcategory.{u, u, shape} C τ).ι
    IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ ∧
      (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval i F x)) ∧
      IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun a ↦ IsKappaCompactObject.{u, u, shape} τ (SSet.HomotopyCategory.objEquiv a)
  have hCτ : HasSmallKappaFilteredColimits.{u, u, shape} C τ := hC.of_le hτ hκτ.le
  have hCol : AdmitsSmallFilteredFiberColimits (projection (fullSubcategory C P).ι F) κ τ :=
    admitsSmallFilteredFiberColimits_projection_of_markedColimits P F (fun {L} hL hLκ d ↦ by
      let : FunctorToTypes.Small.{shape} L := hsize hL
      exact hasMarkedColimit_compactObjects hτ hκτ.le hC hL hLκ d)
  apply filtered_joinDiagramComma_of_smallCompactPresentations P F hκ hτ hκτ hsharp hK hCτ
    _ hgen hCol (preservesSmallFilteredFiberColimits_projection F hτ hκτ.le hC hsize)
  intro z
  rw [SSet.yonedaEquiv_comp]
  exact (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv z).property

/-- Each original diagram of compact objects is compact in the actual
functor category, with independent cardinal and colimit indexing bounds. -/
theorem isKappaCompactObject_compactGeneratorDiagram {C K : SSet.{u}}
    {τ : Cardinal.{v}} (hK : IsKappaSmall K τ)
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C τ)
    (G : K ⟶ (kappaCompactObjectSubcategory.{u, v, shape} C τ : SSet.{u})) :
    IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv (functionSpaceDiagramPoint
      (G ≫ (kappaCompactObjectSubcategory.{u, v, shape} C τ).ι))) :=
  isSmallKappaCompact_diagramPoint_of_vertexwise hC hK _ fun x ↦
    (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) x).property

end HigherToposTheory.FunctorAccessibility
