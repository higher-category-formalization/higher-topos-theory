module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonKanTriangleCharts
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryUnits
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.SliceConnectivity

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

/-- Transport a sphere cone, its specified evaluation, and its unit
along an equivalence of the ambient quasicategories. -/
def SphereTruncation.mapEquivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F)
    {a : C _⦋0⦌} {i : ℕ} (τ : SphereTruncation a i) :
    SphereTruncation (F.app _ a) i := by
  let Q := pointSliceMap F a
  have hQ : categoricalEquivalences Q := by
    dsimp only [Q]
    rw [pointSliceMap_eq]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp (pointClass a) F hF)
      (categoricalEquivalences.of_isIso _)
  have hEv := pointSliceMap_overcategoryVertex F τ.evaluation
  let ev := τ.evaluation.map F
  let v := (τ.unit.map Q).ofEq hEv rfl
  refine ⟨τ.cone ≫ F, ?_, (isLimitDiagram_comp_iff_of_categoricalEquivalences hF τ.cone).2 τ.isLimit,
    _, ev, ?_, _, v, ?_⟩
  · rw [← Category.assoc, τ.cone_restrict, SSet.const_comp]
  · change SSet.yonedaEquiv.symm (τ.evaluation.map F).edge = sphereEvaluationEdge i ≫ τ.cone ≫ F
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, τ.evaluation_eq, Category.assoc]
  · exact truncationUnit_map hQ 0 τ.unit τ.isLocalization

/-- The literal given sphere can be read in the Kan-family chart.
The lifted evaluation and unit come from the same specified cone and unit. -/
theorem exists_sphereTruncation_in_chart {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (J : D ⟶ C) (hJ : categoricalEquivalences J)
    {a : C _⦋0⦌} {i : ℕ} (τ : SphereTruncation a i) :
    ∃ (I : C ⟶ D) (τ' : SphereTruncation (I.app _ a) i),
      categoricalEquivalences I ∧ AreHomotopic (I ≫ J) (𝟙 C) ∧
      τ'.cone = τ.cone ≫ I ∧
      τ'.evaluation.edge = (τ.evaluation.map I).edge ∧
      τ'.unit.edge = (τ.unit.map (pointSliceMap I a)).edge ∧
      AreHomotopic (τ'.cone ≫ J) τ.cone ∧
      Nonempty (Arrow.mk (HomotopyCategory.homMk (τ'.evaluation.map J)) ≅
        Arrow.mk (HomotopyCategory.homMk τ.evaluation)) := by
  obtain ⟨I, hIJ, hJI⟩ := (categoricalEquivalences_iff_exists_inverse J).1 hJ
  have hI := (categoricalEquivalences_iff_exists_inverse I).2 ⟨J, hJI, hIJ⟩
  have h := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hJI
  let τ' := τ.mapEquivalence hI
  refine ⟨I, τ', hI, h, rfl, rfl, rfl, ?_, ?_⟩
  · simpa only [τ', SphereTruncation.mapEquivalence, Category.assoc, Category.comp_id] using
      h.comp_left τ.cone
  · obtain ⟨j⟩ := arrow_iso_of_areHomotopic h τ.evaluation
    exact ⟨eqToIso (boundaryArrow_map_comp τ.evaluation I J) ≪≫ j ≪≫
      eqToIso (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
        (τ.evaluation.map (𝟙 C)) τ.evaluation (by rfl))⟩

end
end HigherToposTheory.RelativeHomotopyBoundary
