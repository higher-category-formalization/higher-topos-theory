module

import all HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter6.SpacesSliceMappingReflection
import HigherToposTheory.Chapter7.RelativeBandFunctor

/-!
# Discrete fibers in the slice of spaces
-/

section
open CategoryTheory HomotopicalAlgebra SSet Opposite Limits
open CartesianMonoidalCategory MonoidalCategory MonoidalClosed EnrichedOrdinaryCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace HigherToposTheory
open BifibrantSliceNerve KanAmbientComparison RealizationConnectivity
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] sliceChartSelfEnrichment
attribute [local instance] kanQuillenModelCategory liftedModelCategory
theorem truncatedSliceVertex {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    [Fibration f] (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated 0 (pullback f v)) :
    IsTruncatedObject 0 (overcategoryVertex (spacesEdge f)) := by
  let hY := kanBifibrant Y
  obtain ⟨a, ha, hk⟩ := exists_kanOriginalEndpoint hY (p1_point hY)
  let b := fromStrictSliceObject hY (SpacesSliceMapping.kanSliceObj f)
  have hb' : originalArrow b = Over.mk f := originalArrow_ofOriginalArrow _ _
  have hb : strictSliceObject hY b = SpacesSliceMapping.kanSliceObj f :=
    Subtype.ext (originalArrow_ofOriginalArrow _ _)
  let : ((originalArrow b).left).KanComplex := by
    rw [hb']
    exact ‹X.KanComplex›
  let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h1 := nonempty_iso_app_of_areHomotopic hk
    ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b)
  rw [comparison_vertex] at h1
  have h2 : (simplicialNerveFunctor.map (strictSliceChart hY) ≫ a).app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b) =
      a.app (op ⦋0⦌) ((coherentNerveVertexEquiv (SplitUniverseQuillen.lifted.{u, u + 1}
        (KanSliceBaseChange.KanSlice Y))).symm
        (SpacesSliceMapping.kanSliceObj f)) := by
    change a.app _ ((simplicialNerveFunctor.map (strictSliceChart hY)).app _
      ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b)) = _
    rw [nerveMap_vertex_of_object]
    change a.app _ ((coherentNerveVertexEquiv _).symm (strictSliceObject hY b)) = _
    rw [hb]
  rw [h2, overcategoryVertex_spacesEdge_congr f hb'] at h1
  obtain ⟨e⟩ := h1
  apply (isTruncatedObject_iff_of_iso e 0).1
  exact (isTruncatedObject_iff_of_categoricalEquivalence ha _).2
    (SpacesSliceMapping.isTruncatedObject_kanSlice_of_truncated_fibers f 0 hp)
end HigherToposTheory

end
