module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

public section

/-!
# The Yoneda image of the walking arrow in Ind

Evaluation at the target is empty on the source representable and inhabited
on the target representable. The filtered diagram is the actual Yoneda
image of the walking arrow. Its Ind colimit cone is preserved by both
restricted evaluation and the large corepresentable at the target.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactYonedaInInd

noncomputable section

abbrev ArrowShape : SSet.{0} := Δ[1]
abbrev I : SSet.{1} := Δ[1]
abbrev endpoint (i : Fin 2) : ArrowShape _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
abbrev largeEndpoint (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
abbrev κ := Cardinal.aleph0.{1}

private local instance : ArrowShape.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 1} Cardinal.isRegular_aleph0).quasicategory

def diagram : I ⟶ (indObjects ArrowShape κ : SSet.{1}) :=
  (uliftStdIso.{0, 1} ⦋1⦌).inv ≫ printedIndYoneda ArrowShape Cardinal.isRegular_aleph0

abbrev evaluation := printedIndEvaluation κ (endpoint 1)

abbrev evaluated (i : Fin 2) :=
  (spaces.vertexEquiv ((diagram ≫ evaluation).app (op ⦋0⦌) (largeEndpoint i))).obj

private theorem diagram_vertex (i : Fin 2) :
    diagram.app (op ⦋0⦌) (largeEndpoint i) =
      printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint i) := by
  change (printedIndYoneda ArrowShape Cardinal.isRegular_aleph0).app (op ⦋0⦌)
    ((uliftStdIso.{0, 1} ⦋1⦌).inv.app (op ⦋0⦌) (largeEndpoint i)) = _
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem evaluated_eq (i : Fin 2) :
    evaluated i =
      (printedYonedaObject (endpoint 1) ⟶[SSet.{0}] printedYonedaObject (endpoint i)) := by
  unfold evaluated
  change (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (endpoint 1)) spaces.{0}).app
    (op ⦋0⦌) ((indObjects ArrowShape κ).ι.app (op ⦋0⦌) (diagram.app (op ⦋0⦌) (largeEndpoint i))))).obj = _
  rw [diagram_vertex, printedIndYonedaVertex_ι, printedYonedaPresheaf_asVertex, eval_functionSpaceVertex]
  exact printedYonedaPresheaf_vertex (endpoint i) (endpoint 1)

set_option backward.isDefEq.respectTransparency false in
private theorem no_backward_enriched_vertex :
    IsEmpty ((printedYonedaObject (endpoint 1) ⟶[SSet.{0}] printedYonedaObject (endpoint 0)) _⦋0⦌) := by
  refine ⟨fun v ↦ ?_⟩
  let e := (coherentNerveEdgeEquiv (printedYonedaObject (endpoint 1))
    (printedYonedaObject (endpoint 0))).symm v
  let η := topologicalCoherentRealizationAdjunction.unit.app ArrowShape
  have hsource : (simplicialNerveFunctor.obj (realizationSingularCategory ArrowShape)).δ (1 : Fin 2)
      (SSet.yonedaEquiv e.val) =
      η.app (op ⦋0⦌) (endpoint 1) := by
    apply (coherentNerveVertexEquiv _).injective
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact e.property.1.trans (printedYonedaObject_unit (endpoint 1)).symm
  have htarget : (simplicialNerveFunctor.obj (realizationSingularCategory ArrowShape)).δ (0 : Fin 2)
      (SSet.yonedaEquiv e.val) = η.app (op ⦋0⦌) (endpoint 0) := by
    apply (coherentNerveVertexEquiv _).injective
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact e.property.2.trans (printedYonedaObject_unit (endpoint 0)).symm
  let g := SSet.Edge.mk (SSet.yonedaEquiv e.val) hsource htarget
  let F := SSet.mapHomotopyCategory η
  let : F.IsEquivalence :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence ArrowShape).isEquivalence_mapHomotopyCategory
  let a : SSet.HomotopyCategory.mk (endpoint 1) ⟶ SSet.HomotopyCategory.mk (endpoint 0) :=
    F.preimage (SSet.HomotopyCategory.homMk g)
  obtain ⟨d, _⟩ := exists_edge_of_homotopyCategory_hom a
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    ((nonempty_rightMappingSpace_stdSimplex_vertices_iff 1 0).1
      ⟨(rightMappingSpaceVertexEquiv _ _).symm d⟩)

/-- The walking-arrow restriction of the actual Ind Yoneda embedding takes
distinct values at its endpoints, its target vertex is canonically `κ`-compact,
and its filtered colimit cone is preserved by restricted evaluation, the
canonical compact test cone, and the large corepresentable at the target. -/
theorem compactYonedaWalkingArrow :
    diagram ≫ (indObjects ArrowShape κ).ι =
      (uliftStdIso.{0, 1} ⦋1⦌).inv ≫ printedYonedaEmbedding ArrowShape ∧
    IsEmpty ((evaluated 0) _⦋0⦌) ∧ Nonempty ((evaluated 1) _⦋0⦌) ∧
    IsKappaCompactObject.{1, 1, 0} κ
      (printedIndYonedaVertex (κ := κ) Cardinal.isRegular_aleph0 (endpoint 1)) ∧
    ∃ c : simplicialRightCone I ⟶ (indObjects ArrowShape κ : SSet.{1}),
      simplicialRightConeDiagram.app I ≫ c = diagram ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ evaluation) ∧
      IsColimitDiagram (compactTestCone
        (printedIndYonedaVertex (κ := κ) Cardinal.isRegular_aleph0 (endpoint 1)) c) ∧
      IsColimitDiagram ((uliftJoinStdIso.{1, 2} I ⦋0⦌).inv ≫
        SSet.uliftFunctor.{2, 1}.map c ≫
          printedIndCorepresentable Cardinal.isRegular_aleph0 (endpoint 1)) := by
  have hI : IsKappaFiltered I κ :=
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  let : FunctorToTypes.Small.{0} I := fun d ↦ small_of_injective stdSimplex.objEquiv.injective
  have hcompact : IsKappaCompactObject.{1, 1, 0} κ
      (printedIndYonedaVertex (κ := κ) Cardinal.isRegular_aleph0 (endpoint 1)) :=
    isKappaCompactObject_printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint 1)
  obtain ⟨c, hbase, hc⟩ := hcompact.1.exists_colimit hI diagram
  refine ⟨?_, ?_, ?_, hcompact, c, hbase, hc, isColimitDiagram_printedIndEvaluation hI c hc _,
    hcompact.2 hI c hc, ?_⟩
  · rw [diagram, Category.assoc, printedIndYoneda_ι]
  · rw [evaluated_eq]
    exact no_backward_enriched_vertex
  · rw [evaluated_eq]
    exact ⟨printedYonedaIdentity (endpoint 1)⟩
  · exact printedIndYoneda_isKappaCompact Cardinal.isRegular_aleph0 (endpoint 1) hI c hc

-- Both original vertices of the walking arrow give the actual lifted classifier comparison.
example (i : Fin 2) :
    LeftFibrationCovariantZigzag
      (Over.mk (Limits.pullback.snd pointedSpacesProjection
        (printedIndCorepresentable (κ := κ) Cardinal.isRegular_aleph0 (endpoint i))))
      (Over.mk (Limits.pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{2, 1}).map (printedIndEvaluation κ (endpoint i)) ≫ spacesValueUniverseLift))) :=
  printedIndCorepresentable_equivalent_evaluation (κ := κ) Cardinal.isRegular_aleph0 (endpoint i)

end
end HigherToposTheory.Examples.CompactYonedaInInd
