import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations

/-!
# Original cones under localized filtered colimits

A moving diagram of local objects retains its entire edge in the family of
colimit cones. The same chosen colimit functor takes both a supplied
walking-arrow limit cone and a supplied empty limit cone to limits.
-/

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.FilteredColimitsOfLocalizations

noncomputable section

private abbrev EmptyShape : SSet.{u} :=
  (⊥ : (Δ[0] : SSet.{u}).Subcomplex)

private theorem finite_emptyShape : (EmptyShape.{u}).Finite :=
  SSet.finite_of_hasDimensionLT _ 0 (fun _ h ↦ absurd h (Nat.not_lt_zero _))

set_option backward.isDefEq.respectTransparency false in
/-- The section gives the original moving edge, and its apex functor preserves
the two original cones with their specified apex and legs. -/
theorem originalCones {I C : SSet.{u+1}} [C.Quasicategory] [FunctorToTypes.Small.{u} I]
    {E : C ⟶ C} (hE : IsLocalizationEndofunctor E) (hExact : IsLeftExact E)
    (hC : AdmitsFiniteColimits C.op)
    (hFiltered : FunctorFilteredColimits.HasLeftExactFilteredColimits.{u+1, u} C)
    (hI : IsFiltered I) (moving : (Δ[1] : SSet.{u+1}) ⟶
      functorSimplicialSet I (essentialImageSubcategory E))
    (edgeCone : simplicialLeftCone (Δ[1] : SSet.{u+1}) ⟶
      functorSimplicialSet I (essentialImageSubcategory E))
    (emptyCone : simplicialLeftCone EmptyShape.{u+1} ⟶
      functorSimplicialSet I (essentialImageSubcategory E))
    (hEdgeBase : simplicialLeftConeDiagram.app _ ≫ edgeCone = moving)
    (hEdge : IsLimitDiagram edgeCone) (hEmpty : IsLimitDiagram emptyCone) :
    let D : SSet.{u+1} := essentialImageSubcategory E
    ∃ (F : functorSimplicialSet I D ⟶ D)
      (liftedEdge : (Δ[1] : SSet.{u+1}) ⟶ (colimitDiagrams I D : SSet.{u+1})),
      liftedEdge ≫ colimitDiagramRestriction I D = moving ∧
      liftedEdge ≫ colimitDiagramApex I D = moving ≫ F ∧
      simplicialLeftConeDiagram.app _ ≫ (edgeCone ≫ F) = moving ≫ F ∧
      IsLimitDiagram (edgeCone ≫ F) ∧ IsLimitDiagram (emptyCone ≫ F) := by
  obtain ⟨M⟩ := hE.hasLeftExactFilteredColimits_essentialImage hExact hC hFiltered I hI
  let t := M.chooseCone
  have ht : t ≫ colimitDiagramRestriction I _ = 𝟙 _ := M.restrict_chooseCone
  have hLex := M.leftExact
  refine ⟨colimitFunctorFromSection t, moving ≫ t, ?_, Category.assoc _ _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, ht, Category.comp_id]
  · rw [← Category.assoc, hEdgeBase]
  · exact hLex.isLimitDiagram_postcomp inferInstance hEdge
  · exact hLex.isLimitDiagram_postcomp finite_emptyShape hEmpty

/-- In the form of HTT Definition 7.3.4.2, every colimit section of a filtered shape on the
essential image, not only the constructed one, preserves the supplied limit cone. -/
theorem everySection_preservesEdgeCone {I C : SSet.{u+1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} I] {E : C ⟶ C} (hE : IsLocalizationEndofunctor E)
    (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op)
    (hFiltered : FunctorFilteredColimits.HasLeftExactFilteredColimits.{u+1, u} C)
    (hI : IsFiltered I)
    (t : functorSimplicialSet I (essentialImageSubcategory E) ⟶
      (colimitDiagrams I (essentialImageSubcategory E) : SSet.{u+1}))
    (ht : t ≫ colimitDiagramRestriction I _ = 𝟙 _)
    (edgeCone : simplicialLeftCone (Δ[1] : SSet.{u+1}) ⟶
      functorSimplicialSet I (essentialImageSubcategory E))
    (hEdge : IsLimitDiagram edgeCone) :
    IsLimitDiagram (edgeCone ≫ colimitFunctorFromSection t) :=
  (hE.filteredColimitsAreLeftExact_essentialImage hExact hC hFiltered I hI t ht
    ).isLimitDiagram_postcomp inferInstance hEdge

end

end HigherToposTheoryExamples.FilteredColimitsOfLocalizations
