module

import HigherToposTheory.Chapter1.Quasicategories
import HigherToposTheory.Chapter1.RightMappingCompositionChoices
import HigherToposTheory.Chapter1.StrictRightMappingComposition

/-!
# Moving example for HTT Remark 1.2.2.4

On the contractible Kan complex `StrictCompositeObstruction.labels`,
`StrictCompositeObstruction.no_right_mapping_space_map` shows that there is no
automorphism-equivariant strict composition map on the right mapping spaces
`Hom^R(point 0, point 1) × Hom^R(point 1, point 2) ⟶ Hom^R(point 0, point 2)`,
and `StrictCompositeObstruction.two_different_filled_long_sides` gives two distinct
1-simplices filling the same composable pair `(coloredEdge 0 1, coloredEdge 1 2)`.

Nevertheless, because `labels` is an `∞`-category, `rightMappingCompositionChoices`
is a contractible Kan complex: composition maps exist, any two choices are simplicially
homotopic, and every choice recovers the composite homotopy class in `labels.HomotopyCategory`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.StrictCompositeObstruction
open scoped Simplicial

namespace HigherToposTheory.Examples.RightMappingCompositionChoices

private theorem labels_quasicategory : labels.Quasicategory := by
  rw [quasicategory_iff_innerHornFilling]
  intro n i _ _ a
  exact all_horns n i a

/-- On `labels`, no equivariant strict composition map exists, yet the space of composition
choices `rightMappingCompositionChoices (point 0) (point 1) (point 2)` is a contractible
Kan complex. -/
theorem labels_compositionChoices_contractible :
    (rightMappingCompositionChoices (point 0) (point 1) (point 2)).KanComplex ∧
      LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (Limits.terminal.from
          (rightMappingCompositionChoices (point 0) (point 1) (point 2))) := by
  have : labels.Quasicategory := labels_quasicategory
  exact rightMappingCompositionChoices_contractible (point 0) (point 1) (point 2)

/-- Any composition choice on `labels` yields a map on right mapping spaces that is unique up to
simplicial homotopy and computes the homotopy-category composite on every composable pair. -/
theorem labels_composition_choice_witness :
    ∃ v : (rightMappingCompositionChoices (point 0) (point 1) (point 2)) _⦋0⦌,
      let c := rightMappingCompositionOfVertex (point 0) (point 1) (point 2) v
      (∀ v' : (rightMappingCompositionChoices (point 0) (point 1) (point 2)) _⦋0⦌,
        Nonempty (SSet.Homotopy c
          (rightMappingCompositionOfVertex (point 0) (point 1) (point 2) v'))) ∧
      (∀ (a : (rightMappingSpace (point 0) (point 1)) _⦋0⦌)
          (b : (rightMappingSpace (point 1) (point 2)) _⦋0⦌),
        SSet.HomotopyCategory.homMk
          (rightMappingSpaceEdge (point 0) (point 2) (c.app (op ⦋0⦌) (a, b))) =
          SSet.HomotopyCategory.homMk (rightMappingSpaceEdge (point 0) (point 1) a) ≫
            SSet.HomotopyCategory.homMk (rightMappingSpaceEdge (point 1) (point 2) b)) := by
  have : labels.Quasicategory := labels_quasicategory
  obtain ⟨v⟩ := rightMappingCompositionChoices_nonempty (point 0) (point 1) (point 2)
  exact ⟨v, fun v' ↦ rightMappingComposition_homotopic (point 0) (point 1) (point 2) v v',
    fun a b ↦ rightMappingComposition_homotopyCategory (point 0) (point 1) (point 2) v a b⟩

/-- Concrete non-identity edges `coloredEdge 0 1` and `coloredEdge 1 2` are represented as
vertices of the Book right mapping spaces, and any chosen composition sends them to the
homotopy class of `coloredEdge 0 2` (and equally `onEdge (coloredEdge 0 2)`). -/
theorem labels_nondegenerate_edges_compose :
    ∃ (a : (rightMappingSpace (point 0) (point 1)) _⦋0⦌)
      (b : (rightMappingSpace (point 1) (point 2)) _⦋0⦌),
      rightMappingSpaceEdge (point 0) (point 1) a = coloredEdge 0 1 ∧
      rightMappingSpaceEdge (point 1) (point 2) b = coloredEdge 1 2 ∧
      ∀ v : (rightMappingCompositionChoices (point 0) (point 1) (point 2)) _⦋0⦌,
        SSet.HomotopyCategory.homMk
          (rightMappingSpaceEdge (point 0) (point 2)
            ((rightMappingCompositionOfVertex (point 0) (point 1) (point 2) v).app
              (op ⦋0⦌) (a, b))) =
          SSet.HomotopyCategory.homMk (coloredEdge 0 2) := by
  have : labels.Quasicategory := labels_quasicategory
  let a : (rightMappingSpace (point 0) (point 1)) _⦋0⦌ :=
    (rightMappingSpaceIso (point 0) (point 1)).inv.app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (point 0) (point 1)).symm
        (coloredEdge 0 1))
  let b : (rightMappingSpace (point 1) (point 2)) _⦋0⦌ :=
    (rightMappingSpaceIso (point 1) (point 2)).inv.app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (point 1) (point 2)).symm
        (coloredEdge 1 2))
  have hEdge (i j : Fin 3) (e : labels.Edge (point i) (point j)) :
      rightMappingSpaceEdge (point i) (point j)
        ((rightMappingSpaceIso (point i) (point j)).inv.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
            (point i) (point j)).symm e)) = e := by
    rw [rightMappingSpaceEdge_eq_vertexEquiv]
    have hinv : (rightMappingSpaceIso (point i) (point j)).hom.app (op ⦋0⦌)
        ((rightMappingSpaceIso (point i) (point j)).inv.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
            (point i) (point j)).symm e)) =
        (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
          (point i) (point j)).symm e :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (rightMappingSpaceIso (point i) (point j)).inv_hom_id (op ⦋0⦌)) _
    rw [hinv, Equiv.apply_symm_apply]
  refine ⟨a, b, hEdge 0 1 (coloredEdge 0 1), hEdge 1 2 (coloredEdge 1 2), fun v ↦ ?_⟩
  rw [rightMappingComposition_homotopyCategory (point 0) (point 1) (point 2) v a b,
    hEdge 0 1 (coloredEdge 0 1), hEdge 1 2 (coloredEdge 1 2)]
  exact SSet.HomotopyCategory.homMk_comp_homMk filledTriangle

end HigherToposTheory.Examples.RightMappingCompositionChoices
