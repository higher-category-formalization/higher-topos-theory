module

import all Examples.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.CompactDiagramUndercategories

/-!
# Compact undercategories of a moving finite diagram of compact opens

In the nerve of the opens of `ℕ`, the edge `{1} ⊆ {1, 2}` is a finite diagram with two
distinct vertices, both compact opens. HTT Corollary 5.3.4.14 makes both its thin and its fat
undercategory compact left fibrations.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory.Examples.KappaCompactLeftFibrations
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactDiagramUndercategories

noncomputable section

private def one : Opens ℕ := ⟨{1}, isOpen_discrete _⟩

private def oneLeTwo : one ⟶ twoPoint :=
  homOfLE fun n hn ↦ by
    change n ∈ ({1, 2} : Set ℕ)
    exact Or.inl hn

/-- The moving edge `{1} ⊆ {1, 2}` in the nerve of the opens of `ℕ`. -/
private def edge : (Δ[1] : SSet.{0}) ⟶ B :=
  yonedaEquiv.symm (nerve.edgeMk oneLeTwo).edge

private theorem one_ne_twoPoint : one ≠ twoPoint := by
  intro h
  have : (2 : ℕ) ∈ (one : Set ℕ) := by rw [h]; exact Or.inr rfl
  exact absurd this (by simp [one])

/-- The two endpoints of the edge are distinct vertices. -/
theorem edge_moving :
    edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  exact one_ne_twoPoint (congrArg nerveEquiv h)

private theorem edge_vertex_le (x : (Δ[1] : SSet.{0}) _⦋0⦌) :
    nerveEquiv (edge.app (op ⦋0⦌) x) ≤ twoPoint := by
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases k
  · exact leOfHom oneLeTwo
  · exact le_rfl

private theorem edge_vertex_compact (x : (Δ[1] : SSet.{0}) _⦋0⦌) :
    IsKappaCompactObject.{0, 1, 0} κ (edge.app (op ⦋0⦌) x) := by
  rw [← nerveEquiv.symm_apply_apply (edge.app (op ⦋0⦌) x)]
  apply (isKappaCompactObject_iff_isKappaCompactLeftFibration _).2
  apply under_compact
  exact ((((Set.finite_singleton (2 : ℕ)).insert 1).subset (edge_vertex_le x))).isCompact

private theorem edge_small : IsKappaSmall (Δ[1] : SSet.{0}) κ :=
  (isKappaSmall_aleph0_iff _).2 inferInstance

/-- HTT Corollary 5.3.4.14 for the moving edge: its undercategory is a compact left fibration. -/
theorem edge_undercategory_compact :
    IsKappaCompactLeftFibration.{0, 1, 0} κ
      (Over.mk (simplicialUndercategoryProjection edge)) :=
  isKappaCompactLeftFibration_simplicialUndercategoryProjection
    (under_compact isCompact_twoPoint).1 edge_small edge edge_vertex_compact

/-- The fat undercategory of the moving edge is a compact left fibration as well. -/
theorem edge_fatUndercategory_compact :
    IsKappaCompactLeftFibration.{0, 1, 0} κ (Over.mk (fatUndercategoryProjection edge)) :=
  isKappaCompactLeftFibration_fatUndercategoryProjection
    (under_compact isCompact_twoPoint).1 edge_small edge edge_vertex_compact

end

end HigherToposTheory.Examples.CompactDiagramUndercategories
