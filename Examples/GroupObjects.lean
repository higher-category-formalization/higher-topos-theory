module

import HigherToposTheory.Chapter7.GroupObjects
import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
# Group objects in the nerve of `0 < 1`

Witnesses for HTT Definition 7.2.2.1, Proposition 7.2.2.4 and Corollary 7.2.2.5 in the nerve of
the ordinal `0 < 1`, whose final object is `1`.

1. The constant simplicial object at `1` is a group object. By Proposition 7.2.2.4 each of its
   face cones `U(S) ← U([n]) → U(S′)` is a product diagram, and by Corollary 7.2.2.5 the identity,
   which preserves finite products, carries it to a group object.
2. The constant simplicial object at `0` is a groupoid object but not a group object: its
   degree-zero term is not final, so clause (1) of Proposition 7.2.2.4 is needed.
3. The edge `0 ⟶ 1` is not a pointed object, since its source `0` is not final, and the identity
   of `1` is one.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace GroupObjectsExamples

noncomputable section

private abbrev Two := ULift.{0} (Fin 2)

private def vertex (i : Fin 2) : (nerve Two) _⦋0⦌ := nerveEquiv.symm (ULift.up i)

private def constAt (i : Fin 2) : SimplicialObjectIn (nerve Two) := SSet.const (vertex i)

private def isTerminalOne : IsTerminal (ULift.up (1 : Fin 2) : Two) :=
  IsTerminal.ofUniqueHom (fun y ↦ homOfLE (ULift.up_le.2 (Fin.le_last y.down)))
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem isFinal_one : IsFinal (nerve Two) (vertex 1) :=
  (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨isTerminalOne⟩

private theorem not_isFinal_zero : ¬ IsFinal (nerve Two) (vertex 0) := by
  intro h
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 h
  have h10 : (ULift.up (1 : Fin 2) : Two) ≤ ULift.up 0 := leOfHom (t.from (ULift.up 1))
  exact absurd (ULift.up_le.1 h10) (by decide)

private theorem degree_constAt (i : Fin 2) :
    SSet.yonedaEquiv ((constAt i).degree 0) = vertex i := by
  rw [constAt, SimplicialObjectIn.degree_const, SSet.yonedaEquiv_const]

/-! ### 1. The constant simplicial object at the final object -/

private theorem isGroupObject_constAt_one : IsGroupObject (constAt 1) :=
  ⟨isGroupoidObject_const (vertex 1), by rw [degree_constAt]; exact isFinal_one⟩

/-- Its face cones are product diagrams (Proposition 7.2.2.4). -/
example (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hST : S ∪ T = Finset.univ)
    (h : S ∩ T = {s}) : IsProductDiagram (faceProductDiagram (constAt 1) S T s h) :=
  ((isGroupObject_iff_isProductDiagram _).1 isGroupObject_constAt_one).2 n S T s hST h

/-- The identity preserves finite products, so it carries the group object to a group object
(Corollary 7.2.2.5). -/
example : IsGroupObject (constAt 1 ≫ 𝟙 (nerve Two)) :=
  isGroupObject_constAt_one.comp_of_preservesFiniteProductDiagrams
    (fun _ _ g hg ↦ by rwa [Category.comp_id])

/-- It lies in `Grp(N(0 < 1))`. -/
example : (simplicialObjectVertexEquiv (nerve Two)).symm (constAt 1) ∈
    (groupObjects (nerve Two)).obj (op ⦋0⦌) := by
  rw [mem_groupObjects_obj_zero_iff, Equiv.apply_symm_apply]
  exact isGroupObject_constAt_one

/-! ### 2. A groupoid object which is not a group object -/

example : IsGroupoidObject (constAt 0) ∧ ¬ IsGroupObject (constAt 0) := by
  refine ⟨isGroupoidObject_const (vertex 0), fun h ↦ not_isFinal_zero ?_⟩
  rw [← degree_constAt]
  exact h.2

/-! ### 3. Pointed objects -/

example : IsPointedObject (SSet.const (vertex 1) : (Δ[1] : SSet.{0}) ⟶ nerve Two) := by
  rw [IsPointedObject, SSet.comp_const, SSet.yonedaEquiv_const]
  exact isFinal_one

/-- The edge `0 ⟶ 1`, whose source is `0`. -/
private def edgeZeroOne : (Δ[1] : SSet.{0}) ⟶ nerve Two :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (homOfLE (ULift.up_le.2 (by decide) : (ULift.up 0 : Two) ≤ ULift.up 1)))

example : ¬ IsPointedObject edgeZeroOne := by
  have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edgeZeroOne) = vertex 0 :=
    ComposableArrows.ext₀ rfl
  rw [IsPointedObject, h]
  exact not_isFinal_zero

end

end GroupObjectsExamples
