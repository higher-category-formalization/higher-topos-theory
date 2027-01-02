module

import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.SingularKanComplex

/-!
# Literal values in the horn-filling criteria

The empty simplicial set cannot satisfy the all-degree formula.
On the singular simplicial set of the real line, positive-dimensional
horn fill preserves the actual retained endpoint, even when the supplied
endpoint moves from 0 to 1.
-/

open CategoryTheory Opposite Convexity HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.KanHornFillingValues

noncomputable section

private def empty : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty

theorem emptyCannotFillAll :
    ¬ ∀ (n : ℕ) (i : Fin (n + 1)) (f : (Λ[n, i] : SSet.{0}) ⟶ empty),
      ∃ g : Δ[n] ⟶ empty, Λ[n, i].ι ≫ g = f := by
  intro h
  obtain ⟨x⟩ := ((kanComplex_and_vertex_iff_all_hornFilling empty).2 h).2
  exact x.elim

private abbrev T : TopCat.{0} := TopCat.of ℝ
private abbrev X : SSet.{0} := TopCat.toSSet.obj T

private def vertex (a : ℝ) : X _⦋0⦌ :=
  (T.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ a)

private def faceMap (a : ℝ) : (Λ[1, 0] : SSet.{0}) ⟶ X :=
  SSet.const (vertex a)

private def retained : (Λ[1, 0] : SSet.{0}) _⦋0⦌ :=
  SSet.horn.face (0 : Fin 2) 1 (by decide)

private def value (g : Δ[1] ⟶ X) : ℝ :=
  T.toSSetObjEquiv (op ⦋0⦌) (g.app (op ⦋0⦌) (Λ[1, 0].ι.app _ retained))
    (StdSimplex.single 0)

theorem actualRetainedVertex (a : ℝ) :
    ∃ g : Δ[1] ⟶ X, (Λ[1, 0].ι ≫ g = faceMap a) ∧ value g = a := by
  have hall := (kanComplex_and_vertex_iff_all_hornFilling X).1
    ⟨singularSet_kanComplex T, ⟨vertex a⟩⟩
  obtain ⟨g, hg⟩ := hall 1 0 (faceMap a)
  refine ⟨g, hg, ?_⟩
  have h := congrArg (fun k : (Λ[1, 0] : SSet.{0}) ⟶ X ↦
    k.app (op ⦋0⦌) retained) hg
  have hv : g.app (op ⦋0⦌) (Λ[1, 0].ι.app _ retained) = vertex a := by
    change _ = (faceMap a).app (op ⦋0⦌) retained at h
    simpa [faceMap, SSet.const, SimplexCategory.const_eq_id] using h
  unfold value
  rw [hv]
  simp [vertex]

/-- Moving the prescribed retained vertex changes the actual filler. -/
theorem distinctRetainedLabels :
    ∃ g h : Δ[1] ⟶ X, (Λ[1, 0].ι ≫ g = faceMap 0) ∧
      (Λ[1, 0].ι ≫ h = faceMap 1) ∧ g ≠ h := by
  obtain ⟨g, hg, hv⟩ := actualRetainedVertex 0
  obtain ⟨h, hh, hw⟩ := actualRetainedVertex 1
  refine ⟨g, h, hg, hh, ?_⟩
  intro e
  subst h
  exact zero_ne_one (hv.symm.trans hw)

end
end HigherToposTheory.Examples.KanHornFillingValues
