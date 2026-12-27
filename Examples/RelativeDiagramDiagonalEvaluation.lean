module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-! The moving identity edge over the walking arrow evaluates to that very edge
through the diagonal of its actual relative diagram cores. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    let p : A ⟶ A := 𝟙 A
    let hp := isCartesianFibration_of_isIso p
    ∃ x : (relativeDiagramCore p A) _⦋1⦌,
      (relativeDiagramCoreDiagonalEvaluation hp).app (op ⦋1⦌) x =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  intro A p hp
  let t : A ⟶ leftFibrationCotensor p A := pullback.lift (curry (snd A A)) (𝟙 A) (by
    rw [show (ihom A).map p = 𝟙 _ from CategoryTheory.Functor.map_id (ihom A) A, Category.comp_id, Category.id_comp])
  have ht : t ≫ leftFibrationCotensorProjection p A = 𝟙 A := pullback.lift_snd _ _ _
  let a := SSet.yonedaEquiv t
  have ha : a ∈ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p A)).obj (op ⦋1⦌) := by
    apply (mem_cartesianEdgeSubcomplex_iff a).2
    intro j
    exact (isCartesianEdge_relativeDiagrams_iff hp A _).2 fun _ ↦ isCartesianEdge_of_isIso p _
  let x : (relativeDiagramCore p A) _⦋1⦌ := ⟨a, ha⟩
  refine ⟨x, ?_⟩
  have h : (relativeDiagramCoreBase p A).app (op ⦋1⦌) x = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    change SSet.yonedaEquiv (t ≫ leftFibrationCotensorProjection p A) = _
    rw [ht]
    rfl
  simpa only [p, Category.comp_id] using (relativeDiagramCoreDiagonalEvaluation_comp_app hp ⦋1⦌ x).trans h
