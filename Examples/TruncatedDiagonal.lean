module

import HigherToposTheory.Chapter5.TruncatedDiagonal
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-! Concrete instances and a non-instance of HTT Lemma 5.5.6.17. -/

open CategoryTheory HigherToposTheory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace TruncatedDiagonalExamples

private abbrev discrete (A : Type) : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj A

private theorem not_neg_one_truncated_bool : ¬ IsHomotopyTruncated (-1) (discrete Bool) := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |discrete Bool|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let e := realizationComponentEquiv (discrete Bool)
  let label : π₀ (discrete Bool) → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  have eq := e.injective (h₀.elim (e (π₀.mk false)) (e (π₀.mk true)))
  exact Bool.false_ne_true (congrArg label eq)

-- A discrete Kan complex with two points is `0`-truncated, so at `k = 0` the
-- diagonal into the functor complex out of `∂Δ[2]` has a simplicial homotopy inverse.
example : HasSimplicialHomotopyInverse
    (functorDiagonal (∂Δ[2] : SSet.{0}) (discrete Bool)) := by
  let : (discrete Bool).KanComplex := kanComplex_const Bool
  exact (isHomotopyTruncated_iff_functorDiagonal (k := 0) (by decide)).1
    (isHomotopyTruncated_zero_const Bool)

-- The same complex has two components, so it is not `(-1)`-truncated, and the
-- diagonal into its square `X^{∂Δ[1]}` has no simplicial homotopy inverse.
example : ¬ HasSimplicialHomotopyInverse
    (functorDiagonal (∂Δ[1] : SSet.{0}) (discrete Bool)) := by
  let : (discrete Bool).KanComplex := kanComplex_const Bool
  exact fun h ↦ not_neg_one_truncated_bool
    ((isHomotopyTruncated_iff_functorDiagonal (k := -1) (by decide)).2 h)

-- The empty Kan complex is `(-1)`-truncated, so at `k = -1` its diagonal into
-- the square `X^{∂Δ[1]}` has a simplicial homotopy inverse.
example : HasSimplicialHomotopyInverse
    (functorDiagonal (∂Δ[1] : SSet.{0}) (discrete Empty)) := by
  let : (discrete Empty).KanComplex := kanComplex_const Empty
  let : IsEmpty ((discrete Empty) _⦋0⦌) := ⟨Empty.elim⟩
  exact (isHomotopyTruncated_sub_two_iff_functorDiagonal 1).1
    (isHomotopyTruncated_of_isEmpty (by norm_num))

-- At `k = -2` the boundary `∂Δ[0]` is empty and the point is contractible.
example : HasSimplicialHomotopyInverse
    (functorDiagonal (∂Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  exact (isHomotopyTruncated_iff_functorDiagonal (k := -2) le_rfl).1
    (isHomotopyTruncated_stdSimplex_zero (-2))

-- Evaluation at the vertex `0` of `∂Δ[2]`, the form in which the printed proof
-- concludes, is a trivial Kan fibration for the discrete two-point complex.
example : (monomorphisms SSet.{0}).rlp (PointwiseIsomorphisms.evaluation (∂Δ[2] : SSet.{0})
    (discrete Bool) ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [boundary_obj_eq_univ 0 2]
      trivial⟩) := by
  let : (discrete Bool).KanComplex := kanComplex_const Bool
  refine (isHomotopyTruncated_sub_two_iff_rlp_monomorphisms_evaluation _).1 ?_
  simpa using isHomotopyTruncated_zero_const Bool

end TruncatedDiagonalExamples
