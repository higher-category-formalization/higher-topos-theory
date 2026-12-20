module

import HigherToposTheory

/-! Root import regression for the adjunction criterion and the actual point slice. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

example : ¬ ∃ G : (Δ[1] : SSet.{0}) ⟶ Δ[0],
    IsQuasicategoryLeftAdjoint (stdSimplex.δ (0 : Fin 2)) G := by
  intro h
  let F : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let d : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hrep : IsRepresentableRightFibration (simplicialOvercategoryProjection d) := by
    rw [show d = SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.δ_one_eq_const]
    exact isRepresentableRightFibration_pointOvercategory _
  obtain ⟨_, z, _⟩ := (exists_rightAdjoint_iff_pullback_preservesRepresentability F).1 h
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection d) F) hrep
  exact (isEmpty_simplicialOvercategoryFiber_stdSimplex d F (by decide)).false z

example : List Lean.Name :=
  [``IntervalCorrespondence.rawCommaHomEquiv,
    ``IntervalCorrespondence.rawCommaTriangle_naturality,
    ``IntervalCorrespondence.rawCommaToMixed_face,
    ``IntervalCorrespondence.rawCommaToRight_face,
    ``IntervalCorrespondence.trivialKanFibrations_rawCommaToMixed,
    ``IntervalCorrespondence.trivialKanFibrations_rawCommaToRight,
    ``IntervalCorrespondence.exists_cartesianLift_iff_rightComma_representable,
    ``exists_rightAdjoint_iff_pullback_preservesRepresentability]
