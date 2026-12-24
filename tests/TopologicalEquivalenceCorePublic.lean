module

import HigherToposTheory

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open scoped Topology

noncomputable section

example : List Lean.Name :=
  [``cgSubspaceComparison, ``cgSubspaceHomEquiv, ``cgSubspacePathEquiv,
    ``equivalenceCore, ``equivalenceCoreInclusion, ``equivalenceHomComponents]

private abbrev D := discreteTopologicalCategory (Fin 2)
private abbrev left : D := (0 : Fin 2)
private abbrev right : D := (1 : Fin 2)

private def walkingArrow : homSpace left right := homOfLE (by decide : (0 : Fin 2) ≤ 1)

/-- The moving arrow of the discrete walking arrow is absent from its equivalence core. -/
example : walkingArrow ∉ equivalenceSubset left right := by
  intro h
  have : IsIso (classOf walkingArrow) := h
  let b : (1 : Fin 2) ⟶ 0 := (discreteHomotopyCategoryEquivalence (Fin 2)).inverse.map
    (inv (classOf walkingArrow))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom b)

private abbrev C := unitIntervalMonoid.{0, 0}
private abbrev star : C := PUnit.unit

private def movingPath : Path (ULift.up (1 : unitInterval) : homSpace star star)
    (ULift.up (0 : unitInterval)) where
  toFun t := ULift.up (Set.Icc.convexComb 1 0 t)
  continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb _ _)
  source' := congrArg ULift.up (Set.Icc.convexComb_zero _ _)
  target' := congrArg ULift.up (Set.Icc.convexComb_one _ _)

private theorem one_mem : (ULift.up (1 : unitInterval) : homSpace star star) ∈
    equivalenceSubset star star := by
  have h : (ULift.up (1 : unitInterval) : homSpace star star) = identityPoint star := by
    rw [identityPoint_eq_cgUnderlyingMap]
    rfl
  change IsIso (classOf (x := star) (y := star) (ULift.up (1 : unitInterval)))
  rw [h, classOf_identityPoint]
  infer_instance

private def literalMovingPath : Path
    (⟨ULift.up (1 : unitInterval), one_mem⟩ : equivalenceSubset star star)
    ⟨ULift.up (0 : unitInterval), movingPath.target ▸
      path_mem_equivalenceSubset movingPath one_mem 1⟩ where
  toFun t := ⟨movingPath t, path_mem_equivalenceSubset movingPath one_mem t⟩
  continuous_toFun := movingPath.continuous.codRestrict
    (path_mem_equivalenceSubset movingPath one_mem)
  source' := Subtype.ext movingPath.source
  target' := Subtype.ext movingPath.target

/-- Passing through the refined path space preserves the actual nonconstant path. -/
example :
    let e := cgSubspacePathEquiv _ (equivalenceSubset star star) _ _
    e (e.symm literalMovingPath) = literalMovingPath ∧
      ((e.symm literalMovingPath) 0).val ≠ ((e.symm literalMovingPath) 1).val := by
  dsimp only
  refine ⟨Equiv.apply_symm_apply _ _, ?_⟩
  rw [cgSubspacePathEquiv_symm_apply, cgSubspacePathEquiv_symm_apply,
    literalMovingPath.source, literalMovingPath.target]
  exact fun h ↦ (one_ne_zero : (1 : unitInterval) ≠ 0) (congrArg ULift.down h)

/-- The original inclusion is the identity on the retained object. -/
example : (equivalenceCoreInclusion C).obj star = star := rfl
