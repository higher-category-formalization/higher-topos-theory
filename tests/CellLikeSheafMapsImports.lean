module

import HigherToposTheory.Chapter7.ContractibleSpaceShape

/-!
The module on contractible spaces alone gives the criterion for fully faithful inverse images. It is
enough to compare the sections of constant sheaves on the source and target of a proper map whose
fibres have trivial shape.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape,
    ``hasTrivialSheafShape_preimage_of_isFullyFaithful, ``isIso_unit_map_sheafEvaluation,
    ``isIso_shapeMap_of_isFullyFaithful,
    ``hasTrivialSheafShape_iff_isIso_unit, ``isIso_map_sheafPullback_iff_isStalkEquivalence,
    ``isLeftExact_sheafPullback, ``isLeftExact_constantSheafFunctor,
    ``hasTrivialSheafShape_of_contractibleSpace, ``hasTrivialSheafShape_of_convex]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace Y] [ParacompactSpace Y] {p : C(X, Y)} {n : ℕ}

-- If the fibres have trivial shape, then `X` and `Y` have the same shape.
example (hY : HasCoveringDimLE Y n) (hp : IsProperMap p)
    (h : ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) :
    AreHomotopic
      (constantSheafFunctor (ULift.{u + 1} X) ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u})
      (constantSheafFunctor (ULift.{u + 1} Y) ≫ sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}) :=
  areHomotopic_shape_of_isFullyFaithful
    ((isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hY hp).2 h)

-- If moreover `Y` has trivial shape, then so has `X`, and `X` is nonempty.
example (hY : HasCoveringDimLE Y n) (hp : IsProperMap p)
    (h : ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})))
    (h' : HasTrivialSheafShape (ULift.{u + 1} Y)) : Nonempty X :=
  (Homeomorph.ulift.nonempty_congr).1 ((hasTrivialSheafShape_iff_of_isFullyFaithful
    ((isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hY hp).2 h)).2 h').nonempty
