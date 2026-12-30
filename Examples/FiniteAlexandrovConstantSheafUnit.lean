module

import HigherToposTheory.Chapter7.FiniteAlexandrovConstantSheafUnit

/-!
# Examples for the unit of the constant sheaf on finite Alexandrov spaces (HTT Remark 7.1.0.2)

Concrete witnesses for `HigherToposTheory.Chapter7.FiniteAlexandrovConstantSheafUnit`:
* the constant sheaf functor on the four-point crown `P` has a unit transformation, so the
  canonical bijections below are not vacuous;
* for every such unit, the canonical bijection `π₀ Γ(P; Δ N(B C₂)) ≃ Bool` separates the
  components of the untwisted and the twisted local systems;
* a component has monodromy `true` exactly when the unit and the restriction legs send it to the
  class of the twisted normal form `norm true`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.AlexandrovCrown
open HigherToposTheory.FiniteAlexandrovSheafShape
open HigherToposTheory.FiniteAlexandrovConstantSheafUnit

-- The constant sheaf functor on the crown has a unit transformation.
example : ∃ η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{1} P))
    (sheafGlobalSections (ULift.{1} P) spaces.{0}), η.IsUnit :=
  (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (constantSheafFunctor_isLeftAdjoint _)

-- For some (in fact every) unit, the canonical bijection sends the components with monodromy
-- `false` and `true` to different components.
example : ∃ η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{1} P))
      (sheafGlobalSections (ULift.{1} P) spaces.{0}), ∃ hη : η.IsUnit,
    (crownComponentsEquiv η hη).symm false ≠ (crownComponentsEquiv η hη).symm true := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (constantSheafFunctor_isLeftAdjoint (ULift.{1} P))
  exact ⟨η, hη, crownComponentsEquiv_symm_false_ne_true η hη⟩

-- A component has monodromy `true` exactly when the unit and the restriction legs send it to the
-- class of the twisted normal form `norm true`.
example (η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{1} P))
      (sheafGlobalSections (ULift.{1} P) spaces.{0})) (hη : η.IsUnit)
    (x : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    crownComponentsEquiv η hη x = true ↔
      crownClassesEquiv η hη x = simplicialMapClass (nerveMap (norm true)) := by
  rw [crownComponentsEquiv_apply, ← crownMapClassesEquiv_symm]
  exact (Equiv.eq_symm_apply crownMapClassesEquiv).symm
