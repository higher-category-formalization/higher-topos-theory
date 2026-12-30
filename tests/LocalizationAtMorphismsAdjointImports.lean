module

import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint

/-!
Narrow-import check for the last clause of HTT Warning 5.2.7.3. This file is itself a module, so it
sees only what `HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint` exports publicly.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.isFullyFaithful_right_iff_areHomotopic_id,
    ``IsQuasicategoryLeftAdjoint.isFullyFaithful_right_of_precomposition,
    ``IsQuasicategoryLeftAdjoint.isFullyFaithful_right_iff_precomposition,
    ``isLocalizationFunctor_iff_exists_rightAdjoint_and_precomposition,
    ``IsLocalizationAt.isFullyFaithful_rightAdjoint,
    ``IsLocalizationAt.exists_comparison,
    ``IsLocalizationAt.isLocalizationFunctor_of_isLocalizationAt]

-- The definitions unfold downstream: a right adjoint of a localization at `S` is the witness that
-- Definition 5.2.7.2 asks for.
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {f : C ⟶ D} {g : D ⟶ C} (hf : IsLocalizationAt S f)
    (h : IsQuasicategoryLeftAdjoint f g) : SimplicialMap.IsFullyFaithful g ∧
      IsLocalizationFunctor f :=
  ⟨hf.isFullyFaithful_rightAdjoint h, hf.isLocalizationFunctor_iff_exists_rightAdjoint.2 ⟨g, h⟩⟩
