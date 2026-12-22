module

import HigherToposTheory.Chapter5.LocalizationAtMorphisms

/-!
Narrow-import check for HTT Warning 5.2.7.3. This file is itself a module, so it sees only what
`HigherToposTheory.Chapter5.LocalizationAtMorphisms` exports publicly.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``InvertsMorphisms, ``IsLocalizationAt, ``IsLocalizationFunctor.isLocalizationAt,
    ``isLocalizationAt_of_section, ``isLocalizationAt_nerve_point,
    ``IsLocalizationFunctor.exists_forall_le,
    ``exists_isLocalizationAt_not_isLocalizationFunctor,
    ``localizationPrecomposition_isCategoricalEquivalence_of_section]

-- The definition unfolds downstream: a localization at `S` inverts the members of `S`.
example {C D : SSet.{u}} {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {f : C ⟶ D}
    (h : IsLocalizationAt S f) {x y : C _⦋0⦌} (e : C.Edge x y) (he : S e) :
    IsIso (HomotopyCategory.homMk (e.map f)) :=
  h.1 e he
