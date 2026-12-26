module

import HigherToposTheory

open CategoryTheory SSet HigherToposTheory HigherToposTheory.JoyalTerminology

universe u

-- Verify every declaration recorded in docs/ledger.csv row 1.1.5.15 resolves via the Book root.
example : List Lean.Name :=
  [ ``SameClass
  , ``strong
  , ``strong_iff_all
  , ``horn_not_right_inverse
  , ``horn_not_strong
  , ``weak_of_strong
  , ``strong_iff_weak_on_quasicategories
  , ``weak_not_strong_inner
  , ``strongMorphismProperty
  , ``strong_id
  , ``strong_comp
  , ``strong_of_postcomp
  , ``strong_of_precomp
  , ``strong_of_retract
  , ``isCategoricalEquivalence_iff_isEquivalence_hoFunctor_pre
  , ``isCategoricalEquivalence_of_strong
  , ``joyalWeakEquivalence_of_strong
  , ``strong_iff_isCategoricalEquivalence_of_quasicategories
  , ``strong_iff_joyalWeakEquivalence_of_quasicategories
  , ``horn_not_left_inverse
  , ``not_surjective_restrict_horn
  , ``isCategoricalEquivalence_and_not_strong_innerHorn
  , ``isCategoricalEquivalence_and_bothSidesObstruction_innerHorn
  , ``exists_isCategoricalEquivalence_not_strong
  , ``exists_strong_not_isIso
  , ``joyal_strong_vs_categoricalEquivalence
  ]

-- Symbolic-universe downstream usability checks through the Book root.
example {A B : SSet.{u}} {f : A ⟶ B} (hf : strong f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  isCategoricalEquivalence_of_strong hf

example {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    strong f ↔ SimplicialMap.IsCategoricalEquivalence f :=
  strong_iff_isCategoricalEquivalence_of_quasicategories f

example : ∃ (A B : SSet.{u}) (f : A ⟶ B),
    SimplicialMap.IsCategoricalEquivalence f ∧ ¬ strong f :=
  exists_isCategoricalEquivalence_not_strong
