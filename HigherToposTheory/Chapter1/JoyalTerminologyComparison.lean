module

public import HigherToposTheory.Chapter1.JoyalTerminology
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
/-! # The separation from the Book's actual weak categorical-equivalence test -/
public section
open CategoryTheory SSet HigherToposTheory.JoyalTerminology
open scoped Simplicial
universe u
namespace HigherToposTheory.JoyalTerminology

theorem weak_of_strong {A B : SSet.{u}} {f : A ⟶ B} (hf : strong f) : categoricalEquivalences f :=
  fun Q _ ↦ (strong_iff_all f).mp hf Q

theorem strong_iff_weak_on_quasicategories {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    (f : A ⟶ B) : strong f ↔ categoricalEquivalences f := by
  constructor
  · exact weak_of_strong
  · intro h
    exact strong_of_two_tests ((test_iff f A).mpr (h A)).surjective ((test_iff f B).mpr (h B)).injective

/-- A genuine weak equivalence which is not a strong categorical equivalence, in every inner dimension. -/
theorem weak_not_strong_inner {n : ℕ} (i : Fin (n + 1)) (h₀ : 0 < i) (hₙ : i < Fin.last n) :
    categoricalEquivalences (horn.{u} n i).ι ∧ ¬ strong (horn.{u} n i).ι :=
  ⟨innerAnodyneExtensions.categoricalEquivalence (innerAnodyneExtensions.horn_ι h₀ hₙ),
   horn_not_strong n i⟩

end HigherToposTheory.JoyalTerminology
