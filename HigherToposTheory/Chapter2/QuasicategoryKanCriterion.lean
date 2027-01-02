module

public import HigherToposTheory.Chapter2.FirstOuterHornEquivalences
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Kan complexes and groupoid homotopy categories

HTT Proposition 1.2.5.1 (April 9, 2017, printed p. 35, PDF p. 53)
gives four equivalent conditions for a simplicial set. The two one-sided
horn tests imply the groupoid condition by the earlier Book results.
The Kan criterion itself uses inverse structures on actual edges and the
comparison of the homotopy category with edge homotopy classes.

Keima Akasaka's [companion criterion](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/HomotopyGroupoidCriterion.lean)
proves these results for the same homotopy category and terminal maps.
The Book's one-sided fibration predicates are equivalent to the shared
morphism properties.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A simplicial set is Kan exactly when it is a quasicategory with groupoid homotopy category. -/
theorem kanComplex_iff_quasicategory_and_homotopyGroupoid (X : SSet.{u}) :
    X.KanComplex ↔ X.Quasicategory ∧ IsGroupoid X.HomotopyCategory :=
  LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid X

/-- Filling all left horns is equivalent to filling every horn. -/
theorem leftHornFilling_iff_kanComplex (X : SSet.{u}) :
    (∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ l, Λ[n + 1, i].ι ≫ l = f) ↔ X.KanComplex :=
  ⟨fun h ↦ (kanComplex_iff_quasicategory_and_homotopyGroupoid X).2
    (quasicategory_and_homotopyGroupoid_of_leftHornFilling h),
    fun h n i _ ↦ (kanComplex_iff_hornFilling X).1 h n i⟩

/-- Filling all right horns is equivalent to filling every horn. -/
theorem rightHornFilling_iff_kanComplex (X : SSet.{u}) :
    (∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ l, Λ[n + 1, i].ι ≫ l = f) ↔ X.KanComplex :=
  ⟨fun h ↦ (kanComplex_iff_quasicategory_and_homotopyGroupoid X).2
    (quasicategory_and_homotopyGroupoid_of_rightHornFilling h),
    fun h n i _ ↦ (kanComplex_iff_hornFilling X).1 h n i⟩

/-- The terminal projection of a simplicial set is a left fibration exactly when it is Kan. -/
theorem isLeftFibration_terminal_iff_kanComplex (X : SSet.{u}) :
    IsLeftFibration (terminal.from X) ↔ X.KanComplex :=
  (isLeftFibration_iff_leftFibrations (terminal.from X)).trans
    (LeanFormalizations.Quasicategories.leftFibrations_terminal_iff_kanComplex X)

/-- The terminal projection of a simplicial set is a right fibration exactly when it is Kan. -/
theorem isRightFibration_terminal_iff_kanComplex (X : SSet.{u}) :
    IsRightFibration (terminal.from X) ↔ X.KanComplex :=
  (isRightFibration_iff_rightFibrations (terminal.from X)).trans
    (LeanFormalizations.Quasicategories.rightFibrations_terminal_iff_kanComplex X)

end HigherToposTheory
