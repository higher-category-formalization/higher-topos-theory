import HigherToposTheory.Chapter2.JoyalOriginalModelStructure
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-!
Examples for HTT Remarks 2.2.5.9 and 2.2.5.10.

In every model structure on `SSet.{u}` with Joyal's cofibrations and weak equivalences:

* the standard simplices are fibrant and the inner horn `Λ[2, 1]` is not, by Joyal's theorem
  (`isFibrant_iff_quasicategory_of_joyalClasses`);
* the inner horn inclusion `Λ[2, 1] ⊆ Δ[2]` is a weak equivalence, since it is inner anodyne and
  hence a categorical equivalence in the sense of HTT Definition 1.1.5.14.

The Joyal model structure of HTT Theorem 2.2.5.1 is one such model structure.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet HigherToposTheory
open scoped Simplicial

universe u

namespace JoyalOriginalModelStructureExamples

variable (M : ModelCategory SSet.{u})
  (hC : letI := M; cofibrations SSet.{u} = monomorphisms SSet.{u})
  (hW : letI := M; weakEquivalences SSet.{u} = categoricalEquivalences.{u})
include hC hW

/-- Standard simplices are fibrant and `Λ[2, 1]` is not. -/
theorem isFibrant_stdSimplex_and_not_isFibrant_horn (n : ℕ) :
    letI := M; IsFibrant (Δ[n] : SSet.{u}) ∧ ¬ IsFibrant (Λ[2, 1] : SSet.{u}) := by
  let := M
  exact ⟨(isFibrant_iff_quasicategory_of_joyalClasses M hC hW _).2 (quasicategory_stdSimplex n),
    fun h ↦ not_quasicategory_horn_two_one
      ((isFibrant_iff_quasicategory_of_joyalClasses M hC hW _).1 h)⟩

omit hC in
/-- The inner horn inclusion `Λ[2, 1] ⊆ Δ[2]` is a weak equivalence. -/
theorem weakEquivalence_horn_two_one :
    letI := M; WeakEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) := by
  let := M
  exact (weakEquivalence_iff_isCategoricalEquivalence_of_joyalClasses M hW _).2
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)))

omit hC hW in
/-- The Joyal model structure of HTT Theorem 2.2.5.1 has Joyal's classes. -/
theorem joyalModelCategory_hasJoyalClasses :
    (letI := joyalModelCategory.{u}; cofibrations SSet.{u} = monomorphisms SSet.{u}) ∧
      (letI := joyalModelCategory.{u}; weakEquivalences SSet.{u} = categoricalEquivalences.{u}) :=
  ⟨joyalModelCategory_classes.1, joyalModelCategory_classes.2.1⟩

end JoyalOriginalModelStructureExamples
