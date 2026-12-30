module

import HigherToposTheory.Chapter5.IndNCategories

/-!
# Ind-objects of a partially ordered set

The nerve of a partially ordered set `A` is a `0`-category. So an Ind-object of it takes values in
spaces that are empty or contractible, and it is determined by a downward closed subset of `A`.
Accordingly the Ind-objects form, up to equivalence, again a partially ordered set. The set of
natural numbers shows that this set can be larger than `A`: its Ind-objects are its elements and
one more object, the union of all of them.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.IndNCategories

variable (A : Type u) [PartialOrder A]

/-- The values of an Ind-object of a partially ordered set are empty or contractible. -/
theorem isTruncatedObject_value_nerve_partialOrder {κ : Cardinal.{v}}
    {F : (printedPresheaves (nerve A)) _⦋0⦌} (hF : IsIndObject (nerve A) κ F)
    (a : (nerve A) _⦋0⦌) :
    IsTruncatedObject (-1)
      ((evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌) F) :=
  hF.isTruncatedObject_value_of_nCategory (n := 0) (by norm_num)
    ⟨nerve A, 𝟙 _, isNCategory_zero_nerve A, SimplicialMap.IsCategoricalEquivalence.id _⟩ a

/-- The Ind-objects of a partially ordered set form a partially ordered set. -/
theorem exists_partialOrder_nerve_equivalence_indObjects (κ : Cardinal.{v}) :
    ∃ (B : Type (u + 1)) (_ : PartialOrder B) (f : nerve B ⟶ (indObjects (nerve A) κ : SSet)),
      SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨D, f, hD, hf⟩ := exists_isNCategory_isCategoricalEquivalence_indObjects
    (C := nerve A) (n := 0) (by norm_num)
    ⟨nerve A, 𝟙 _, isNCategory_zero_nerve A, SimplicialMap.IsCategoricalEquivalence.id _⟩ κ
  obtain ⟨B, _, ⟨e⟩⟩ := hD.exists_iso_nerve_partialOrder
  exact ⟨B, inferInstance, e.inv ≫ f, (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp hf⟩

end HigherToposTheoryExamples.IndNCategories
