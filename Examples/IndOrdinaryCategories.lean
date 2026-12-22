module

import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
# Ind-objects of the partially ordered set of natural numbers

The increasing union of the representable presheaves on `ℕ` is the constant presheaf with one
value. It is an object of `Ind(N(ℕ))` which is not equivalent to a representable presheaf, so
`Ind(N(ℕ))` is larger than `N(ℕ)`. Also `Ind(N(ℕ))` is the nerve of an ordinary category, which
contains `ℕ` as a full subcategory of compact generators.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheoryExamples.IndOrdinaryCategories

open HigherToposTheory

/-- The union of all representable presheaves on `ℕ`. -/
abbrev infinity : ℕᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

private theorem homInfinity_ext {F : ℕᵒᵖ ⥤ Type} (f g : F ⟶ infinity) : f = g := by
  ext
  rfl

/-- The union of all representable presheaves on `ℕ` is an ordinary Ind-object. -/
theorem isIndObject_infinity : Limits.IsIndObject infinity := by
  have hom {X Y : CostructuredArrow yoneda infinity} (h : X.left ≤ Y.left) : Nonempty (X ⟶ Y) :=
    ⟨CostructuredArrow.homMk (homOfLE h) (homInfinity_ext _ _)⟩
  have : IsFilteredOrEmpty (CostructuredArrow yoneda infinity) :=
    { cocone_objs := fun X Y ↦ ⟨CostructuredArrow.mk (Y := max X.left Y.left)
          ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit } : yoneda.obj (max X.left Y.left) ⟶ infinity),
        (hom (le_max_left _ _)).some, (hom (le_max_right _ _)).some, trivial⟩
      cocone_maps := fun X Y f g ↦ ⟨Y, 𝟙 _, by
        rw [CostructuredArrow.hom_ext f g (Subsingleton.elim _ _)]⟩ }
  have : IsFiltered (CostructuredArrow yoneda infinity) :=
    { nonempty := ⟨CostructuredArrow.mk (Y := 0)
        ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit } : yoneda.obj 0 ⟶ infinity)⟩ }
  have : EssentiallySmall.{0} (CostructuredArrow yoneda infinity) :=
    (essentiallySmall_congr
      (Functor.Elements.costructuredArrowYonedaEquivalence infinity)).1 (essentiallySmallSelf _)
  exact (isIndObject_iff _).2 ⟨inferInstance, finallySmall_of_essentiallySmall _⟩

/-- An object of `Ind(N(ℕ))` which is not equivalent to a representable presheaf. -/
theorem exists_isIndObject_not_representable :
    ∃ F : (printedPresheaves (nerve ℕ)) _⦋0⦌, IsIndObject (nerve ℕ) Cardinal.aleph0.{1} F ∧
      ∀ n : ℕ, IsEmpty (HomotopyCategory.mk (printedYonedaVertex (nerveVertex n)) ≅ .mk F) := by
  refine ⟨discretePresheaf infinity, (isIndObject_discretePresheaf_iff _).2 isIndObject_infinity,
    fun n ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨a⟩ := nonempty_presheafπ₀_printedYonedaVertex_iso n
  let b : infinity ≅ yoneda.obj n :=
    (presheafπ₀DiscretePresheafIso infinity).symm ≪≫ (presheafπ₀ ℕ).mapIso e.symm ≪≫ a
  exact Nat.not_succ_le_self n (leOfHom (b.hom.app (op (n + 1)) PUnit.unit))

/-- `Ind(N(ℕ))` is the nerve of a category which has filtered colimits, and in which `ℕ` is a full
subcategory consisting of compact objects. -/
theorem exists_category_indObjects_nerve_nat :
    ∃ (J : Type 1) (_ : SmallCategory J)
      (f : (indObjects (nerve ℕ) Cardinal.aleph0.{1} : SSet) ⟶ nerve J),
      SimplicialMap.IsCategoricalEquivalence f ∧ HasFilteredColimitsOfSize.{0, 0} J ∧
        ∃ F : ℕ ⥤ J, F.Full ∧ F.Faithful ∧ ∀ n, IsFinitelyPresentable.{0} (F.obj n) := by
  obtain ⟨f, hf⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind ℕ
  obtain ⟨F, h₁, h₂, -, h₃, -⟩ :=
    exists_fullyFaithful_compact_generators_of_indObjects_nerve_equivalence f hf
  exact ⟨_, inferInstance, f, hf, hasFilteredColimitsOfSize_of_indObjects_nerve_equivalence f hf,
    F, h₁, h₂, h₃⟩

end HigherToposTheoryExamples.IndOrdinaryCategories
