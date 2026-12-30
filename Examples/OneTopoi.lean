module

import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter6.OneTopoi
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Examples for HTT Remark 6.4.1.3

1. For a group `G`, the nerve of the category of `G`-sets is a `1`-topos.
2. Let `P` be a partially ordered set with two comparable elements `a < b`. The nerve of `P` is not
   a `1`-topos, because the morphism `a ⟶ b` is a monomorphism and an epimorphism, but not an
   isomorphism. If `P` is a small locale, such as `{false < true}`, then its nerve is a `0`-topos.
3. The homotopy category of the ∞-category of presheaves of sets on a small ∞-category is an
   ordinary topos.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet

universe u v w z

namespace HigherToposTheoryExamples.OneTopoi

noncomputable section

/-- `G`-sets as presheaves on a small category. -/
private def groupSetsEquivalence (G : Type u) [Group G] :
    ((AsSmall.{u} (SingleObj G))ᵒᵖᵒᵖ ⥤ Type u) ≌ (SingleObj G ⥤ Type u) :=
  ((opOpEquivalence _).trans AsSmall.equiv.symm).congrLeft

/-- The nerve of the category of `G`-sets is a `1`-topos. -/
theorem isNTopos_one_groupSets (G : Type u) [Group G] :
    IsNTopos.{u, u + 1} 1 (nerve (AsSmall.{u + 1} (SingleObj G ⥤ Type u))) :=
  isNTopos_one_nerve_asSmall_iff.{u, u + 1, u, u + 1}.2
    (isOrdinaryTopos_iff_isLeftExactPresheafLocalization.2
      ⟨(AsSmall.{u} (SingleObj G))ᵒᵖ, inferInstance, (groupSetsEquivalence G).functor,
        (groupSetsEquivalence G).inverse, ⟨(groupSetsEquivalence G).toAdjunction⟩,
        inferInstance, inferInstance, inferInstance⟩)

/-- The nerve of a partially ordered set with elements `a < b` is not a `1`-topos. -/
theorem not_isNTopos_one_nerve_of_lt {P : Type w} [PartialOrder P] {a b : P} (h : a < b) :
    ¬ IsNTopos.{u, max w z} 1 (nerve (AsSmall.{max (u + 1) z} P)) := by
  intro hP
  have := balanced_of_giraud
    (isOrdinaryTopos_iff_satisfiesGiraudAxioms.1 (isNTopos_one_nerve_asSmall_iff.{u, w, w, z}.1 hP))
  let f : a ⟶ b := homOfLE h.le
  have : Mono f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have : IsIso f := isIso_of_mono_of_epi f
  exact h.not_ge (leOfHom (inv f))

/-- The nerve of `{false < true}` is a `0`-topos and not a `1`-topos. -/
theorem isNTopos_zero_and_not_isNTopos_one_bool :
    IsNTopos.{0, 1} 0 (nerve (AsSmall.{1} Bool)) ∧ ¬ IsNTopos.{0, 1} 1 (nerve (AsSmall.{1} Bool)) :=
  ⟨isNTopos_zero_iff_isLiteralZeroTopos.2 (isLiteralZeroTopos_iff_exists_locale.2
    ⟨Bool, inferInstance, Order.Frame.isLocale _, (nerveAsSmallIso.{0, 0, 1} Bool).inv,
      categoricalEquivalences.of_isIso _⟩),
    not_isNTopos_one_nerve_of_lt.{0, 0, 1} (a := false) (b := true) (by decide)⟩

/-- The homotopy category of the presheaves of sets on a small ∞-category is an ordinary topos. -/
example (C : SSet.{u}) [C.Quasicategory] :
    IsOrdinaryTopos.{u}
      (truncatedObjects 0 (PresheafAmbient.presheaves.{u, v} C)).toSSet.HomotopyCategory :=
  IsNTopos.isOrdinaryTopos_homotopyCategory.{u, v} (isNTopos_truncatedPresheaves C 1)

end

end HigherToposTheoryExamples.OneTopoi
