module

public import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
public import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Examples for HTT Remark A.1.1.3

* The nerve of the category of sets is `κ`-accessible for every small regular cardinal `κ` and has
  small colimits. Its `κ`-compact objects are the sets with fewer than `κ` elements.
* The nerve of the category of presheaves of sets on a small category is presentable.
* A small partially ordered set, as a category, is presentable if and only if every subset has a
  least upper bound. This is a statement on ordinary categories, obtained by comparison with HTT
  Remark 5.5.2.5. So `Set ℕ` is a presentable category and `ℕ` is not.
* The nerve of the category of finite sets does not have small colimits, so it is not presentable:
  a coproduct of countably many points would have infinitely many maps to a set with two elements.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PresentableOrdinaryCategories

/-- The ∞-category `N(Set)` is `κ`-accessible with small colimits, for every regular `κ`. -/
theorem isIndKappaAccessible_and_admitsSmallColimits_nerve_sets (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    IsIndKappaAccessible.{u} (nerve (Type u)) κ ∧ AdmitsSmallColimits.{u, u + 1} (nerve (Type u)) :=
  isIndKappaAccessible_and_admitsSmallColimits_nerve_largeCategory_iff.2 inferInstance

/-- The `κ`-compact objects of `N(Set)` are the sets with fewer than `κ` elements. -/
theorem isKappaCompactObject_nerve_sets_iff (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : Type u) :
    IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex X) ↔ HasCardinalLT X κ :=
  (isKappaCompactObject_nerveVertex_largeCategory_iff X).trans
    ((and_iff_right (inferInstance : HasCardinalFilteredColimits.{u} (Type u) κ)).trans
      (Types.isCardinalPresentable_iff κ))

/-- The set of natural numbers is `ℵ₁`-compact and not compact in `N(Set)`. -/
theorem isKappaCompactObject_nat :
    IsKappaCompactObject.{1, 0, 0} (Order.succ Cardinal.aleph0) (nerveVertex ℕ) ∧
      ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 (nerveVertex ℕ) := by
  have : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
  have : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  rw [isKappaCompactObject_nerve_sets_iff, isKappaCompactObject_nerve_sets_iff,
    hasCardinalLT_iff_cardinal_mk_lt, hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
  exact ⟨Order.lt_succ _, lt_irrefl _⟩

/-- Presheaves of sets on a small category have a presentable nerve. -/
theorem isIndAccessible_and_admitsSmallColimits_nerve_presheaves (C : Type u) [SmallCategory C] :
    IsIndAccessible.{u} (nerve (Cᵒᵖ ⥤ Type u)) ∧
      AdmitsSmallColimits.{u, u + 1} (nerve (Cᵒᵖ ⥤ Type u)) :=
  (isIndAccessible_and_admitsSmallColimits_nerve_largeCategory_iff_isOrdinaryPresentable _).2
    ((isOrdinaryPresentable_iff_isLocallyPresentable _).2 inferInstance)

/-- A small partially ordered set is a presentable category if and only if every subset has a least
upper bound. -/
theorem isOrdinaryPresentable_poset_iff (A : Type u) [PartialOrder A] :
    IsOrdinaryPresentable.{u} (ULift.{u + 1} A) ↔ ∀ s : Set A, ∃ a, IsLUB s a :=
  (isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable _).symm.trans
    (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB A)

/-- The subsets of `ℕ` form a presentable category. -/
theorem isOrdinaryPresentable_set_nat : IsOrdinaryPresentable.{0} (ULift.{1} (Set ℕ)) :=
  (isOrdinaryPresentable_poset_iff _).2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- The natural numbers with their order do not form a presentable category: they are unbounded. -/
theorem not_isOrdinaryPresentable_nat : ¬ IsOrdinaryPresentable.{0} (ULift.{1} ℕ) := fun h ↦ by
  obtain ⟨n, hn⟩ := (isOrdinaryPresentable_poset_iff ℕ).1 h Set.univ
  exact (Nat.lt_succ_self n).not_ge (hn.1 (Set.mem_univ _))

/-- The nerve of the category of finite sets does not have small colimits. -/
theorem not_admitsSmallColimits_nerve_fintypeCat :
    ¬ AdmitsSmallColimits.{0, 1} (nerve FintypeCat.{0}) := fun h ↦ by
  have := admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize.1 h
  let F : ℕ → FintypeCat.{0} := fun _ ↦ FintypeCat.of PUnit
  let e : (ℕ → Bool) → (∐ F ⟶ FintypeCat.of Bool) := fun f ↦
    Sigma.desc fun n ↦ FintypeCat.homMk fun _ ↦ f n
  have he : Function.Injective e := fun f g hfg ↦ funext fun n ↦ by
    have hn : Sigma.ι F n ≫ e f = Sigma.ι F n ≫ e g := congrArg _ hfg
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc] at hn
    exact ConcreteCategory.congr_hom hn PUnit.unit
  have : Finite (∐ F ⟶ FintypeCat.of Bool) :=
    Finite.of_injective (fun f x ↦ f x) fun _ _ h ↦ ConcreteCategory.hom_ext _ _ (congrFun h)
  have : Finite (ℕ → Bool) := .of_injective e he
  exact not_finite (ℕ → Bool)

end HigherToposTheory.Examples.PresentableOrdinaryCategories
