module

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Category.Preorder

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.DerivedProperBaseChange

abbrev Tails : ℕ ⥤ AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of ({k : ℕ // n ≤ k} → ℤ)
  map f := AddCommGrpCat.ofHom {
    toFun a k := a ⟨k, (leOfHom f).trans k.property⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def eventuallyZero : AddSubgroup (ℕ → ℤ) where
  carrier := {a | ∃ N, ∀ k ≥ N, a k = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk => by
      change a k + b k = 0
      rw [hn k ((le_max_left _ _).trans hk), hm k ((le_max_right _ _).trans hk), add_zero]⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, fun k hk => by change -a k = 0; rw [hn k hk, neg_zero]⟩

noncomputable def toTailColimit : (ℕ → ℤ) →+ (colimit Tails : AddCommGrpCat) :=
  (colimit.ι Tails 0).hom.comp {
    toFun a k := a k
    map_zero' := rfl
    map_add' _ _ := rfl }

theorem toTailColimit_surjective : Function.Surjective toTailColimit := by
  classical
  intro x
  obtain ⟨n, a, rfl⟩ := Concrete.colimit_exists_rep Tails x
  let extend : ℕ → ℤ := fun k => if h : n ≤ k then a ⟨k, h⟩ else 0
  refine ⟨extend, ?_⟩
  change colimit.ι Tails 0 (fun k => extend k) = colimit.ι Tails n a
  refine (colimit_eq_iff Tails).mpr ⟨n, homOfLE (Nat.zero_le n), 𝟙 n, ?_⟩
  funext k
  change extend k = a k
  simp [extend, k.property]

theorem toTailColimit_ker : eventuallyZero = toTailColimit.ker := by
  ext a
  let a0 : Tails.obj 0 := fun k => a k
  have zero_at_start : colimit.ι Tails 0 (0 : Tails.obj 0) = 0 := by simp
  change (∃ N, ∀ k ≥ N, a k = 0) ↔ colimit.ι Tails 0 a0 = 0
  rw [← zero_at_start]
  refine Iff.trans ?_ (colimit_eq_iff Tails (xi := a0) (xj := 0)).symm
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, homOfLE (Nat.zero_le n), homOfLE (Nat.zero_le n), ?_⟩
    funext k
    exact hn k k.property
  · rintro ⟨n, f, g, h⟩
    exact ⟨n, fun k hk => congrFun h ⟨k, hk⟩⟩

noncomputable def tailColimitQuotient : ((ℕ → ℤ) ⧸ eventuallyZero) ≃+ (colimit Tails : AddCommGrpCat) :=
  QuotientAddGroup.liftEquiv eventuallyZero toTailColimit_surjective toTailColimit_ker

theorem allOnes_survives : toTailColimit (fun _ => 1) ≠ 0 := by
  intro h
  have hk : (fun _ => (1 : ℤ)) ∈ toTailColimit.ker := h
  rw [← toTailColimit_ker] at hk
  obtain ⟨n, hn⟩ := hk
  exact one_ne_zero (hn n le_rfl)

end HigherToposTheory.DerivedProperBaseChange
