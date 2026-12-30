module

import HigherToposTheory.Chapter4.StructuredArrowPullback
import Mathlib.CategoryTheory.Category.Preorder

/-! The successor diagram in the ordered category of natural numbers lifts through the
comma category. Its two projections recover the index and the arrows out of zero. -/

open CategoryTheory Limits HigherToposTheory

namespace Examples.StructuredArrowPullback

private def successor : ℕ ⥤ ℕ :=
  (show Monotone Nat.succ from fun _ _ h ↦ Nat.succ_le_succ h).functor

private def underZero : ℕ ⥤ Under (0 : ℕ) where
  obj n := Under.mk (homOfLE (Nat.zero_le n.succ))
  map {_ _} f := Under.homMk (successor.map f)

example : ∃! l : Cat.of ℕ ⟶ Cat.of (StructuredArrow (0 : ℕ) successor),
    l ≫ (StructuredArrow.proj 0 successor).toCatHom = (𝟭 ℕ).toCatHom ∧
    l ≫ (StructuredArrow.toUnder 0 successor).toCatHom = underZero.toCatHom := by
  let h := isPullback_structuredArrow_toUnder successor 0
  have w : (𝟭 ℕ).toCatHom ≫ successor.toCatHom =
      underZero.toCatHom ≫ (Under.forget (0 : ℕ)).toCatHom := rfl
  exact ⟨h.lift _ _ w, ⟨h.lift_fst _ _ w, h.lift_snd _ _ w⟩,
    fun l hl ↦ h.hom_ext (hl.1.trans (h.lift_fst _ _ w).symm)
      (hl.2.trans (h.lift_snd _ _ w).symm)⟩

end Examples.StructuredArrowPullback
