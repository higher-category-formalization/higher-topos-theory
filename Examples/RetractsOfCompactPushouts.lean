module

import HigherToposTheory.Chapter1.RetractsOfCompactPushouts
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type

/-! Adjoin two points to an infinite root with an extra old point. The retract
forgets that old point and identifies the two new ones. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

private def cell : (PEmpty : Type) ⟶ Bool := ↾PEmpty.elim
private def old : (Nat ⊕ Unit : Type) ⟶ (Nat ⊕ Unit) ⊕ Bool := ↾Sum.inl
private def retained : (Nat : Type) ⟶ Nat ⊕ Unit := ↾Sum.inl

private theorem oldPushout :
    IsPushout cell (↾PEmpty.elim) (↾Sum.inr) old := by
  refine IsPushout.of_isColimit' ⟨by ext x; exact x.elim⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inr s.inl) ?_ ?_ ?_)
  · intro s
    rfl
  · intro s
    rfl
  · intro s m hm₁ hm₂
    ext x
    cases x with
    | inl x => exact ConcreteCategory.congr_hom hm₂ x
    | inr x => exact ConcreteCategory.congr_hom hm₁ x

private def oldRetract : Retract (Arrow.mk retained) (Arrow.mk old) where
  i := Arrow.homMk (↾Sum.inl)
    (↾Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr false)) rfl
  r := Arrow.homMk (↾Sum.elim id (fun _ ↦ (0 : Nat)))
    (↾Sum.elim (Sum.inl ∘ Sum.elim id (fun _ ↦ (0 : Nat))) (fun _ ↦ Sum.inr ())) rfl
  retract := by
    apply Arrow.hom_ext
    · rfl
    · apply ConcreteCategory.hom_ext
      intro x
      cases x <;> rfl

example : ∃ (U V : Type) (f : U ⟶ V) (a : U ⟶ Nat) (b : V ⟶ Nat ⊕ Unit),
    Finite U ∧ Finite V ∧ IsPushout f a b retained ∧
    weakSaturation.{0} (MorphismProperty.single cell) f ∧
    ∃ v : V, b v = Sum.inr () := by
  let : IsCardinalPresentable PEmpty Cardinal.aleph0 :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable
  let : IsCardinalPresentable Bool Cardinal.aleph0 :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable
  have access := isCardinalFilteredGenerator_isCardinalPresentable (Type 0) Cardinal.aleph0
  obtain ⟨U, V, f, a, b, hU, hV, sq, hs⟩ :=
    exists_compact_pushout_of_retract (κ := Cardinal.aleph0) oldPushout oldRetract
      (access.exists_colimitsOfShape Nat)
  refine ⟨U, V, f, a, b, ?_, ?_, sq, hs, ?_⟩
  · exact (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 hU)
  · exact (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 hV)
  · rcases Types.eq_or_eq_of_isPushout sq (Sum.inr ()) with h | h
    · exact h
    · obtain ⟨n, hn⟩ := h
      change Sum.inl n = Sum.inr () at hn
      cases hn
