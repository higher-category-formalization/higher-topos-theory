module

import HigherToposTheory.Chapter1.CellTreeOrderThinning
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! A discrete thinning of a two-element chain in types. -/

open CategoryTheory Limits HigherToposTheory.CellTree

namespace CellTreeOrderThinningExample

private inductive Thin where
  | first
  | last
  deriving DecidableEq

private instance : PartialOrder Thin where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

private def indexEquiv : Thin ≃ Bool where
  toFun
    | .first => false
    | .last => true
  invFun b := if b then .last else .first
  left_inv r := by cases r <;> rfl
  right_inv b := by cases b <;> rfl

private theorem indexMonotone : Monotone indexEquiv := fun _ _ h ↦ by
  cases h
  exact le_rfl

private def original : Bool ⥤ Type := (Functor.const Bool).obj PUnit

private def point : Thin → Type
  | .first => PUnit
  | .last => PEmpty

private def refined : Thin ⥤ Type where
  obj := point
  map f := eqToHom (congrArg point (leOfHom f))
  map_id _ := by simp
  map_comp f g := by rw [eqToHom_trans]

private def comparison : refined ⟶ indexMonotone.functor ⋙ original where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem emptyPredecessors (r : Thin) : IsEmpty (Set.Iio r) := by
  refine ⟨fun b ↦ ?_⟩
  have h : b.val ≤ r := b.property.le
  change b.val = r at h
  exact b.property.ne h

private theorem emptyColimit {J : Type} [Category J] [IsEmpty J] (F : J ⥤ Type) :
    IsEmpty (colimit F) := by
  let c : Cocone F :=
    { pt := PEmpty
      ι := { app j := isEmptyElim j, naturality j _ _ := (IsEmpty.false j).elim } }
  exact ⟨fun x ↦ (colimit.desc F c x).elim⟩

private theorem isIso_between_empty {A B : Type} [IsEmpty A] [IsEmpty B] (f : A ⟶ B) :
    IsIso f :=
  (isIso_iff_bijective f).2
    ⟨fun x _ _ ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩

private theorem isIso_latchingMap_last : IsIso (latchingMap original true) := by
  let z : Set.Iio true := ⟨false, by decide⟩
  let hz : IsTerminal z := IsTerminal.ofUniqueHom (fun b ↦ homOfLE (by
    change b.val ≤ false
    rcases b with ⟨b, hb⟩
    cases b
    · exact le_rfl
    · exact (lt_irrefl true hb).elim)) (fun _ _ ↦ Subsingleton.elim _ _)
  let : IsIso (colimit.ι (restrict original (Set.Iio true)) z) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal z hz
  have hf : colimit.ι (restrict original (Set.Iio true)) z ≫ latchingMap original true =
      𝟙 (original.obj true) :=
    ι_latchingMap original true z
  exact IsIso.of_isIso_fac_left (hh := inferInstanceAs (IsIso (𝟙 (PUnit : Type)))) hf

private theorem latchingPushout (r : Thin) :
    IsPushout (latchingMap refined r)
      (thinningLatchingMap indexEquiv indexMonotone original refined comparison r)
      (comparison.app r) (latchingMap original (indexEquiv r)) := by
  let : IsEmpty (Set.Iio r) := emptyPredecessors r
  let : IsEmpty (colimit (restrict refined (Set.Iio r))) := emptyColimit _
  have sq : CommSq (latchingMap refined r)
      (thinningLatchingMap indexEquiv indexMonotone original refined comparison r)
      (comparison.app r) (latchingMap original (indexEquiv r)) := ⟨by
    apply colimit.hom_ext
    intro j
    exact isEmptyElim j⟩
  cases r with
  | first =>
    let : IsEmpty (Set.Iio false) := ⟨fun b ↦ by simpa using b.property⟩
    let : IsEmpty (colimit (restrict original (Set.Iio false))) := emptyColimit _
    let : IsEmpty (colimit (restrict original (Set.Iio (indexEquiv Thin.first)))) :=
      inferInstanceAs (IsEmpty (colimit (restrict original (Set.Iio false))))
    let : IsIso (thinningLatchingMap indexEquiv indexMonotone original refined comparison
        Thin.first) := isIso_between_empty _
    let : IsIso (comparison.app Thin.first) := by
      change IsIso (𝟙 (PUnit : Type))
      infer_instance
    exact IsPushout.of_vert_isIso sq
  | last =>
    let : IsEmpty (refined.obj Thin.last) := inferInstanceAs (IsEmpty PEmpty)
    let : IsIso (latchingMap refined Thin.last) := isIso_between_empty _
    let : IsIso (latchingMap original (indexEquiv Thin.last)) := isIso_latchingMap_last
    exact IsPushout.of_horiz_isIso sq

/-- The actual map on colimits is an isomorphism, even though the vertex map
from the empty second object of the refinement is not invertible. -/
example :
    IsIso (colimit.desc _ (thinningCocone indexEquiv indexMonotone original refined comparison
      (U := indexEquiv ⁻¹' (Set.univ : Set Bool)) (V := Set.univ) (fun _ _ ↦ Set.mem_univ _))) ∧
    ¬ IsIso (comparison.app Thin.last) := by
  constructor
  · rw [← thinningColimitIso_hom indexEquiv indexMonotone original refined comparison
      latchingPushout (B := Set.univ) (by simp [IsLowerSet])]
    infer_instance
  · intro h
    obtain ⟨a, _⟩ := (isIso_iff_bijective (comparison.app Thin.last)).1 h |>.2 PUnit.unit
    exact PEmpty.elim a

end CellTreeOrderThinningExample
