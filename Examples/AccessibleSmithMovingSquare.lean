module

import all HigherToposTheory.Chapter1.AccessibleSmithRecognition
import HigherToposTheory.Chapter1.PresentableArrowCategories
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Type

/-! The selected solution set must factor the given square, including its moving top edge. -/

open CategoryTheory MorphismProperty HomotopicalAlgebra HigherToposTheory

namespace AccessibleSmithMovingSquare

private theorem allArrowsAccessible :
    IsAccessibleSubcategory.{0} (fun a : Arrow (Type) ↦ (⊤ : MorphismProperty (Type)) a.hom) := by
  let : IsLocallyPresentable.{0} (Arrow (Type)) := isLocallyPresentable_arrow (Type)
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} (Arrow (Type))
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_small_generator (Arrow (Type)) κ
  change IsAccessibleSubcategory.{0} (⊤ : ObjectProperty (Arrow (Type)))
  exact ⟨κ, inferInstance, fun _ _ _ ↦ inferInstance,
    G, inferInstance, le_top, fun A _ ↦ hG.exists_colimitsOfShape A⟩

private abbrev generators : MorphismProperty (Type) := ofHoms (fun _ : Unit ↦ 𝟙 Bool)

private def fold : Bool ⟶ Unit := ↾fun _ ↦ ()

private def moving : Arrow.mk (𝟙 Bool) ⟶ Arrow.mk fold :=
  Arrow.homMk (↾Bool.not) fold (by ext b; rfl)

example : ∃ (B : ObjectProperty (Arrow (Type))) (_ : ObjectProperty.Small.{0} B),
    ∃ (b : Subtype B) (l : Arrow.mk (𝟙 Bool) ⟶ b.val) (r : b.val ⟶ Arrow.mk fold),
      l ≫ r = moving ∧ l.left false ≠ l.left true := by
  let : IsSmall.{0} generators := isSmall_ofHoms _
  obtain ⟨B, hB, _, fac⟩ := exists_arrow_solutionSet_of_accessible
    (W := ⊤) allArrowsAccessible generators
  obtain ⟨b, l, r, h⟩ := fac ⟨Arrow.mk (𝟙 Bool), ofHoms.mk ()⟩ (Arrow.mk fold) trivial moving
  refine ⟨B, hB, b, l, r, h, ?_⟩
  intro he
  have he' := congrArg (fun f ↦ f.left) h
  change l.left ≫ r.left = (↾Bool.not : Bool ⟶ Bool) at he'
  have hn := congrArg (fun x ↦ r.left x) he
  change (l.left ≫ r.left) false = (l.left ≫ r.left) true at hn
  rw [he'] at hn
  exact (by decide : true ≠ false) hn

-- With every map weak, lifting against the identity imposes no condition.
-- The fold is a fibration, but a lift against itself would split its two inputs.
example : ∃ M : ModelCategory (Type), letI := M
    IsLeftProper (Type) ∧ WeakEquivalence fold ∧ Fibration fold ∧ ¬ Cofibration fold := by
  let : IsSmall.{0} generators := isSmall_ofHoms _
  let : IsWeaklySaturated.{0} (weakSaturation.{0} generators ⊓ ⊤) := by
    rw [inf_top_eq]
    infer_instance
  obtain ⟨M, hp, hc, hw, hf, _⟩ := exists_leftProper_combinatorialModelCategory_of_accessible
    ⊤ generators allArrowsAccessible inferInstance le_top
  let := M
  have h : generators.rlp fold := by
    rintro _ _ _ ⟨i⟩
    exact HasLiftingProperty.of_left_iso _ _
  refine ⟨M, hp, (weakEquivalence_iff _).2 ?_, (fibration_iff _).2 ?_, ?_⟩
  · rw [hw]; trivial
  · rwa [hf, inf_top_eq, rlp_weakSaturation]
  · intro hcof
    have hmem := (cofibration_iff _).1 hcof
    rw [hc] at hmem
    let : HasLiftingProperty fold fold := weakSaturation_le_llp_rlp generators _ hmem _ h
    let s : CommSq (𝟙 Bool) fold fold (𝟙 Unit) := ⟨by simp⟩
    have h₀ : s.lift () = false := ConcreteCategory.congr_hom s.fac_left false
    have h₁ : s.lift () = true := ConcreteCategory.congr_hom s.fac_left true
    exact (by decide : false ≠ true) (h₀.symm.trans h₁)

end AccessibleSmithMovingSquare
