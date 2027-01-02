module

import HigherToposTheory.Chapter1.RebasedArrowColimits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Types.Pushouts

open CategoryTheory Limits

namespace HigherToposTheory.RebasedArrowColimits.Examples

noncomputable section

private def flip : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def e (i : ℕ) : Bool ≃ Bool :=
  if i = 1 then flip else Equiv.refl Bool

private def step (i j : ℕ) : Bool ⟶ Bool :=
  TypeCat.ofHom (fun x ↦ e j ((e i).symm x))

private def leg (i : ℕ) : Bool ⟶ Bool :=
  TypeCat.ofHom (fun x ↦ (e i).symm x)

private def F : ℕ ⥤ Arrow (Type) where
  obj _ := Arrow.mk (𝟙 Bool)
  map {i j} _ := Arrow.homMk (step i j) (step i j)
  map_id i := by
    apply Arrow.hom_ext <;> apply ConcreteCategory.hom_ext <;> intro x <;>
      change e i ((e i).symm x) = x <;> simp
  map_comp {i j k} f g := by
    apply Arrow.hom_ext <;> apply ConcreteCategory.hom_ext <;> intro x <;>
      change e k ((e i).symm x) = e k ((e j).symm (e j ((e i).symm x))) <;> simp

private def c : Cocone F where
  pt := Arrow.mk (𝟙 Bool)
  ι := {
    app i := Arrow.homMk (leg i) (leg i)
    naturality {i j} h := by
      apply Arrow.hom_ext <;> apply ConcreteCategory.hom_ext <;> intro x <;>
        change (e j).symm (e j ((e i).symm x)) = (e i).symm x <;> simp }

private abbrev a : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private abbrev b : (1 : ℕ) ⟶ 2 := homOfLE (by decide)

/-- The first pushout leg changes its Boolean value along 0→1. -/
theorem moving_first_leg :
    stageMap c a (inl c 0 true) = inl c 1 false := by
  have h := ConcreteCategory.congr_hom (inl_diagram_map c a) true
  change stageMap c a (inl c 0 true) = inl c 1 false at h
  exact h

/-- The constant colimit-source leg does not change. -/
theorem stationary_rebased_leg :
    stageMap c a (inr c 0 true) = inr c 1 true := by
  exact ConcreteCategory.congr_hom (inr_stageMap c a) true

/-- The two values at stage 1 really are distinct in the pushout. -/
theorem distinct_stage_values : inl c 1 false ≠ inl c 1 true := by
  intro h
  have hf := ConcreteCategory.congr_hom (inl_cocone c 1) false
  have ht := ConcreteCategory.congr_hom (inl_cocone c 1) true
  change (stageLeg c 1).right (inl c 1 false) = true at hf
  change (stageLeg c 1).right (inl c 1 true) = false at ht
  have h' : (true : Bool) = false :=
    hf.symm.trans ((congrArg (fun x ↦ (stageLeg c 1).right x) h).trans ht)
  cases h'

/-- Two successive moving transitions compose by the actual rebased diagram. -/
theorem successive_transitions :
    stageMap c a ≫ stageMap c b = stageMap c (a ≫ b) := by
  have h := congrArg (fun k ↦ k.right) ((diagram c).map_comp a b)
  change stageMap c (a ≫ b) = stageMap c a ≫ stageMap c b at h
  exact h.symm

/-- The two nontrivial transitions restore the initial Boolean value at stage 2. -/
theorem two_moves_restore :
    stageMap c b (stageMap c a (inl c 0 true)) = inl c 2 true := by
  rw [moving_first_leg]
  have h := ConcreteCategory.congr_hom (inl_diagram_map c b) false
  change stageMap c b (inl c 1 false) = inl c 2 true at h
  exact h

end

end HigherToposTheory.RebasedArrowColimits.Examples
