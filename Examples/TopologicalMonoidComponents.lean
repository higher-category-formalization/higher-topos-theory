module

public import HigherToposTheory.Chapter1.TopologicalMonoidComponents

/-! # A mixed connected/discrete test

For the multiplicative monoid ℝ × ℕ a translation is a homotopy equivalence
exactly when its discrete coordinate is one. The real coordinate can be
zero, so this is not testing a homeomorphism or a strict unit instead.
-/
@[expose] public section
open CategoryTheory ContinuousMap
open HigherToposTheory HigherToposTheory.TopologicalMonoidComponents

namespace TopologicalMonoidComponentsExamples

theorem mixed_component_unit_iff (r : ℝ) (n : ℕ) :
    IsUnit (cls (r,n)) ↔ n = 1 := by
  rw [isUnit_cls_iff_paths]
  constructor
  · rintro ⟨⟨s,m⟩, ⟨p⟩, _⟩
    let q : Path (n*m) 1 := p.map (f := Prod.snd) continuous_snd
    have h := TotallyDisconnectedSpace.eq_of_continuous q q.continuous 0 1
    have hn : n*m = 1 := by simpa using h
    exact Nat.eq_one_of_mul_eq_one_right hn
  · rintro rfl
    have q : Joined r 1 := ⟨{
      toFun := fun t => (1-(t:ℝ))*r+(t:ℝ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }⟩
    have h : Joined (r, (1 : ℕ)) (1 : ℝ × ℕ) := q.prod (Joined.refl (1 : ℕ))
    refine ⟨1, ?_, ?_⟩ <;> simpa using h

theorem zero_one_translation :
    (∃ e : (ℝ × ℕ) ≃ₕ (ℝ × ℕ), e.toFun = ContinuousMap.mulLeft (0,1)) ∧
      ¬ Function.Injective (ContinuousMap.mulLeft ((0 : ℝ),(1 : ℕ))) := by
  refine ⟨(isUnit_cls_iff_left _).mp ((mixed_component_unit_iff 0 1).2 rfl), ?_⟩
  intro h
  have h' : ((0 : ℝ),(1 : ℕ)) = (1,1) := h (by ext <;> norm_num)
  exact zero_ne_one (congrArg Prod.fst h')

example (r : ℝ) : ¬ IsWeakHomotopyEquivalence (ContinuousMap.mulRight ((r,2) : ℝ × ℕ)) := by
  rw [right_weak_iff_isUnit, mixed_component_unit_iff]
  decide

end TopologicalMonoidComponentsExamples
