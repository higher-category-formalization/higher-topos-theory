module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Max

/-!
# Signed cuts in an ordered set of vertices

This is the integral version of the cut argument in windshower's
`HigherToposTheory.SimplicialSteenrod.card_cut_positions_zmod2`. In the signed cup
differential the last true vertex and the first false vertex contribute
opposite signs when both are cuts.
-/

public section

namespace HigherToposTheory.WielandTower

/-- The signed sum over cuts is the difference of the two endpoint indicators. -/
theorem signed_cut_sum {α : Type*} [LinearOrder α] (S : Finset α) (b : α → Bool) :
    (∑ v ∈ S.filter (fun v =>
      (∀ x ∈ S, x < v → b x = true) ∧ (∀ x ∈ S, v < x → b x = false)),
      (if b v then (1 : ℤ) else -1)) =
    (if ∀ x ∈ S, b x = true then (1 : ℤ) else 0) -
      (if ∀ x ∈ S, b x = false then (1 : ℤ) else 0) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    let cut (T : Finset α) (v : α) :=
      (∀ x ∈ T, x < v → b x = true) ∧ (∀ x ∈ T, v < x → b x = false)
    have top : cut (insert a S) a ↔ ∀ x ∈ S, b x = true := by
      simp only [cut, Finset.forall_mem_insert, lt_self_iff_false, false_implies, true_and]
      exact ⟨fun h x hx => h.1 x hx (ha x hx),
        fun h => ⟨fun x hx _ => h x hx, fun x hx hax => absurd hax (ha x hx).not_gt⟩⟩
    -- The old cuts survive precisely when the new maximum is false.
    have rest : S.filter (cut (insert a S)) = if b a then ∅ else S.filter (cut S) := by
      cases hb : b a <;> ext v <;> by_cases hv : v ∈ S
      · simp [cut, hb, hv, (ha v hv).le]
      · simp [hv]
      · simp [cut, hb, hv, ha v hv]
      · simp [hv]
    change (∑ v ∈ (insert a S).filter (cut (insert a S)), _) = _
    change (∑ v ∈ S.filter (cut S), _) = _ at ih
    rw [Finset.filter_insert, rest]
    by_cases ht : cut (insert a S) a
    · rw [ite_eq_left ht]
      have h := top.mp ht
      simp only [ite_eq_left h] at ih
      cases hb : b a <;> simp [hb, haS, ih] <;> omega
    · rw [ite_eq_right ht]
      have h := mt top.mpr ht
      simp only [ite_eq_right h] at ih
      cases hb : b a <;> simp [hb, ih, h]

end HigherToposTheory.WielandTower
