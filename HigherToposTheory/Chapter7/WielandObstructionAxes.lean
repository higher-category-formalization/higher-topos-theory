module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-!
# The two axes of the translation obstruction

For HTT Warning 7.2.2.31, reduction of the primitive makes its obstruction
vanish on each factor of the product with the last translation.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- The obstruction of a reduced primitive vanishes on both axes. -/
theorem obstruction_axes {n j : ℕ} (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j)
    (hr : ReducedTranslation w) :
    (lift (𝟙 ((C n ⊗ EM n) ⊗ EM n)) (emZero n) ≫ translationObstruction w = coZero j) ∧
    (lift (lift (lift (coZero n) (emZero n)) (emZero n)) (𝟙 (EM n)) ≫
      translationObstruction w = coZero j) := by
  have last {X : SSet.{0}} (a : X ⟶ C n ⊗ EM n) :
      lift a (emZero n) ≫ w = coZero j := by
    have h := congrArg (fun f => a ≫ f) hr.1
    rw [← Category.assoc, comp_lift, Category.comp_id, comp_emZero] at h
    exact h
  have first {X : SSet.{0}} (x : X ⟶ C n) (e : X ⟶ EM n) :
      lift (lift x (emZero n)) e ≫ w = coZero j := by
    have h := congrArg (fun f => lift x e ≫ f) hr.2
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst, comp_emZero, lift_snd] at h
    exact h
  constructor
  · simp only [translationObstruction, comp_coSum, ← Category.assoc, comp_lift, lift_fst,
      lift_snd, Category.id_comp, comp_emAdd, emAdd_emZero, lift_fst_snd, last,
      coSum_coZero, coZero_coSum, coSum_self]
  · simp only [translationObstruction, comp_coSum, ← Category.assoc, comp_lift, lift_fst,
      lift_snd, comp_emAdd, emAdd_emZero, first, coSum_self]

end HigherToposTheory.WielandTower
