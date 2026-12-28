module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-!
# Normalizing a primitive of the translation defect

Over ℤ/2, adding back the restriction to a zero coordinate kills that
restriction. The two coordinate projections commute, so the second correction
preserves the vanishing obtained from the first.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation:max "T" n:max => (C n ⊗ EM n) ⊗ EM n

/-- A reduced coboundary admits a primitive vanishing on both translation axes. -/
theorem exists_reduced_translation {n j : ℕ} (w : T n ⟶ C j)
    (h : ReducedTranslation
      (w ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι)) :
    ∃ w₂ : T n ⟶ C j, ReducedTranslation w₂ ∧
      w₂ ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι =
        w ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι := by
  let D := coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι
  have add_boundary (a b : T n ⟶ C j) :
      coSum a b ≫ D = coSum (a ≫ D) (b ≫ D) := by
    simp only [D, ← Category.assoc, coSum_coboundary, coSum_cocycles]
  let i : C n ⊗ EM n ⟶ T n := lift (𝟙 _) (emZero n)
  let k : C n ⊗ EM n ⟶ T n := lift (lift (fst _ _) (emZero n)) (snd _ _)
  let p : T n ⟶ C n ⊗ EM n := fst _ _
  let q : T n ⟶ C n ⊗ EM n := lift (p ≫ fst _ _) (snd _ _)
  have hi : i ≫ w ≫ D = coZero (j + 1) := h.1
  have hk : k ≫ w ≫ D = coZero (j + 1) := h.2
  let w₁ := coSum w (p ≫ i ≫ w)
  have h₁ : i ≫ w₁ = coZero j := coSum_self (i ≫ w)
  have d₁ : w₁ ≫ D = w ≫ D := by
    unfold w₁
    rw [add_boundary, Category.assoc, Category.assoc, hi]
    exact coSum_coZero _
  refine ⟨coSum w₁ (q ≫ k ≫ w₁), ⟨?_, coSum_self (k ≫ w₁)⟩, ?_⟩
  · have hz : i ≫ q ≫ k ≫ w₁ = coZero j :=
      congrArg ((i ≫ q) ≫ ·) h₁
    rw [comp_coSum, hz, coSum_coZero, h₁]
  · change coSum w₁ (q ≫ k ≫ w₁) ≫ D = w ≫ D
    rw [add_boundary, Category.assoc, Category.assoc, d₁, hk]
    exact coSum_coZero _

end HigherToposTheory.WielandTower
