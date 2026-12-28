module

public import HigherToposTheory.Chapter7.WielandDefectAxes

/-! # The translation defect on the axes of the mixed product -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Grouping the initial cochain with the first translation, the defect
vanishes on both axes of the resulting product. -/
theorem defect_product_axes {n j : ℕ} (v : C n ⊗ EM n ⟶ C j)
    (hv : lift (𝟙 (C n)) (emZero n) ≫ v = coZero j) :
    (lift (𝟙 (C n ⊗ EM n)) (emZero n) ≫ translationDefect v = coZero j) ∧
    (lift (SSet.const ((zeroVertex (ZMod 2) n).val, zeroVertex (ZMod 2) n))
      (𝟙 (EM n)) ≫ translationDefect v = coZero j) := by
  obtain ⟨h₂, h₁⟩ := reduced_translationDefect v hv
  refine ⟨h₂, ?_⟩
  exact congrArg (fun f ↦ lift (coZero n) (𝟙 (EM n)) ≫ f) h₁

end HigherToposTheory.WielandTower
