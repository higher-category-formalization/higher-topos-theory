module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-! # Vanishing of the translation defect on the two axes -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- If the trivial translation has value zero, the defect vanishes whenever
either of the two successive translations is trivial. -/
theorem reduced_translationDefect {n j : ℕ} (v : C n ⊗ EM n ⟶ C j)
    (hv : lift (𝟙 (C n)) (emZero n) ≫ v = coZero j) :
    ReducedTranslation (translationDefect v) := by
  have hz (x : C n ⊗ EM n ⟶ C n) : lift x (emZero n) ≫ v = coZero j :=
    congrArg (fun f ↦ x ≫ f) hv
  constructor
  · change coSum (coSum v (lift (shiftCo n) (emZero n) ≫ v))
      (lift (fst _ _) (emAdd (snd _ _) (emZero n)) ≫ v) = coZero j
    rw [hz, coSum_coZero, emAdd_emZero]
    exact coSum_self v
  · change coSum (coSum (lift (fst _ _) (emZero n) ≫ v)
      (lift (coSum (fst _ _) (coZero n)) (snd _ _) ≫ v))
      (lift (fst _ _) (emAdd (emZero n) (snd _ _)) ≫ v) = coZero j
    rw [hz, coZero_coSum, coSum_coZero, emZero_emAdd, coSum_self]

end HigherToposTheory.WielandTower
