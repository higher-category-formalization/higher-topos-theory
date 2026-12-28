module

public import HigherToposTheory.Chapter7.WielandFiberExtension
import all HigherToposTheory.Chapter7.WielandConnectingAction
import HigherToposTheory.Chapter7.WielandPointedLoopIso

/-!
# A nonzero connecting class for the identity

Take the fiber of the basepoint of a single degree-two factor. For the
identity outgoing map, every attachment satisfying the connecting formula
must carry the included unit loop class to the degree-one generator.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

local notation "D₂" => (fun _ : Unit => (2 : ℕ))
local notation "D₁" => (fun _ : Unit => (1 : ℕ))
local notation "y₂" => gemPoint D₂
local notation "f₀" => (SSet.const y₂ : Δ[0] ⟶ gem D₂)
local notation "x₀" => (SSet.stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌)
local notation "u₁" => (fun _ : Unit => (⟨1, by decide⟩ : {a : ZMod 2 // 1 = (0 : ℕ) → a = 0}))
local notation "included" => pushClass (loopInclusion f₀ x₀ y₂ (by simp))
  (loopInclusion_point f₀ x₀ y₂ (by simp)) (cyclicLoopClass D₂ u₁)

variable {q : loopFiber y₂ ⟶ gem D₁} {hq : q.app _ (loopPoint y₂) = gemPoint D₁}

/-- The sole coefficient of the image of the included unit loop is one. -/
theorem fiberControl_one
    (h : ConnectingAction f₀ x₀ y₂ (by simp) D₂ (𝟙 _) rfl q hq) :
    (cyclicClassEquiv D₁ (pushClass q hq included) ()).val = 1 := by
  refine h (cyclicLoopClass D₂ u₁) u₁ ?_ ()
  simp only [loopMap_id]
  rfl

/-- In particular this attachment has nonconstant image on pointed classes. -/
theorem fiberControl_ne_const
    (h : ConnectingAction f₀ x₀ y₂ (by simp) D₂ (𝟙 _) rfl q hq) :
    pushClass q hq included ≠ RelativeMorphism.const.homotopyClass := by
  intro he
  have h₁ := fiberControl_one h
  rw [he, cyclicClassEquiv_const] at h₁
  exact zero_ne_one h₁

/-- The identity satisfies the null-composite condition at the basepoint,
so the nonconstant test is attained by an actual attachment. -/
theorem exists_fiberControl :
    ∃ (q : loopFiber y₂ ⟶ gem D₁) (hq : q.app _ (loopPoint y₂) = gemPoint D₁),
      pushClass q hq included ≠ RelativeMorphism.const.homotopyClass := by
  obtain ⟨q, hq, h⟩ := exists_connecting_action f₀ x₀ y₂ (by simp) D₂ (𝟙 _) rfl
    (by rw [Category.comp_id]; exact RelCylinder.refl _ _) (E := D₁) rfl
  exact ⟨q, hq, fiberControl_ne_const h⟩

end HigherToposTheory.WielandTower
