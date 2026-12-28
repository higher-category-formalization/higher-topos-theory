module
public import HigherToposTheory.Chapter7.WielandSignedNormalized
public import HigherToposTheory.Chapter7.WielandHalf
public import HigherToposTheory.Chapter7.WielandBitLift
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The cochain correction for the first-index Adem relation

The signed self-product contributes its second binary digit. The mixed
product with the first square uses one additional overlap vertex.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}

/-- The correction cochain in degree `N`, defined even before imposing closedness. -/
noncomputable def signedCorrection (c : (⦋n⦌ ⟶ m) → ZMod 2) : (⦋N⦌ ⟶ m) → ZMod 2 :=
  (fun β ↦ halfBit (signedCup hN (bitLift c) (bitLift c) β)) +
    cupKFun (p := n) (q := n + 1) (k := k + 1) (N := N) (by omega) c (steenrodSqFun 1 n c)

/-- The correction vanishes on degenerate simplices for normalized input. -/
theorem signedCorrection_normalized {c : (⦋n⦌ ⟶ m) → ZMod 2} (hc : IsNormalized (ZMod 2) c) :
    IsNormalized (ZMod 2) (signedCorrection hN c) := by
  have hl : IsNormalized ℤ (bitLift c) := by
    intro α hα
    simp [bitLift, hc α hα]
  intro β hβ
  rw [signedCorrection, Pi.add_apply, signedCup_normalized hN hl hl β hβ, halfBit_zero,
    isNormalized_cupKFun _ hc (isNormalized_steenrodSqFun 1 n hc) β hβ, zero_add]

/-- The correction commutes with restriction along any simplex map. -/
theorem signedCorrection_comp {m' : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (θ : m' ⟶ m) (β : ⦋N⦌ ⟶ m') :
    signedCorrection hN (fun α ↦ c (α ≫ θ)) β = signedCorrection hN c (β ≫ θ) := by
  simp only [signedCorrection, Pi.add_apply]
  rw [funext (steenrodSqFun_comp 1 n c θ), cupKFun_comp]
  exact congrArg (fun z ↦ halfBit z + _) (signedCup_comp hN (bitLift c) (bitLift c) θ β)

/-- The correction preserves the basepoint. -/
theorem signedCorrection_zero :
    signedCorrection hN (0 : (⦋n⦌ ⟶ m) → ZMod 2) = 0 := by
  have hl : bitLift (0 : (⦋n⦌ ⟶ m) → ZMod 2) = 0 := by
    funext α
    simp [bitLift]
  funext β
  simp only [signedCorrection, hl, signedCup_zero_left, cupKFun_zero_left, Pi.add_apply,
    Pi.zero_apply, halfBit_zero, zero_add]

end HigherToposTheory.WielandTower
