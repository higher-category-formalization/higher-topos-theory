module

public import HigherToposTheory.Chapter7.WielandConnecting
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# An integral lift of the first Steenrod square

Lift the values of a mod-two cocycle to bits and divide their coboundary by two.
Reduction recovers the simplicial square strictly, so the comparison persists
after precomposition by any simplicial map.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Reduction of integral cocycles modulo two. -/
def integralReduction (n : ℕ) :
    (cocycles ℤ n : SSet.{0}) ⟶ EM n where
  app _ := TypeCat.ofHom fun c =>
    ⟨⟨fun α => (c.1.1 α : ZMod 2), fun α hα => by simp only [c.1.2 α hα, Int.cast_zero]⟩, by
      change cobdry (fun α => (c.1.1 α : ZMod 2)) = 0
      funext β
      rw [cobdry_intCast, show cobdry c.1.1 = 0 from c.2]
      exact Int.cast_zero⟩
  naturality _ _ _ := rfl

/-- Reduction preserves the zero vertex in every degree. -/
theorem integralReduction_point (n : ℕ) :
    (integralReduction n).app _ (zeroVertex ℤ n) = zeroVertex (ZMod 2) n := by
  apply Subtype.ext
  apply Subtype.ext
  funext α
  exact Int.cast_zero

/-- The integral connecting map represented by half the coboundary of the bit lift. -/
def sqOneIntegral (n : ℕ) :
    EM n ⟶ (cocycles ℤ (n + 1) : SSet.{0}) where
  app _ := TypeCat.ofHom fun c =>
    ⟨⟨halfLift c.1.1, halfLift_normalized c.1.2⟩, halfLift_closed n c.1.1 c.2⟩
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    apply Subtype.ext
    funext β
    exact halfLift_comp c.1.1 θ.unop β

/-- The integral lift preserves the zero vertex. -/
theorem sqOneIntegral_point (n : ℕ) :
    (sqOneIntegral n).app _ (zeroVertex (ZMod 2) n) = zeroVertex ℤ (n + 1) := by
  apply Subtype.ext
  apply Subtype.ext
  exact halfLift_zero

/-- The lift of a zero cocycle on any source is zero. -/
@[simp]
theorem emZero_comp_sqOneIntegral {X : SSet.{0}} (n : ℕ) :
    emZero (X := X) n ≫ sqOneIntegral n = SSet.const (zeroVertex ℤ (n + 1)) := by
  rw [emZero, SSet.const_comp, sqOneIntegral_point]

/-- Reduction recovers the cup formula strictly as a map of simplicial sets. -/
theorem sqOneIntegral_comp_integralReduction (n : ℕ) :
    sqOneIntegral n ≫ integralReduction (n + 1) = steenrodSq 1 n := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_)
  apply Subtype.ext
  apply Subtype.ext
  exact (sqOne_bit n c.1.1 c.2).symm

end HigherToposTheory.WielandTower
