module

public import HigherToposTheory.Chapter7.WielandIntCobdry

/-!
# An integral lift of the first Steenrod square

Integral reduction acts pointwise on normalized cocycles.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Reduction of integral cocycles modulo two. -/
def integralReduction (n : ℕ) :
    (cocycles ℤ n : SSet.{0}) ⟶ (cocycles (ZMod 2) n : SSet.{0}) where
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

end HigherToposTheory.WielandTower
