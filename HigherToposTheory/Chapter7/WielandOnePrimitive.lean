module

public import HigherToposTheory.Chapter7.WielandConnecting
public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# A pointed primitive for Sq¹Sq¹

For the tower in HTT Warning 7.2.2.31, the integral cocycle lifting the first
square has zero coboundary. The connecting formula for the second square
therefore leaves only the coboundary of its second binary digit.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The second binary digit of the integral lift of Sq¹, as a normalized cochain. -/
def sqOnePrimitive (n : ℕ) : EM n ⟶ cochains (ZMod 2) (n + 1) where
  app _ := TypeCat.ofHom fun c ↦
    ⟨fun β ↦ halfBit (halfLift c.1.1 β), fun β hβ ↦ by
      exact (congrArg halfBit (halfLift_normalized c.1.2 β hβ)).trans halfBit_zero⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext β
    exact congrArg halfBit (halfLift_comp c.1.1 θ.unop β)

/-- The chosen primitive vanishes wherever the input cocycle vanishes. -/
@[simp]
theorem emZero_comp_sqOnePrimitive {X : SSet.{0}} (n : ℕ) :
    emZero (X := X) n ≫ sqOnePrimitive n = coZero (n + 1) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  funext β
  change halfBit (halfLift (n := n) (m := m.unop) 0 β) = 0
  rw [halfLift_zero]
  exact halfBit_zero

/-- The first Adem relation witnessed by a single natural primitive in every degree. -/
theorem sqOnePrimitive_coboundary (n : ℕ) :
    sqOnePrimitive n ≫ coboundaryToCocycles (ZMod 2) (n + 1) =
      steenrodSq 1 n ≫ steenrodSq 1 (n + 1) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  change cobdry (fun β ↦ halfBit (halfLift c.1.1 β)) =
    steenrodSqFun 1 (n + 1) (steenrodSqFun 1 n c.1.1)
  have h := halfLift_closed n c.1.1 c.2
  rw [sqOne_bit n c.1.1 c.2, sqOne_int (n + 1) (halfLift c.1.1) (by simp [h])]
  funext β
  simp only [h, Pi.zero_apply, halfBit_zero, zero_add]

end HigherToposTheory.WielandTower
