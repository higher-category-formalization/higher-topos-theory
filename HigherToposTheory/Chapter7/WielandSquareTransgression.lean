module

public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandSquareCochain
public import HigherToposTheory.Chapter7.WielandSquareShift
import HigherToposTheory.Chapter7.WielandCupStableDifferential
import HigherToposTheory.Chapter7.WielandCupTopDifferential
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Transgression of simplicial Steenrod squares

Applying the primitive to a path from zero to a cocycle gives a path from
zero to its square. Its coboundary is the shifted square of the original
path's coboundary, including in degree zero.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The primitive restricts to the ordinary Steenrod square on cocycles. -/
theorem cocycles_ι_sqPrimitive (i n : ℕ) :
    (cocycles (ZMod 2) n).ι ≫ sqPrimitive i n =
      steenrodSq i n ≫ (cocycles (ZMod 2) (n + i)).ι := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  exact Subtype.ext (sqPrimitiveFun_closed i n c.1.1 c.2)

/-- The primitive fixes the zero endpoint and the constant path at the basepoint. -/
theorem coZero_sqPrimitive {X : SSet.{0}} (i n : ℕ) :
    coZero (X := X) n ≫ sqPrimitive i n = coZero (n + i) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
  exact Subtype.ext (sqPrimitiveFun_zero i n (k := m.unop))

/-- Taking the coboundary of the primitive realizes the square one degree higher. -/
theorem sqPrimitive_coboundary (i n : ℕ) :
    sqPrimitive i n ≫ coboundaryToCocycles (ZMod 2) (n + i) =
      coboundaryToCocycles (ZMod 2) n ≫ shiftedSq i n := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, coboundaryToCocycles_app_val,
    sqPrimitive_app_val, shiftedSq_app_val]
  rcases lt_trichotomy i (n + 1) with h | rfl | h
  · exact cobdry_sqPrimitiveFun_le i n (Nat.le_of_lt_succ h) a.1
  · exact cobdry_sqPrimitiveFun_top n a.1
  · exact cobdry_sqPrimitiveFun_of_gt i n h a.1

end HigherToposTheory.WielandTower
