module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandTwoPath
public import HigherToposTheory.Chapter7.WielandTwoCoefficient
import HigherToposTheory.Chapter7.WielandTwoLeft
import HigherToposTheory.Chapter7.WielandTwoRight
import HigherToposTheory.Chapter7.WielandTwoDifferential
import HigherToposTheory.Chapter7.WielandFirstRelative

/-!
# The first even Adem test in degree two

The seven faces of the correction supply the difference between the
two composites. Its naturality and vanishing on zero preserve the
chosen restriction throughout the homotopy.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The two composites differ by the explicit normalized coboundary. -/
theorem twoPrimitive_cobdry {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2)
    (hc : cobdry c = 0) :
    cobdry (twoPrimitive c) =
      steenrodSqFun 2 4 (steenrodSqFun 2 2 c) + steenrodSqFun 3 3 (steenrodSqFun 1 2 c) := by
  funext β
  rw [twoPrimitive_faces c hc, Pi.add_apply, two_left, two_right]

/-- The relation holds relative to any subcomplex where the input vanishes. -/
theorem sqTwo_two_relative {X : SSet.{0}} (A : X.Subcomplex) (f : X ⟶ EM 2)
    (hf : A.ι ≫ f = emZero 2) :
    RelCylinder A (f ≫ steenrodSq 2 2 ≫ steenrodSq 2 4)
      (f ≫ steenrodSq 1 2 ≫ steenrodSq 3 3) := by
  rw [relCylinder_iff_emZero_emAdd, relCylinder_emZero_succ_iff]
  refine ⟨twoPath f, twoPath_zero A f hf, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val]
  change cobdry ((twoPath f).app m x).1 = _
  rw [twoPath_eval]
  exact twoPrimitive_cobdry (f.app m x).1.1 (f.app m x).2

/-- The universal degree-two class passes the first even test. -/
theorem universalAdem_two_two : UniversalAdem 2 2 2 := by
  apply universalAdem_two_iff.mpr
  apply Quotient.sound
  exact (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp
      (sqTwo_two_relative ⊥ (𝟙 (EM 2)) (Subsingleton.elim _ _))

end HigherToposTheory.WielandTower
