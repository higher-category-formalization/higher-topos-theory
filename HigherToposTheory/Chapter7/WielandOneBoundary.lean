module

public import HigherToposTheory.Chapter7.WielandIntegralLift
public import HigherToposTheory.Chapter7.WielandRelativeBoundary
import HigherToposTheory.Chapter7.WielandHalf

/-!
# The first square of a relatively liftable cocycle
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private def halfBitCochain (n : ℕ) :
    (cocycles ℤ n : SSet.{0}) ⟶ cochains (ZMod 2) n where
  app _ := TypeCat.ofHom fun c =>
    ⟨fun α => halfBit (c.1.1 α), fun α hα =>
      (congrArg halfBit (c.1.2 α hα)).trans halfBit_zero⟩
  naturality _ _ _ := rfl

/-- If a mod-two cocycle lifts to an integral cocycle vanishing on the subcomplex,
its first square is a relative boundary. The second bit of the lift is a primitive. -/
theorem sqOne_isRelBoundary_of_integralLift {X : SSet.{0}} {n : ℕ} (A : X.Subcomplex)
    (f : X ⟶ EM n) (v : X ⟶ (cocycles ℤ n : SSet.{0}))
    (hv : A.ι ≫ v = SSet.const (zeroVertex ℤ n)) (hf : v ≫ integralReduction n = f) :
    IsRelBoundary A (n + 1) (fun x => ((f ≫ steenrodSq 1 n).app _ x).1.1 (𝟙 _)) := by
  refine (isRelBoundary_iff_exists_lift A _).2 ⟨v ≫ halfBitCochain n, ?_, ?_⟩
  · rw [← Category.assoc, hv]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Subtype.ext (funext fun _ => halfBit_zero)
  · rw [← hf]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Subtype.ext
    apply Subtype.ext
    let c := (v.app m x).1.1
    have hc : cobdry c = 0 := (v.app m x).2
    change cobdry (fun α => halfBit (c α)) = steenrodSqFun 1 n (fun α => (c α : ZMod 2))
    rw [sqOne_int n c (by simp [hc])]
    simp only [hc, Pi.zero_apply, halfBit_zero, zero_add]

end HigherToposTheory.WielandTower
