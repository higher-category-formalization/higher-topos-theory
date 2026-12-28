module

public import HigherToposTheory.Chapter7.WielandFirstTop
public import HigherToposTheory.Chapter7.WielandSignedPath
import HigherToposTheory.Chapter7.WielandSignedComposite
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The first-index relation relative to a subcomplex

The correction is natural and vanishes wherever the input cocycle vanishes.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

variable {X : SSet.{0}} {b n : ℕ}

/-- The first-index Adem relation below the top degree, relative to the zero locus. -/
theorem sqOne_below_relative (hb : b < n) (A : X.Subcomplex) (f : X ⟶ EM n)
    (hf : A.ι ≫ f = emZero n) :
    RelCylinder A (f ≫ steenrodSq b n ≫ steenrodSq 1 (n+b))
      (if Even b then f ≫ steenrodSq (b+1) n else emZero (n+b+1)) := by
  have h : n + n = n + b + (n - (b+1) + 1) := by omega
  rw [relCylinder_iff_emZero_emAdd, relCylinder_emZero_succ_iff]
  refine ⟨signedPath h f, signedPath_zero h A f hf, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val]
  have H := signed_composite h (by omega) (f.app m x).1.1 (f.app m x).2
  rw [show n - (n - (b+1) + 1) = b by omega] at H
  change cobdry ((signedPath h f).app m x).1 =
    steenrodSqFun 1 (n+b) (steenrodSqFun b n (f.app m x).1.1) + _
  rw [signedPath_eval]
  conv_rhs => lhs; arg 3; rw [steenrodSqFun, dite_eq_left hb.le]
  have he : n - b = n - (b+1) + 1 := by omega
  have eq : cupKFun (p := n) (q := n) (N := n+b) (k := n-b) (by omega)
      (f.app m x).1.1 (f.app m x).1.1 = cupKFun h (f.app m x).1.1 (f.app m x).1.1 := by
    congr 1
  rw [eq, H]
  funext β
  simp only [Pi.add_apply]
  split
  · change _ = _ + _ + steenrodSqFun (b+1) n (f.app m x).1.1 β
    conv_rhs => rhs; rw [steenrodSqFun, dite_eq_left (show b + 1 ≤ n by omega)]
    rw [← ZModModule.sub_eq_add, add_sub_cancel_right]
  · simp

/-- The first-index relation on all inputs through the top degree. -/
theorem sqOne_relative (hb : b ≤ n) (A : X.Subcomplex) (f : X ⟶ EM n)
    (hf : A.ι ≫ f = emZero n) :
    RelCylinder A (f ≫ steenrodSq b n ≫ steenrodSq 1 (n+b))
      (if Even b then f ≫ steenrodSq (b+1) n else emZero (n+b+1)) := by
  obtain h | rfl := hb.lt_or_eq
  · exact sqOne_below_relative h A f hf
  rw [steenrodSq_of_gt (Nat.lt_succ_self _), SSet.comp_const]
  split <;> exact sqOne_top_relative A f hf

end HigherToposTheory.WielandTower
