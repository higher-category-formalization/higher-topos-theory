module

public import HigherToposTheory.Chapter7.WielandOrdinarySquares
public import HigherToposTheory.Chapter7.WielandPointAddition
public import HigherToposTheory.Chapter7.WielandPointInjective
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Module.ZMod

/-!
# Linear comparison of pointed and ordinary cocycle classes

For the square action in the Wieland tower, transport the group laws along
the faithful forgetful map. The operations stay scoped to the tower since
`PointH` abbreviates a type of relative homotopy classes.
-/

@[expose] public section

noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ)

/-- Addition of pointed cocycles gives an abelian group in every degree. -/
scoped instance pointGroup : AddCommGroup (PointH x n) := by
  letI : Zero (PointH x n) := ⟨pointZero x n⟩
  letI : Add (PointH x n) := ⟨pointAdd x n⟩
  -- Ordinary mod-two cohomology also has negation definitionally equal to identity.
  letI : Neg (PointH x n) := ⟨id⟩
  letI : Sub (PointH x n) := ⟨pointAdd x n⟩
  letI : SMul ℕ (PointH x n) := ⟨nsmulRec⟩
  letI : SMul ℤ (PointH x n) := ⟨zsmulRec⟩
  have hn (a : PointH x n) (k : ℕ) : forgetPoint x n (k • a) = k • forgetPoint x n a := by
    induction k with
    | zero => exact forgetPoint_zero x n
    | succ k ih => exact (forgetPoint_add x n _ _).trans (congrArg (· + forgetPoint x n a) ih)
  refine (forgetPoint_injective x n).addCommGroup (forgetPoint x n)
    (forgetPoint_zero x n) (forgetPoint_add x n) (fun _ => rfl) (forgetPoint_add x n) hn ?_
  intro a k
  cases k with
  | ofNat k => exact hn a k
  | negSucc k => exact hn a (k + 1)

/-- Each pointed class is its own negative, so scalars descend modulo two. -/
scoped instance pointModule : Module (ZMod 2) (PointH x n) :=
  AddCommGroup.zmodModule fun a => (two_smul ℕ a).trans (neg_add_cancel a)

/-- Forgetting the basepoint is linear for the ordinary square action. -/
def forgetPointLinear : PointH x n →ₗ[ZMod 2] (ordinarySquares X).grade n :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := forgetPoint x n
      map_zero' := forgetPoint_zero x n
      map_add' := forgetPoint_add x n }

end HigherToposTheory.WielandTower
