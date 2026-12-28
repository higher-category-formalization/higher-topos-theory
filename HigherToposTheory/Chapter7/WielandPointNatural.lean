module

public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandPointPull
public import HigherToposTheory.Chapter7.WielandOrdinaryPull

/-!
# Naturality of the pointed square action

Forgetting the basepoint detects both additivity and compatibility with
squares for precomposition on pointed cocycle classes.
-/

@[expose] public noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : PMap x y)

/-- Precomposition on pointed cocycle classes is linear in every degree. -/
def pointPullLinear (n : ℕ) : PointH y n →ₗ[ZMod 2] PointH x n :=
  (AddMonoidHom.mk' (pointPull f n) (by
    intro a b
    apply forgetPoint_injective x n
    change forgetPoint x n (pointPull f n (pointAdd y n a b)) =
      forgetPoint x n (pointAdd x n (pointPull f n a) (pointPull f n b))
    rw [forgetPoint_pull, forgetPoint_add, forgetPoint_add, forgetPoint_pull,
      forgetPoint_pull, map_add])).toZModLinearMap 2

/-- Contravariant action of a pointed simplicial map on pointed square actions. -/
def pointedPullHom : (pointedSquares y).Hom (pointedSquares x) where
  map := pointPullLinear f
  comm_sq i n a := by
    change PointH y n at a
    apply forgetPoint_injective x (n + i)
    change forgetPoint x _ (pointPull f _ (pointSq y i n a)) =
      forgetPoint x _ (pointSq x i n (pointPull f n a))
    rw [forgetPoint_pull, forgetPoint_sq, forgetPoint_sq, forgetPoint_pull]
    exact (ordinaryPull f.map).comm_sq i n (forgetPoint y n a)

theorem pointedPullHom_apply (n : ℕ) (a : PointH y n) :
    (pointedPullHom f).map n a = pointPull f n a := rfl

/-- Forgetting the basepoint commutes with pullback as a map of square actions. -/
theorem forgetPointHom_pull (n : ℕ) (a : PointH y n) :
    (forgetPointHom x).map n ((pointedPullHom f).map n a) =
      (ordinaryPull f.map).map n ((forgetPointHom y).map n a) :=
  forgetPoint_pull f n a

end HigherToposTheory.WielandTower
