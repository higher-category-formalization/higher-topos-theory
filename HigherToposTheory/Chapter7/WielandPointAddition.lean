module

public import HigherToposTheory.Chapter7.WielandForgetPoint
public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Addition on pointed cocycle classes

Choose pointed representatives to form the sum. Its image in ordinary cohomology
is independent of the choices, so injectivity of the forgetful map will suffice
to transport the additive laws.
-/

@[expose] public section

open SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ)

/-- The pointed class of the constant zero cocycle. -/
def pointZero : PointH x n :=
  (RelativeMorphism.ofSimplex₀ (emZero n) x (zeroVertex (ZMod 2) n) rfl).homotopyClass

/-- Add pointed cocycles on chosen representatives. -/
noncomputable def pointAdd (a b : PointH x n) : PointH x n :=
  (RelativeMorphism.ofSimplex₀ (emAdd a.out.map b.out.map) x (zeroVertex (ZMod 2) n) (by
    have ha : a.out.map.app _ x = zeroVertex (ZMod 2) n := (pointedMapEquiv _ _ a.out).property
    have hb : b.out.map.app _ x = zeroVertex (ZMod 2) n := (pointedMapEquiv _ _ b.out).property
    apply Subtype.ext
    apply Subtype.ext
    rw [emAdd_app_val, ha, hb]
    exact zero_add _)).homotopyClass

theorem forgetPoint_zero : forgetPoint x n (pointZero x n) = 0 := by
  rw [pointZero, forgetPoint_mk]
  rfl

theorem forgetPoint_add (a b : PointH x n) :
    forgetPoint x n (pointAdd x n a b) = forgetPoint x n a + forgetPoint x n b := by
  rw [pointAdd, forgetPoint_mk]
  change forgetPoint x n a.out.homotopyClass + forgetPoint x n b.out.homotopyClass = _
  exact congrArg₂ (fun u v ↦ forgetPoint x n u + forgetPoint x n v) a.out_eq b.out_eq

end HigherToposTheory.WielandTower
