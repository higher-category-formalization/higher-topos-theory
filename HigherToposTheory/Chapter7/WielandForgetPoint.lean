module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Forgetting the basepoint in the Wieland tower

A homotopy fixed at the basepoint also represents an ordinary homotopy
of cocycles, in every degree including zero.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ)

/-- Pointed homotopy classes of mod-two cocycles based at zero. -/
abbrev PointH := PClass x (zeroVertex (ZMod 2) n)

/-- Forget the basepoint condition on cocycles and their homotopies. -/
def forgetPoint : PointH x n → Mod2Cohomology X n :=
  Quot.lift (fun f : PMap x (zeroVertex (ZMod 2) n) ↦ Quotient.mk (cocycleSetoid X n) f.map)
    (by
      rintro f g ⟨H⟩
      apply Quotient.sound
      exact ⟨⟨H.h, H.h₀, H.h₁,
        NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim)⟩⟩)

/-- The underlying cocycle represents the ordinary class. -/
theorem forgetPoint_mk (f : PMap x (zeroVertex (ZMod 2) n)) :
    forgetPoint x n f.homotopyClass = Quotient.mk (cocycleSetoid X n) f.map := rfl

end HigherToposTheory.WielandTower
