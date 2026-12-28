module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Module.ZMod

/-!
# Linear squares on ordinary mod-two cohomology

The target of the comparison from pointed classes carries the additive
Steenrod squares on all small simplicial sets. We package identity and
instability here, leaving the Adem relations separate.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod WielandUnstableSquares

/-- Negation on the homotopy quotient is definitionally the identity.
Keep this module structure local to allow other presentations on the cyclic nerve. -/
@[instance_reducible] def ordinaryModule (X : SSet.{0}) (n : ℕ) : Module (ZMod 2) (Mod2Cohomology X n) :=
  AddCommGroup.zmodModule fun x => by
    rw [two_smul]
    exact neg_add_cancel x

attribute [local instance] ordinaryModule

/-- Ordinary cohomology with its linear Steenrod squares. -/
def ordinarySquares (X : SSet.{0}) : SquareAction where
  grade := Mod2Cohomology X
  sq i n := (mod2CohomologySq X i n).toZModLinearMap 2
  sq_zero := mod2CohomologySq_zero X
  unstable := fun h x => mod2CohomologySq_of_gt X h x

theorem ordinarySquares_grade (X : SSet.{0}) (n : ℕ) :
    (ordinarySquares X).grade n = Mod2Cohomology X n := rfl

theorem ordinarySquares_sq (X : SSet.{0}) (i n : ℕ) (x : Mod2Cohomology X n) :
    (ordinarySquares X).sq i n x = mod2CohomologySq X i n x := rfl

theorem ordinarySquares_sq_add (X : SSet.{0}) (i n : ℕ) (x y : Mod2Cohomology X n) :
    (ordinarySquares X).sq i n (x + y) =
      (ordinarySquares X).sq i n x + (ordinarySquares X).sq i n y :=
  map_add (mod2CohomologySq X i n) x y

end HigherToposTheory.WielandTower
