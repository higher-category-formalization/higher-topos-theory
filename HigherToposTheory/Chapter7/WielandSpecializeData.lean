module

public import HigherToposTheory.Chapter7.WielandLiftBase
public import HigherToposTheory.Chapter7.WielandPrimitiveConsumer
public import HigherToposTheory.Chapter7.WielandSpecializeBase
public import HigherToposTheory.Chapter7.WielandSpecializePoint

/-!
# Filling the complementary shuffle orbits

Invariance at the point supplies the vertex primitives. In higher degrees
every cycle in the complex of natural four-output operations admits a primitive.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation

/-- Supply the action and both filling conditions for the shuffle extension. -/
noncomputable def Prescription.data (P : Prescription) : ShuffleLift.Data complex where
  ρ := rho
  one := rho_one
  mul := rho_mul
  D := P.D
  support := P.support
  boundary := P.boundary
  vertex := vertex_fill (P.D 0 0)
  fill := Primitive.fill

end HigherToposTheory.WielandTower.FourOp.Specialize
