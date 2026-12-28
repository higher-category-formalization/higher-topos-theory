module

public import HigherToposTheory.Chapter7.WielandVertexZero

/-!
# Filling differences at the vertex of the operation complex
-/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

/-- Over `ZMod 2` the difference of two operations agreeing at the point
is their sum, which admits a natural primitive. -/
theorem difference (x y : R ⟶ complex.X 0) (e : pt x = pt y) :
    ∃ z : R ⟶ complex.X 1, z ≫ complex.d 1 0 = x + y := by
  apply zeroFill
  rw [pt_add, e, ZModModule.add_self]

/-- Pointwise invariance of the prescribed vertex supplies the primitives
for its translates required by the shuffle extension. -/
theorem vertex (ρ : Exchange.S → (complex ⟶ complex))
    (d : R ⟶ complex.X 0) (fixpt : ∀ g, pt (d ≫ (ρ g).f 0) = pt d) :
    ∀ g, ∃ y : R ⟶ complex.X 1, y ≫ complex.d 1 0 = d ≫ (ρ g).f 0 + d :=
  fun g => difference _ _ (fixpt g)

end HigherToposTheory.WielandTower.FourOp.Primitive
