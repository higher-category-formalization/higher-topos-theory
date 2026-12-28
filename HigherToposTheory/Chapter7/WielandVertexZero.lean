module

public import HigherToposTheory.Chapter7.WielandVertexPoint
import HigherToposTheory.Chapter7.WielandVertexGen

/-!
# Filling degree-zero operations that vanish at the point
-/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

/-- A degree-zero operation vanishing at the point is a boundary.
Take a natural primitive of its value on `1` and extend linearly. -/
theorem zeroFill (z : R ⟶ complex.X 0) (hz : pt z = 0) :
    ∃ y : R ⟶ complex.X 1, y ≫ complex.d 1 0 = z := by
  let a : Obj 0 := z (1 : ZMod 2)
  obtain ⟨h, hn, he⟩ := onGen a.val a.property.1 hz a.property.2
  let b : Obj 1 := ⟨h, hn, fun e => by omega⟩
  have hb : diff 0 b = a := Subtype.ext he
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (Obj 1) b), ?_⟩
  rw [complex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change diff 0 ((1 : ZMod 2) • b) = a
  rw [one_smul, hb]

end HigherToposTheory.WielandTower.FourOp.Primitive
