module

public import HigherToposTheory.Chapter7.WielandPrimitivePositive

/-!
# Filling positive cycles in the complex of natural four-output operations
-/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

/-- Evaluate a cycle on the generator of the free rank-one module, take a
natural primitive, and extend it linearly to fill the original cycle. -/
theorem fill (n : ℕ) (z : R ⟶ complex.X (n+1)) (hz : z ≫ complex.d (n+1) n = 0) :
    ∃ y : R ⟶ complex.X (n+2), y ≫ complex.d (n+2) (n+1) = z := by
  rw [complex_d] at hz
  let a : Obj (n+1) := z (1 : ZMod 2)
  have e : diff n a = 0 :=
    congrArg (fun f : R ⟶ Obj n => f (1 : ZMod 2)) hz
  have c : bd a.val = 0 := by
    rw [← diff_val n a, e]
    rfl
  obtain ⟨h, hn, he⟩ := positive n a.val a.property.1 c
  let b : Obj (n+2) := ⟨h, hn, fun e => by omega⟩
  have hb : diff (n+1) b = a := Subtype.ext he
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (Obj (n+2)) b), ?_⟩
  rw [complex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change diff (n+1) ((1 : ZMod 2) • b) = a
  rw [one_smul, hb]

end HigherToposTheory.WielandTower.FourOp.Primitive
