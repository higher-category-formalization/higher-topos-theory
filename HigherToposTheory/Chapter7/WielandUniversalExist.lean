module

public import HigherToposTheory.Chapter7.WielandUniversalPrimitive
import HigherToposTheory.Chapter7.WielandEMPositive

/-!
# Pointed primitives on the universal cochain space

For the suspension kernel in HTT Warning 7.2.2.31, contract the cochain
space relative to its zero vertex and apply the pointed operation after
the universal coboundary.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The pullback of a pointed operation along the universal coboundary
admits a primitive fixing zero. -/
theorem exists_universal_primitive {n k : ℕ} (f : EM (n + 1) ⟶ EM (k + 1))
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1)) :
    ∃ u, UniversalPrimitive f u := by
  let z := (zeroVertex (ZMod 2) n).val
  let A := Subcomplex.ofSimplex z
  have h := (relCylinder_coZero A (𝟙 (cochains (ZMod 2) n)) (by
    rw [Category.comp_id, Subcomplex.ofSimplex_ι]
    rfl)).postcomp (coboundaryToCocycles (ZMod 2) n ≫ f)
  rw [Category.id_comp, ← Category.assoc, coZero_comp_coboundary,
    emZero, SSet.const_comp, hf] at h
  obtain ⟨u, hu, hb⟩ := (relCylinder_emZero_succ_iff A _).mp h
  refine ⟨u, ?_, hb⟩
  rw [Subcomplex.ofSimplex_ι] at hu
  exact congrArg ((SSet.const ⟨z, Subcomplex.mem_ofSimplex_obj z⟩ :
    cochains (ZMod 2) n ⟶ A) ≫ ·) hu

end HigherToposTheory.WielandTower
