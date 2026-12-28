module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
public import HigherToposTheory.Chapter7.WielandEMPositive
import HigherToposTheory.Chapter7.WielandEMTranslate

/-!
# Pointed primitives for zero operations

For the descent test in HTT Warning 7.2.2.31, express vanishing at the
basepoint by precomposition with the zero endomorphism of the source.
-/

@[expose] public noncomputable section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed operation represents zero exactly when it has a primitive
that sends the zero cocycle to the zero cochain. -/
theorem pointRep_zero_iff_primitive {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1)) :
    pointRep _ f hf = 0 ↔ ∃ a : EM (n + 1) ⟶ cochains (ZMod 2) k,
      emZero (X := EM (n + 1)) (n + 1) ≫ a = coZero k ∧
      a ≫ coboundaryToCocycles (ZMod 2) k = f := by
  rw [pointRep_eq_zero_iff, relCylinder_iff_emZero_emAdd, emAdd_emZero,
    relCylinder_emZero_succ_iff, Subcomplex.ofSimplex_ι]
  let z := zeroVertex (ZMod 2) (n + 1)
  refine exists_congr fun a => and_congr_left fun _ => ?_
  constructor
  · intro h
    exact congrArg ((SSet.const ⟨z, Subcomplex.mem_ofSimplex_obj z⟩ :
      EM (n + 1) ⟶ Subcomplex.ofSimplex z) ≫ ·) h
  · intro h
    exact congrArg ((Subcomplex.ofSimplex z).ι ≫ ·) h

end HigherToposTheory.WielandTower
