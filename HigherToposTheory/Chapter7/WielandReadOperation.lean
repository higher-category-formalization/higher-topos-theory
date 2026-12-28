module

public import HigherToposTheory.Chapter7.WielandOperationFamily
public import HigherToposTheory.Chapter7.WielandReadFree

/-!
# Reading cyclic coefficients after a family of operations

This supplies the coefficient comparison in `MatrixAction` for a product map
assembled from realizations of homogeneous vectors.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- If the input class reads a cochain on generators, its image reads the same cochain
on the realized vectors in all degrees above the shift. -/
theorem readsOn_gemLift {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j))
    (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
    (hq : ∀ j, Realizes d t (e j) (v j) (q j))
    (a : PClass b2 (gemPoint (fun i => d i - t)))
    (b : (freeOn d).Hom (positivePolynomialTensor (single t)))
    (h : Reads d t (cyclicClassEquiv (fun i => d i - t) a) b) :
    ReadsOn d e t v (cyclicClassEquiv (fun j => e j - t)
      (pushClass (gemLift (fun j => e j - t) q) (realizes_gemLift_point d e t v q hq) a)) b := by
  intro j hj
  have hc := cyclicClassEquiv_gemLift d e t v q hq (cyclicClassEquiv (fun i => d i - t) a) j
  rw [Equiv.symm_apply_apply] at hc
  rw [hc, ← shiftCoordinate_eval t (e j) hj, opValue, Equiv.apply_symm_apply, h.tuple_map]

end HigherToposTheory.WielandTower
