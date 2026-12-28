module

public import HigherToposTheory.Chapter7.WielandStrictTranslation

/-!
# Transitivity of cocycle translations on coboundary fibers
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Any two cochains over the same coboundary differ by a cocycle. -/
theorem exists_shiftCo {n : ℕ} (i : SimplexCategoryᵒᵖ)
    (x y : (cochains (ZMod 2) n).obj i)
    (h : (coboundaryToCocycles (ZMod 2) n).app i x =
      (coboundaryToCocycles (ZMod 2) n).app i y) :
    ∃ c : (EM n).obj i, (shiftCo n).app i (x, c) = y := by
  let e := yonedaEquiv (X := i.unop) (F := cochains (ZMod 2) n)
  obtain ⟨c, hc⟩ := exists_cycle_of_same_boundary (e.symm x) (e.symm y) (by
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, show yonedaEquiv (e.symm x) = x from e.apply_symm_apply x,
      show yonedaEquiv (e.symm y) = y from e.apply_symm_apply y] using h)
  have he := congrArg e hc
  change (yonedaEquiv c).val = e (coSum (e.symm x) (e.symm y)) at he
  refine ⟨yonedaEquiv c, Subtype.ext ?_⟩
  change x.val + (yonedaEquiv c).val.val = y.val
  rw [he]
  change x.val + ((e (e.symm x)).val + (e (e.symm y)).val) = y.val
  rw [e.apply_symm_apply, e.apply_symm_apply, ← add_assoc]
  funext α
  simp only [Pi.add_apply, zmod2_add_self, zero_add]

end HigherToposTheory.WielandTower
