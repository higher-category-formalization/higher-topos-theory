module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Translation of relative cylinders in mod-two Eilenberg–MacLane spaces

For the tower argument in HTT Warning 7.2.2.31, adding the first endpoint
reduces the comparison of two cocycles to a relative nullhomotopy.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ} {A : X.Subcomplex} {f g : X ⟶ EM m}

private theorem RelCylinder.translate (h : RelCylinder A f g) (k : X ⟶ EM m) :
    RelCylinder A (emAdd k f) (emAdd k g) := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  refine ⟨emAdd (fst _ _ ≫ k) H, ?_, ?_, ?_⟩
  · rw [comp_emAdd, ι₀_fst_assoc, h₀]
  · rw [comp_emAdd, ι₁_fst_assoc, h₁]
  · rw [comp_emAdd, whiskerRight_fst_assoc, hA, comp_emAdd A.ι, comp_emAdd]

/-- Translation by the first endpoint takes the common restriction on `A`
to zero. Over `ZMod 2` the same translation recovers the original cylinder. -/
theorem relCylinder_iff_emZero_emAdd :
    RelCylinder A f g ↔ RelCylinder A (emZero m) (emAdd f g) := by
  constructor
  · intro h
    simpa only [emAdd_self] using h.translate f
  · intro h
    simpa only [emAdd_emZero, emAdd_left_cancel] using h.translate f

end HigherToposTheory.WielandTower
