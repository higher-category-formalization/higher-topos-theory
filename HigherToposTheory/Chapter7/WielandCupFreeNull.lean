module

public import HigherToposTheory.Chapter7.WielandCupAnnihilation
public import HigherToposTheory.Chapter7.WielandCupRelative

/-!
# A relative nullhomotopy of a cup product

For cohomology suspension in HTT Warning 7.2.2.31, the first factor vanishes
on the sides of the loop cylinder. This keeps the product zero there while
the second factor varies through a free homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Cupping with a cocycle that vanishes on `A` turns a free nullhomotopy
of the second factor into a nullhomotopy relative to `A`. -/
theorem cup_free_null {X : SSet.{0}} {p q : ℕ} (A : X.Subcomplex)
    (u : X ⟶ EM p) (v : X ⟶ EM q) (hu : A.ι ≫ u = emZero p)
    (hv : RelCylinder ⊥ (emZero q) v) :
    RelCylinder A (emZero (p + q)) (cupKCocycles u v) := by
  obtain ⟨V, h₀, h₁, _⟩ := hv
  refine ⟨cupKCocycles (fst _ _ ≫ u) V, ?_, ?_, ?_⟩
  · rw [precomp_cup, h₀, cup_zero_right]
  · rw [precomp_cup, ι₁_fst_assoc, h₁]
  · simp only [precomp_cup, whiskerRight_fst_assoc, hu, comp_emZero, cup_zero_left]

end HigherToposTheory.WielandTower
