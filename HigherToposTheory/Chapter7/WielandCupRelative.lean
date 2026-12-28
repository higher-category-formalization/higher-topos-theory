module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Relative homotopies of cup products

For the generated classes in HTT Warning 7.2.2.31, we can change both cocycle
representatives while keeping their restrictions to a subcomplex fixed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The pointwise Alexander–Whitney product commutes with pullback. -/
theorem precomp_cup {X Y : SSet.{0}} {p q : ℕ} (a : Y ⟶ X) (f : X ⟶ EM p) (g : X ⟶ EM q) :
    a ≫ cupKCocycles f g = cupKCocycles (a ≫ f) (a ≫ g) := rfl

/-- Taking the cup product on the common cylinder preserves stationarity on `A`. -/
theorem cup_relative {X : SSet.{0}} {p q : ℕ} {f f₂ : X ⟶ EM p} {g g₂ : X ⟶ EM q}
    {A : X.Subcomplex} (hf : RelCylinder A f f₂) (hg : RelCylinder A g g₂) :
    RelCylinder A (cupKCocycles f g) (cupKCocycles f₂ g₂) := by
  obtain ⟨F, hF₀, hF₁, hFA⟩ := hf
  obtain ⟨G, hG₀, hG₁, hGA⟩ := hg
  refine ⟨cupKCocycles F G, ?_, ?_, ?_⟩
  · rw [precomp_cup, hF₀, hG₀]
  · rw [precomp_cup, hF₁, hG₁]
  · simp only [precomp_cup, hFA, hGA]

end HigherToposTheory.WielandTower
