module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates

public section

open CategoryTheory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "K" => Λ[2, 2]

/-- Evaluation on both original legs detects a map of the cospan with any
two cylinder coordinates. -/
theorem cospanDoubleCylinder_hom_ext {X : SSet.{u}}
    {F G : ((K : SSet.{u}) ⊗ I) ⊗ I ⟶ X}
    (h₀ : ((SSet.horn₂₂.ι₀₂ ▷ I) ▷ I) ≫ F = ((SSet.horn₂₂.ι₀₂ ▷ I) ▷ I) ≫ G)
    (h₁ : ((SSet.horn₂₂.ι₁₂ ▷ I) ▷ I) ≫ F = ((SSet.horn₂₂.ι₁₂ ▷ I) ▷ I) ≫ G) : F = G :=
  ((SSet.horn₂₂.isPushout.map (tensorRight (I : SSet.{u}))).map (tensorRight I)).hom_ext h₀ h₁

/-- Two coherent leg homotopies with a common target glue over the actual
cospan, retaining both maps. -/
theorem exists_cospanDoubleCylinder {X : SSet.{u}}
    (F G : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ X)
    (h : ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ F =
      ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ G) :
    ∃ H : ((K : SSet.{u}) ⊗ I) ⊗ I ⟶ X,
      ((SSet.horn₂₂.ι₀₂ ▷ I) ▷ I) ≫ H = F ∧
      ((SSet.horn₂₂.ι₁₂ ▷ I) ▷ I) ≫ H = G := by
  let P := (SSet.horn₂₂.isPushout.map (tensorRight (I : SSet.{u}))).map (tensorRight I)
  exact ⟨P.desc F G h, P.inl_desc _ _ _, P.inr_desc _ _ _⟩

/-- Evaluation on both original legs detects a map of the cospan cylinder. -/
theorem cospanCylinder_hom_ext {X : SSet.{u}} {F G : (K : SSet.{u}) ⊗ I ⟶ X}
    (h₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ F = (SSet.horn₂₂.ι₀₂ ▷ I) ≫ G)
    (h₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ F = (SSet.horn₂₂.ι₁₂ ▷ I) ≫ G) : F = G :=
  (SSet.horn₂₂.isPushout.map (tensorRight (I : SSet.{u}))).hom_ext h₀ h₁

end HigherToposTheory
