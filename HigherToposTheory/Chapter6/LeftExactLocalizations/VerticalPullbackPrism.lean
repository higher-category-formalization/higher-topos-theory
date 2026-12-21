module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

public section

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

/-- Vertically paste along the two supplied pullbacks, with the outer and
lower rectangles and the actual right triangle prescribed. -/
theorem exists_verticalPullbackPrism_of_triangle {X : SSet.{u}} [X.Quasicategory]
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (T : (J : SSet.{u}) ⟶ X)
    (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hRow : SSet.ι₁ ≫ O = SSet.ι₁ ≫ R)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = leftCylinderEndpoint 1 I ≫ R)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = leftCylinderEndpoint 1 I ≫ O) :
    ∃ Q : (I : SSet.{u}) ⊗ J ⟶ X,
      (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q = R ∧
      (I ◁ stdSimplex.δ (1 : Fin 3)) ≫ Q = O ∧
      leftCylinderEndpoint 1 J ≫ Q = T ∧
      IsPullbackSquare ((I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q) := by
  let O' := (β_ (I : SSet.{u}) I).hom ≫ O
  let R' := (β_ (I : SSet.{u}) I).hom ≫ R
  have hEnd : leftCylinderEndpoint 1 I ≫ (β_ (I : SSet.{u}) I).hom = SSet.ι₁ := by
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  obtain ⟨P, hPR, hPO, hPT, hPL⟩ := exists_pullbackPrism_of_triangle O' R' T
    ((isPullbackSquare_swap R).2 hR)
    (by simpa only [O', R', ← Category.assoc, hEnd] using hRow)
    (by simpa only [R', ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint] using h₀)
    (by simpa only [O', ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint] using h₁)
  let Q := (β_ (I : SSet.{u}) J).hom ≫ P
  have hFace (k : Fin 3) : (I ◁ stdSimplex.δ.{u} k) ≫ Q =
      (β_ (I : SSet.{u}) I).hom ≫ (stdSimplex.δ k ▷ I) ≫ P := by
    dsimp only [Q]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rw [hFace]
    change (β_ (I : SSet.{u}) I).hom ≫ rightSquareInclusion ≫ P = R
    rw [hPR]
    simp only [R', SymmetricCategory.symmetry_assoc]
  · rw [hFace]
    change (β_ (I : SSet.{u}) I).hom ≫ outerSquareInclusion ≫ P = O
    rw [hPO]
    simp only [O', SymmetricCategory.symmetry_assoc]
  · dsimp only [Q]
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, hPT]
  · rw [hFace]
    exact (isPullbackSquare_swap _).2 (hPL.2 ((isPullbackSquare_swap O).2 hO))

end HigherToposTheory
