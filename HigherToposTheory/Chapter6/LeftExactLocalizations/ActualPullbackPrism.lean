module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.StageAssembly
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint
    ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

/-- Regard the horizontal coordinate as the parameter of an arrow diagram. -/
noncomputable def horizontalArrowDiagram {A X : SSet.{u}} (P : A ⊗ I ⟶ X) :
    A ⟶ (ihom I).obj X :=
  curry ((β_ I A).hom ≫ P)

theorem uncurry_horizontalArrowDiagram {A X : SSet.{u}} (P : A ⊗ I ⟶ X) :
    (β_ A I).hom ≫ uncurry (horizontalArrowDiagram P) = P := by
  rw [horizontalArrowDiagram, uncurry_curry, SymmetricCategory.symmetry_assoc]

theorem horizontalArrowDiagram_comp {A B X : SSet.{u}} (k : A ⟶ B)
    (P : B ⊗ I ⟶ X) :
    horizontalArrowDiagram ((k ▷ I) ≫ P) = k ≫ horizontalArrowDiagram P := by
  apply uncurry_injective
  rw [horizontalArrowDiagram, uncurry_curry, uncurry_natural_left, horizontalArrowDiagram,
    uncurry_curry, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]

theorem horizontalArrowDiagram_endpoint_one {A X : SSet.{u}} (P : A ⊗ I ⟶ X) :
    horizontalArrowDiagram P ≫ arrowEndpoint X 1 = SSet.ι₁ ≫ P := by
  rw [horizontalArrowDiagram, curry_arrowEndpoint, ← Category.assoc]
  rw [← ι₁_braiding_eq_leftCylinderEndpoint]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc]

theorem horizontalArrowDiagram_endpoint_zero {A X : SSet.{u}} (P : A ⊗ I ⟶ X) :
    horizontalArrowDiagram P ≫ arrowEndpoint X 0 = SSet.ι₀ ≫ P := by
  rw [horizontalArrowDiagram, curry_arrowEndpoint, ← Category.assoc]
  rw [← ι₀_braiding_eq_leftCylinderEndpoint]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem isPullbackSquare_swap {X : SSet.{u}} (P : I ⊗ I ⟶ X) :
    IsPullbackSquare ((β_ I I).hom ≫ P) ↔ IsPullbackSquare P := by
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ (β_ I I).hom ≫ P) ↔
    IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ P)
  have h := (isLimitDiagram_iff_of_iso horn22Flip (cospanConeProductIso.hom ≫ P)).symm
  change IsLimitDiagram
    ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 Δ[0] ×ₘ horn22Flip.hom)) ≫ cospanConeProductIso.hom ≫ P) ↔
    IsLimitDiagram (cospanConeProductIso.hom ≫ P) at h
  rw [← Category.assoc, cospanConeProductIso_flip, Category.assoc] at h
  have he : horn22LeftConeIsoSquare.{u}.hom ≫ (β_ I I).hom = cospanConeProductIso.hom := by
    rw [pullbackChart, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  conv_lhs => rw [← Category.assoc, he]
  conv_rhs => rw [pullbackChart, Category.assoc]
  exact h.symm

theorem isCartesianEdge_horizontalArrowDiagram_iff {X : SSet.{u}} [X.Quasicategory]
    (P : I ⊗ I ⟶ X) :
    IsCartesianEdge (arrowEndpoint X 1) (horizontalArrowDiagram P) ↔ IsPullbackSquare P := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, arrowCoherentSquare_eq,
    horizontalArrowDiagram, uncurry_curry, ← Category.assoc, ← pullbackChart]
  exact isPullbackSquare_swap P

private theorem horizontalArrowDiagram_finish {X : SSet.{u}} (P : I ⊗ I ⟶ X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      horizontalArrowDiagram P)) =
    leftCylinderEndpoint 1 I ≫ P := by
  rw [arrowClassEdge_eq]
  change SSet.ι₁ ≫ uncurry (horizontalArrowDiagram P) = _
  rw [horizontalArrowDiagram, uncurry_curry, ← Category.assoc,
    ι₁_braiding_eq_leftCylinderEndpoint]

/-- Fill a pullback prism with a prescribed bottom triangle and prescribed
outer and right squares. The resulting left face is a pullback whenever the
supplied outer square is a pullback. -/
theorem exists_pullbackPrism_of_triangle {X : SSet.{u}} [X.Quasicategory]
    (O R : I ⊗ I ⟶ X) (T : (Δ[2] : SSet.{u}) ⟶ X)
    (hR : IsPullbackSquare R)
    (hCol : leftCylinderEndpoint 1 I ≫ O = leftCylinderEndpoint 1 I ≫ R)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O) :
    ∃ P : (Δ[2] : SSet.{u}) ⊗ I ⟶ X,
      rightSquareInclusion ≫ P = R ∧ outerSquareInclusion ≫ P = O ∧
        SSet.ι₁ ≫ P = T ∧ (IsPullbackSquare (leftSquareInclusion ≫ P) ↔ IsPullbackSquare O) := by
  let f := horizontalArrowDiagram O
  let g := horizontalArrowDiagram R
  have hfg : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv X).injective
    change _ = arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram R))
    rw [horizontalArrowDiagram_finish, horizontalArrowDiagram_finish]
    exact hCol
  obtain ⟨U, hU₀, hU₁, hU⟩ := ((isCartesianEdge_horizontalArrowDiagram_iff R).2 hR).exists_triangle f hfg T
    (by rwa [horizontalArrowDiagram_endpoint_one]) (by rwa [horizontalArrowDiagram_endpoint_one])
  let P := (β_ (Δ[2] : SSet.{u}) I).hom ≫ uncurry U
  have hP : horizontalArrowDiagram P = U := by
    dsimp only [horizontalArrowDiagram, P]
    rw [SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hRight : rightSquareInclusion ≫ P = R := by
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ P) = horizontalArrowDiagram R := by
      change horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ I) ≫ P) = _
      rw [horizontalArrowDiagram_comp, hP, hU₀]
    rw [← uncurry_horizontalArrowDiagram (rightSquareInclusion ≫ P), he,
      uncurry_horizontalArrowDiagram]
  have hOuter : outerSquareInclusion ≫ P = O := by
    have he : horizontalArrowDiagram (outerSquareInclusion ≫ P) = horizontalArrowDiagram O := by
      change horizontalArrowDiagram ((stdSimplex.δ (1 : Fin 3) ▷ I) ≫ P) = _
      rw [horizontalArrowDiagram_comp, hP, hU₁]
    rw [← uncurry_horizontalArrowDiagram (outerSquareInclusion ≫ P), he,
      uncurry_horizontalArrowDiagram]
  refine ⟨P, hRight, hOuter, ?_, ?_⟩
  · rwa [← horizontalArrowDiagram_endpoint_one, hP]
  · rw [← hOuter]
    exact isPullbackSquare_left_iff_outer_of_right P (hRight.symm ▸ hR)

end HigherToposTheory
