module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CospanCylinderGluing

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory


local notation "I" => Δ[1]
local notation "K" => Λ[2, 2]

set_option backward.isDefEq.respectTransparency false in
/-- When the given base cylinder is the specified leaf triangle on its
moving leg and the stationary cylinder on the other leg, there is a
comparison of the actual supplied Book cones over that cylinder. Its apex
edge is the original pullback comparison. -/
theorem exists_leafConeComparison {X : SSet.{u}} [X.Quasicategory]
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (T : (Δ[2] : SSet.{u}) ⟶ X)
    (S : (K : SSet.{u}) ⊗ I ⟶ X)
    (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hCol : leftCylinderEndpoint 1 I ≫ O = leftCylinderEndpoint 1 I ≫ R)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O)
    (hS₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ S = fst I I ≫ leftCylinderEndpoint 1 I ≫ R)
    (hS₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ S = leafComparisonLegClock ≫ T) :
    ∃ (C : simplicialJoin (Δ[0] : SSet.{u}) K ⊗ I ⟶ X) (D : (I : SSet.{u}) ⊗ I ⟶ X),
      SSet.ι₀ ≫ C = horn22LeftConeIsoSquare.hom ≫ O ∧
      SSet.ι₁ ≫ C = horn22LeftConeIsoSquare.hom ≫ R ∧
      (simplicialJoinInr (Δ[0] : SSet.{u}) K ▷ I) ≫ C = S ∧
      IsPullbackSquare D ∧
      IntervalCorrespondence.intervalEdge ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ≫ C = SSet.ι₀ ≫ D ∧
      SSet.ι₁ ≫ D = stdSimplex.δ (2 : Fin 3) ≫ T := by
  obtain ⟨F, D, hF₀, hF₁, hMove, hFix, hD, hA, hUnit⟩ :=
    exists_leafPullbackComparison O R T hO hR hCol h₀ h₁
  let chart := horn22LeftConeIsoSquare.{u}.hom
  have he : IntervalCorrespondence.intervalEdge
       ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫
       (chart ▷ I) = IntervalCorrespondence.intervalEdge leafComparisonApex := by
    have hx : chart.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        leafComparisonApex := by
      have hh := congrArg SSet.yonedaEquiv bookCospanApexInSquare.{u}
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at hh
      have hp : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans ((Fin.eq_zero _).symm))
      change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ chart) = _ at hh
      simpa only [← hp, ← SSet.yonedaEquiv_comp, Category.id_comp] using hh
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp, hx]
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_snd, lift_snd]
  refine ⟨(chart ▷ I) ≫ F, D, ?_, ?_, ?_, hD, ?_, hUnit⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hF₀]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hF₁]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc]
    change (bookCospanInSquare ▷ I) ≫ F = S
    apply cospanCylinder_hom_ext
    · rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_first, hFix, hS₀]
    · rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_second, hMove, hS₁]
  · rw [← Category.assoc, he, hA]

end HigherToposTheory
