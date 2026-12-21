module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

set_option backward.isDefEq.respectTransparency false in
/-- The Cartesian arrow-target lift of a given edge supplies a pullback
square with each of the original cospan legs as a literal boundary edge. -/
theorem exists_pullbackSquare_two_legs {X : SSet.{u}} [X.Quasicategory]
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (f g : (I : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) :
    ∃ P : (I : SSet.{u}) ⊗ I ⟶ X, IsPullbackSquare P ∧
      SSet.ι₁ ≫ P = f ∧ leftCylinderEndpoint 1 I ≫ P = g := by
  let e := curry (fst (I : SSet.{u}) Δ[0] ≫ f)
  have he : e ≫ arrowEndpoint X 1 = stdSimplex.δ (0 : Fin 2) ≫ g := by
    rw [show e = curry (fst (I : SSet.{u}) Δ[0] ≫ f) from rfl,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc]
    have hE : leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ≫ fst I Δ[0] =
        stdSimplex.δ (0 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst, stdSimplex.δ_zero_eq_const]
    rw [hE, h]
  obtain ⟨F, hLast, hTarget, hCart⟩ :=
    ((isCartesianFibration_arrowTarget_iff_cospanLimits (X := X)).2 hX).2 g e he
  have hF := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hCart
  refine ⟨uncurry F, ?_, ?_, ?_⟩
  · rw [IsPullbackSquare, pullbackChart, Category.assoc, ← arrowCoherentSquare_eq]
    exact hF
  · rw [← show arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
        SSet.ι₁ ≫ uncurry F from arrowClassEdge_eq F 0, hLast]
    change arrowVertexEquiv X (SSet.yonedaEquiv (curry (fst I Δ[0] ≫ f))) = f
    let point : (𝟙_ SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hp : point.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
    have he' : (unitHomEquiv _).symm (SSet.yonedaEquiv e) = point ≫ e := by
      apply (unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change _ = e.app (op ⦋0⦌) (point.app (op ⦋0⦌) PUnit.unit)
      rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
    change uncurry' ((unitHomEquiv _).symm (SSet.yonedaEquiv e)) = f
    rw [he', uncurry', uncurry_natural_left]
    dsimp only [e]
    rw [uncurry_curry]
    simp
  · rwa [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]

end HigherToposTheory
