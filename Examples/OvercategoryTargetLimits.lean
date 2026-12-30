module

import HigherToposTheory.Chapter2.OvercategoryTargetLimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# A target pullback with two different marked endpoints

The target is the ordinary product of two intervals. Its marked point
projects to opposite endpoints in the two factors. The square below
keeps both projections rather than only the isomorphism class of the product.
-/

open CategoryTheory Limits HigherToposTheory
noncomputable section
namespace HigherToposTheory.Examples.OvercategoryTargetLimits

open scoped Simplicial
section
  private abbrev P := (Δ[0] : SSet.{0})
  private abbrev I := (Δ[1] : SSet.{0})
  private abbrev t : I ⟶ P := SSet.stdSimplex.isTerminalObj₀.from _
  private abbrev e₀ : P ⟶ I := SSet.stdSimplex.δ 0
  private abbrev e₁ : P ⟶ I := SSet.stdSimplex.δ 1
  private abbrev p : P ⟶ pullback t t :=
    pullback.lift e₀ e₁ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  private abbrev l₀ : Under.mk p ⟶ Under.mk e₀ :=
    Under.homMk (pullback.fst t t) (pullback.lift_fst _ _ _)
  private abbrev l₁ : Under.mk p ⟶ Under.mk e₁ :=
    Under.homMk (pullback.snd t t) (pullback.lift_snd _ _ _)
  private abbrev r₀ : Under.mk e₀ ⟶ Under.mk (𝟙 P) :=
    Under.homMk t (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  private abbrev r₁ : Under.mk e₁ ⟶ Under.mk (𝟙 P) :=
    Under.homMk t (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  example :
      IsPullback ((overcategoryInTarget P).map l₀) ((overcategoryInTarget P).map l₁)
        ((overcategoryInTarget P).map r₀) ((overcategoryInTarget P).map r₁) :=
    overcategoryInTarget_isPullback_of_forget (IsPullback.of_hasPullback t t)
end

end HigherToposTheory.Examples.OvercategoryTargetLimits
end
