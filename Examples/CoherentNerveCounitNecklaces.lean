module

import HigherToposTheory.Chapter1.CoherentNerveCounitNecklaces
import HigherToposTheory.Chapter1.NerveOuterHorns
import Mathlib.CategoryTheory.SingleObj

/-!
# An enriched arrow with a singular, non-Kan mapping simplicial set

In the one-object category of the multiplicative monoid of natural numbers,
zero is a nonidentity loop without a right inverse. Its nerve supplies an
example outside both the fibrant and nonsingular walking-arrow comparisons.
-/

open CategoryTheory HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

namespace CounitNecklaceExample

private abbrev star := SingleObj.star ℕ
private abbrev zeroLoop : star ⟶ star := (0 : ℕ)
private abbrev K := nerve (SingleObj ℕ)

private theorem notKan : ¬ K.KanComplex := by
  intro h
  obtain ⟨g, hg⟩ := (nerve_outerTwoHornFilling_iff_triangle (SingleObj ℕ)).mp
    (fun f ↦ by obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling f; exact ⟨g, hg.symm⟩) (𝟙 star) zeroLoop
  change 0 * (show ℕ from g) = 1 at hg
  simp at hg

private theorem singular : ¬ K.Nonsingular := by
  intro h
  let e := (nerve.edgeMk zeroLoop).edge
  have he : e ∈ K.nonDegenerate 1 := by
    change e ∉ K.degenerate 1
    rw [degenerate_eq_iUnion_range_σ]
    intro hd
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp hd
    obtain rfl : i = 0 := Fin.eq_zero i
    have h₀ := congrArg (fun p : ComposableArrows (SingleObj ℕ) 1 ↦
      (show ℕ from p.map' 0 1)) hx
    have hx' : x = ComposableArrows.mk₀ star := ComposableArrows.ext₀ rfl
    rw [hx'] at h₀
    exact Nat.one_ne_zero h₀
  have := Nonsingular.mono' _ he
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have heq := (cancel_mono _).mp hδ
  exact Fin.zero_ne_one (SimplexCategory.δ_injective (stdSimplex.fullyFaithful.map_injective heq))

example : ¬ K.KanComplex ∧ ¬ K.Nonsingular ∧
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj K)) :=
  ⟨notKan, singular, coherentNerveCounit_isGeometricEquivalence_unrestricted _⟩

end CounitNecklaceExample
