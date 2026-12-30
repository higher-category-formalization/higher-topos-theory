module

import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.GaloisConnection

/-! Doubling and halving on the natural numbers form an adjunction which is not an equivalence.
It is used as the change of target `f ⊣ g` in HTT Remark 5.2.6.4: composing the adjunction
`(d ↦ 2 * d) ⊣ (c ↦ c / 2)` with itself, the two routes around the left square give the
diagrams `(c, d) ↦ Map(2 * d, c / 2)` and `(c, d) ↦ Map(d, c / 2 / 2)`. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

namespace HigherToposTheory.Examples.AdjointFunctorPairings

private theorem gc : GaloisConnection (fun d : ℕ ↦ 2 * d) (fun c : ℕ ↦ c / 2) := by
  intro d c
  change 2 * d ≤ c ↔ d ≤ c / 2
  omega

private abbrev N : SSet.{0} := nerve ℕ
private abbrev double : N ⟶ N := nerveMap gc.monotone_l.functor
private abbrev half : N ⟶ N := nerveMap gc.monotone_u.functor

private theorem double_half : IsQuasicategoryLeftAdjoint double half :=
  isQuasicategoryLeftAdjoint_nerveMap gc.adjunction

/-- Halving identifies the vertices `0` and `1`, so the adjunction is not an isomorphism. -/
example : ¬ Function.Injective (half.app (op ⦋0⦌)) := by
  intro h
  have h₁ : (nerveEquiv (C := ℕ)).symm 0 = nerveEquiv.symm 1 := h (nerveEquiv.injective rfl)
  exact absurd (nerveEquiv.symm.injective h₁) (by decide)

/-- Halving, as a vertex of `Funᴿ(N, N)`. -/
private noncomputable def halfVertex : (FunRight N N : SSet.{0}) _⦋0⦌ :=
  ⟨(functorSimplicialSetVertexEquiv N N).symm half, (mem_funRight_iff _).2
    ⟨double, ((functorSimplicialSetVertexEquiv N N).apply_symm_apply half).symm ▸ double_half⟩⟩

/-- The first pairing sends halving to `(c, d) ↦ Map(d, c / 2)`. -/
example : functorSimplicialSetVertexEquiv _ _
    ((rightAdjointPairing N N).app (op ⦋0⦌) (ULift.up halfVertex)).val =
      mappingSpaceDiagram (snd N N.op) (fst N N.op ≫ half) :=
  (rightAdjointPairing_vertex halfVertex).trans (congrArg (fun m ↦ mappingSpaceDiagram _ (_ ≫ m))
    ((functorSimplicialSetVertexEquiv N N).apply_symm_apply half))

/-- The left square for doubling and halving, for every source `C`. -/
example (C : SSet.{0}) [C.Quasicategory] :
    AreHomotopic (rightAdjointPairing C N ≫ restrictBirepresentable double_half C)
      ((SSet.uliftFunctor.{1, 0}).map (composeRightAdjoint double_half C) ≫
        rightAdjointPairing C N) :=
  areHomotopic_rightAdjointPairing_restrictBirepresentable double_half

/-- Restricting the presheaf represented by `5` along doubling gives the one represented by `2`:
`2 * d ≤ 5` if and only if `d ≤ 2`. -/
example : AreHomotopic
    ((SSet.uliftFunctor.{1, 0}).map (opFunctor.map double) ≫
      printedYonedaPresheaf ((nerveEquiv (C := ℕ)).symm 5))
    (printedYonedaPresheaf ((nerveEquiv (C := ℕ)).symm 2)) := by
  have h : half.app (op ⦋0⦌) (nerveEquiv.symm 5) = (nerveEquiv (C := ℕ)).symm 2 :=
    nerveEquiv.injective rfl
  exact h ▸ double_half.areHomotopic_printedYonedaPresheaf (nerveEquiv.symm 5)

end HigherToposTheory.Examples.AdjointFunctorPairings
