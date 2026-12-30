module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams

/-!
# Naturality of the original slice cones

Widening the degree bound of the semisimplicial slice restricts the original
comma cone with the larger bound to the original comma cone with the smaller
bound. Restricting a limit cone along a map of shapes corresponds, after
passing to opposites, to restricting the opposite cocone. The face boundary
chart is the widened chart of the closed face.
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal

private theorem rightSliceConeFunctor_widen {a b : ℕ} (h : a ≤ b) (m : ℕ) :
    Join.mapPair (𝟭 Point.{u}) (raisedFunctor.{u} (widenSlice h m)).op ⋙
        rightSliceConeFunctor (semiTruncatedInclusion b) ⦋m⦌ₛ =
      rightSliceConeFunctor (semiTruncatedInclusion a) ⦋m⦌ₛ := by
  refine CategoryTheory.Functor.hext (by rintro (x | x) <;> rfl) ?_
  rintro (x | x) (y | y) f
  · rfl
  · rfl
  · exact PEmpty.elim f
  · rfl

/-- Widening the degree bound restricts the original comma cone. -/
theorem leftCone_widen_originalSliceCone {X : SSet.{u}} {a b : ℕ} (h : a ≤ b) (m : ℕ)
    (U : SimplexIndex.{u} ⟶ X) :
    simplicialLeftConeFunctor.map (nerveMap (raisedFunctor.{u} (widenSlice h m)).op) ≫
        originalSliceCone b m U = originalSliceCone a m U := by
  have hc : simplicialLeftConeFunctor.map (nerveMap (raisedFunctor.{u} (widenSlice h m)).op) ≫
      rightSliceCone (semiTruncatedInclusion b) ⦋m⦌ₛ =
        rightSliceCone (semiTruncatedInclusion a) ⦋m⦌ₛ := by
    rw [rightSliceCone, rightSliceCone, ← rightSliceConeFunctor_widen h m]
    exact (joinNerveDiagram_precomp _ _).symm
  rw [originalSliceCone, originalSliceCone, ← Category.assoc, hc]

/-- Restricting a cone along a map of shapes is restriction of its opposite cocone. -/
theorem oppositeLimitConeDiagram_map {A B C : SSet.{u}} (f : A ⟶ B)
    (q : simplicialLeftCone B ⟶ C) :
    oppositeLimitConeDiagram (simplicialLeftConeFunctor.map f ≫ q) =
      restrictRightCone (opFunctor.map f) ≫ oppositeLimitConeDiagram q :=
  oppositeLimitConeDiagram_restrict f q

/-- The face boundary chart is the widened closed-face chart. -/
theorem faceBoundaryIso_hom_comp_le {k m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ)
    (hle : faceBoundary (topFace f) ≤ closedFace (topFace f)) :
    (faceBoundaryIso.{u} k f).hom ≫ Subcomplex.homOfLE hle =
      nerveMap (raisedFunctor.{u} (widenSlice (Nat.le_succ k) (k + 1))).op ≫
        (closedFaceIso.{u} k f).hom := by
  apply (cancel_mono (closedFace (topFace f)).ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, faceBoundaryIso_hom_ι, Category.assoc,
    closedFaceIso_hom_ι]
  rfl

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
