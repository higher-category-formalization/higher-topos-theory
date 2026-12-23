module

import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms

/-! Narrow-import regression test for
`HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms`
(HTT Proposition 6.4.4.7, Hub `#3994` / `#3940`). -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.TruncatedSubcategoryLocalMorphisms
open scoped Simplicial

universe u

/-- Multi-step narrow-import check 1: for any quasicategory `C` with finite limits and any `n : ℕ`,
combining `isCartesianFibration_truncatedArrowClassTarget`, `truncatedArrowClassPullbackIso_sub_two`,
and `truncatedArrowClassPullbackIso_hom_snd` shows that `O_C^{(n-2)} ⟶ C` is a Cartesian fibration
and that the target projection on the pullback `O_C^{(n-2)} ×_C τ≤n C` agrees with
`arrowClassTarget` on `O_{τ≤n C}^{(n-2)}` after precomposing with the inverse isomorphism. -/
example {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) (n : ℕ) :
    letI : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    IsCartesianFibration (arrowClassTarget (truncatedArrowClass ((n : ℤ) - 2) C)) ∧
      (truncatedArrowClassPullbackIso_sub_two hC n).inv ≫
          arrowClassTarget
            (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) C : SSet.{u})) =
        pullback.snd (arrowClassTarget (truncatedArrowClass ((n : ℤ) - 2) C))
          (truncatedObjects (n : ℤ) C).ι := by
  let : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨isCartesianFibration_truncatedArrowClassTarget ((n : ℤ) - 2) C hC, ?_⟩
  rw [← truncatedArrowClassPullbackIso_hom_snd hC (by omega : (n : ℤ) - 2 ≤ (n : ℤ)),
    ← Category.assoc]
  change ((truncatedArrowClassPullbackIso hC (by omega : (n : ℤ) - 2 ≤ (n : ℤ))).inv ≫
      (truncatedArrowClassPullbackIso hC (by omega : (n : ℤ) - 2 ≤ (n : ℤ))).hom) ≫ _ = _
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Multi-step narrow-import check 2 (non-tautological sharper truncation descent):
for any quasicategory `C` with finite limits, any ambient truncation degree `n : ℤ`, and any
sharper degree `m : ℤ` with `k ≤ m`, chaining `isTruncatedMorphism_truncatedObjects_iff` with
`isTruncatedObject_source_of_isTruncatedMorphism` deduces `IsTruncatedObject m x.val` whenever
`y.val` is `m`-truncated and `f : Edge x y` is `k`-truncated in `τ≤n C`. -/
example {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) {k m n : ℤ}
    (hkm : k ≤ m) {x y : (truncatedObjects n C : SSet.{u}) _⦋0⦌}
    (hy : IsTruncatedObject m y.val) (f : SSet.Edge x y)
    (hf : letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
      IsTruncatedMorphism k f) :
    IsTruncatedObject m x.val :=
  isTruncatedObject_source_of_isTruncatedMorphism hkm hy
    ((isTruncatedMorphism_truncatedObjects_iff hC f).1 hf)

example : List Lean.Name := [
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isTruncatedObject_source_of_isTruncatedMorphism,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isTruncatedObject_source_of_isTruncatedMorphism_sub_two,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.overcategorySourceProperty,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.simplicialOvercategoryFullSubcategoryIso,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isTruncatedMorphism_of_fullSubcategory,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isTruncatedMorphism_truncatedObjects_iff,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClass,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isPullbackStableArrowClass_truncatedArrowClass,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isCartesianFibration_truncatedArrowClassTarget,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.isRightFibration_truncatedArrowClassPullbackTarget,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso_hom_snd,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso_hom_snd_assoc,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso_hom_fst_ι,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso_hom_fst_ι_assoc,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassCartPullbackIso,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassCartPullbackIso_hom_snd,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassCartPullbackIso_hom_snd_assoc,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassFiberIso,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassCartFiberIso,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassPullbackIso_sub_two,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.truncatedArrowClassCartPullbackIso_sub_two,
  ``HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsInfinityTopos.truncatedArrowClass_sub_two_pullback]
