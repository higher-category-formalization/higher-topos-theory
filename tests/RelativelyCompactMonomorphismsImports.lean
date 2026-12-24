module

import HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms

/-!
Import regression test for `HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms` (HTT Remark
6.4.1.8). The class of truncated relatively compact arrows and condition (5) of Theorem 6.4.1.5
are exposed with their defining statements, and `n - 2` is `-1` for `n = 1`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u v w

example {X : SSet.{u}} [X.Quasicategory] (k : ℤ) (κ : Cardinal.{v}) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedRelativelyCompactArrows.{u, v, w} X k κ ↔
      IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv f)) ∧
        IsRelativelyKappaCompact.{u, v, w} κ f :=
  Iff.rfl

example {X : SSet.{u + 1}} [X.Quasicategory] :
    SatisfiesTruncatedClassifierCriterion 1 X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
          IsNCategory 1 D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
        ∃ κ₀ : Cardinal.{u}, ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ → ∃ y : X _⦋0⦌,
          IsClassifyingObject (truncatedRelativelyCompactArrows.{u + 1, u, u} X (-1) κ) y :=
  Iff.rfl

example : List Lean.Name :=
  [ ``HigherToposTheory.IsRelativelyKappaCompact.isKappaCompactObject_source
  , ``HigherToposTheory.forall_monomorphism_isRelativelyKappaCompact_iff
  , ``HigherToposTheory.exists_forall_regular_isKappaCompactObject_of_monomorphism
  , ``HigherToposTheory.exists_forall_regular_monomorphism_isRelativelyKappaCompact
  , ``HigherToposTheory.exists_regularCardinal_gt_monomorphism_isRelativelyKappaCompact
  , ``HigherToposTheory.forall_monomorphism_isRelativelyKappaCompact_of_le
  , ``HigherToposTheory.isClassifyingObject_truncatedRelativelyCompactArrows_iff
  , ``HigherToposTheory.exists_forall_regular_isClassifyingObject_iff_isSubobjectClassifier
  , ``HigherToposTheory.satisfiesTruncatedClassifierCriterion_one_iff
  , ``HigherToposTheory.IsPresentableQuasicategory.atSuccessor
  , ``HigherToposTheory.IsKappaCompactObject.of_monomorphism_of_smallColimits
  , ``HigherToposTheory.IsKappaCompactObject.of_monomorphism_of_retract_colimit
  , ``HigherToposTheory.exists_retract_of_smallSubcomplexColimit
  , ``HigherToposTheory.truncatedRelativelyCompactArrows_neg_one_eq ]
