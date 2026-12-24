module

import HigherToposTheory.Chapter6.TruncatedMorphismReflection

/-!
Narrow-import checks for HTT Lemma 6.5.2.6 (reflectivity). The fiberwise hypothesis, stated on
the strict target fiber `pullback (arrowEndpoint X 1) (SSet.const d)`, and the named inputs for
presentable ∞-categories elaborate from this module alone, and the lemmas apply to them.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace TruncatedMorphismReflectionImportTests

/-- The fiberwise form of the lemma. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : IsCartesianFibration (arrowEndpoint X 1)) (k : ℤ)
    (hfib : ∀ d : X _⦋0⦌, IsReflectiveSubcategory (truncatedObjectProperty k
      (pullback (arrowEndpoint X 1) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ X)))) :
    IsReflectiveSubcategory (truncatedMorphismProperty k X) :=
  isReflectiveSubcategory_truncatedMorphismProperty hX k hfib

/-- The presentable form, with HTT Corollary 5.5.2.4 and Proposition 5.5.6.18 as named inputs. -/
example (hPB : PresentableHasPullbacks.{u, v}) (hτ : PresentableTruncationReflective.{u, v})
    {X : SSet.{v}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, v} X) :
    IsReflectiveSubcategory (truncatedMorphismProperty 3 X) :=
  isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable hPB hτ hX (by norm_num)

/-- Membership is truncatedness of the represented edge. -/
example {X : SSet.{u}} [X.Quasicategory] (k : ℤ) (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    truncatedMorphismProperty k X (SSet.HomotopyCategory.mk v) ↔
      IsTruncatedMorphism k (arrowVertexEdge v) :=
  truncatedMorphismProperty_mk v

example : List Lean.Name :=
  [``truncatedMorphismProperty,
   ``isTruncatedMorphism_iff_isTruncatedObject_strictFiber,
   ``isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex,
   ``isReflectiveSubcategory_truncatedMorphismProperty,
   ``isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable,
   ``isReflectiveSubcategory_truncatedMorphismProperty_neg_two]

end TruncatedMorphismReflectionImportTests
