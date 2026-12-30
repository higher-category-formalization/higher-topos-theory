module

import HigherToposTheory.Chapter1.WeakExponentials
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
Function sets are exponentials of sets: evaluation `(Y → X) × Y → X` satisfies the
exponential condition of HTT Definition A.3.6.1 on every product cone. For booleans
the comparison sends negation to a map that moves the point `(true, true)`. The
homotopy category of the trivial model structure on sets has binary products.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples.WeakExponentials

noncomputable section

/-- Evaluation of functions. -/
def evaluation (Y X : Type) :
    (Types.binaryProductCone (Y → X) Y).pt ⟶ X :=
  ↾fun p ↦ p.1 p.2

theorem exponentialComparison_apply {Y X W : Type} (f : W ⟶ (Y → X)) (w : W) (y : Y) :
    exponentialComparison (Types.binaryProductLimit (Y → X) Y) (evaluation Y X)
      (Types.binaryProductCone W Y) f (w, y) = f w y := rfl

theorem evaluation_isExponential (Y X : Type) :
    IsExponentialEvaluation (Types.binaryProductLimit (Y → X) Y) (evaluation Y X) := by
  refine isExponentialEvaluation_of_cover _ _ fun W ↦
    ⟨W, Iso.refl W, Types.binaryProductCone W Y, Types.binaryProductLimit W Y, ?_⟩
  constructor
  · intro f g hfg
    apply TypeCat.homEquiv.injective
    funext w y
    have := congrArg (fun h : (Types.binaryProductCone W Y).pt ⟶ X ↦ h ((w, y) : W × Y)) hfg
    change f w y = g w y
    exact this
  · intro g
    refine ⟨↾fun w y ↦ g (w, y), ?_⟩
    apply TypeCat.homEquiv.injective
    funext ⟨w, y⟩
    rfl

/-- The comparison sends the map `b ↦ (c ↦ b && !c)` to a map that is not constant in
the second variable. -/
example : exponentialComparison (Types.binaryProductLimit (Bool → Bool) Bool)
    (evaluation Bool Bool) (Types.binaryProductCone Bool Bool) (↾fun b c ↦ b && !c)
      (true, true) ≠
    exponentialComparison (Types.binaryProductLimit (Bool → Bool) Bool)
    (evaluation Bool Bool) (Types.binaryProductCone Bool Bool) (↾fun b c ↦ b && !c)
      (true, false) := by
  rw [exponentialComparison_apply, exponentialComparison_apply]
  decide

/-- Every pair of objects of the homotopy category of the trivial model structure on
sets has a product. -/
example : letI := trivialModelStructure Type
    HasBinaryProducts (weakEquivalences Type).Localization := by
  let := trivialModelStructure Type
  exact hasBinaryProducts_localization

end

end HigherToposTheoryExamples.WeakExponentials
