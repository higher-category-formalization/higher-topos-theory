module

import HigherToposTheory.Chapter5.FilteredFiberLifting

/-!
Import checks for HTT Lemma 5.4.4.1.
See `Examples/FilteredFiberLifting.lean` for witnesses.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

universe u v

namespace FilteredFiberLiftingImportTests

-- The hypotheses and conclusion of the lemma are available from this module alone.
example {Y X K : SSet.{u}} (q : Y ⟶ X) (τ : Cardinal.{v}) : Prop :=
  IsCocartesianFibration q ∧
    (∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) τ) ∧
      HasCardinalLT K.N τ ∧ HasLiftingProperty (simplicialRightConeDiagram.app K) q

example : List Lean.Name := [
  ``HigherToposTheory.hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers]

end FilteredFiberLiftingImportTests
