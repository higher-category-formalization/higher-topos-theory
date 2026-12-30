import HigherToposTheory.Chapter2.CartesianFibrations

/-!
Narrow-import regressions for HTT §§2.4.1–2.4.2 (Propositions 2.4.1.3,
2.4.1.5 and 2.4.1.7, Remark 2.4.1.4, Corollary 2.4.1.6, Definition 2.4.2.1
and Propositions 2.4.2.3 and 2.4.2.4).
Run with `lake env lean -DwarningAsError=true tests/CartesianFibrationsImports.lean`
after building the Book.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianFibrationsImportTests

-- Definition 2.4.2.1 unfolds to the inner-fibration clause and a Cartesian lift
-- of every edge of the base at every vertex over its target.
example {X S : SSet.{u}} (p : X ⟶ S) :
    IsCartesianFibration p ↔
      InnerFibration p ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ S) (y : (Δ[0] : SSet.{u}) ⟶ X),
          y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ f →
          ∃ f' : (Δ[1] : SSet.{u}) ⟶ X,
            stdSimplex.δ (0 : Fin 2) ≫ f' = y ∧ f' ≫ p = f ∧ IsCartesianEdge p f' :=
  Iff.rfl

-- A coCartesian fibration is a map whose opposite is a Cartesian fibration.
example {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔ IsCartesianFibration (opFunctor.map p) :=
  Iff.rfl

-- Proposition 2.4.1.3 (3) in both directions.
example {X Y Z : SSet.{u}} (p : X ⟶ Y) [InnerFibration p] (q : Y ⟶ Z) [InnerFibration q]
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hq : IsPCartesianEdge q (f ≫ p)) :
    IsPCartesianEdge p f ↔ IsCartesianEdge (p ≫ q) f :=
  isPCartesianEdge_iff_isCartesianEdge_comp p q f hq

-- Proposition 2.4.1.7 with the source's hypotheses on both ∞-categories.
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (σ : (Δ[2] : SSet.{u}) ⟶ C) (hg : IsPCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsPCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsPCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ hg

end CartesianFibrationsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isCartesianFibration_iff_shared,
  ``HigherToposTheory.isCocartesianFibration_iff_shared,
  ``HigherToposTheory.isCocartesianFibration_of_isPullback,
  ``HigherToposTheory.isCartesianEdge_of_isCartesianEdge_comp,
  ``HigherToposTheory.isPCartesianEdge_iff_isCartesianEdge_comp,
  ``HigherToposTheory.isCartesianFibration_tfae]
