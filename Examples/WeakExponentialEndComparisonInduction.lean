module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction

/-!
Two nonconstant diagrams `Δ[1] ⟶ N(Fin 3)` move along `0 ⟶ 1` and `1 ⟶ 2`.
The end comparison is natural along the face `δ 0 : Δ[0] ⟶ Δ[1]`, and at the
restricted, distinct endpoints `1` and `2` the base case `Δ[0]` of GHN 5.1
gives a simplicial homotopy inverse. The point-indexed comparison factors
through an isomorphism onto the end.

On the coproduct of two points, the diagrams picking `1, 2` and `2, 2` restrict to the
moving endpoints on the summands, and the coproduct closure together with the base case
gives a homotopy inverse. The pushout and tower closures reduce GHN 5.1 for the indexing
quasicategory `N(Fin 3)` itself to the standard simplices of positive dimension.
-/

open CategoryTheory Limits SSet
open HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev C : SSet.{0} := nerve (Fin 3)

private instance : C.Quasicategory := inferInstanceAs (Quasicategory (nerve (Fin 3)))

private def edge (i j : Fin 3) (h : i ≤ j) : (Δ[1] : SSet.{0}) ⟶ C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h))

private abbrev Z : (Δ[1] : SSet.{0}) ⟶ C := edge 0 1 (by decide)

private abbrev E : (Δ[1] : SSet.{0}) ⟶ C := edge 1 2 (by decide)

private abbrev face : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 0

-- Restricting the moving diagrams along the face commutes with the comparison.
example : rightTransformationsRestrict face Z E ≫
      rightTransformationsToEnd (face ≫ Z) (face ≫ E) =
    rightTransformationsToEnd Z E ≫ comparisonEndRestrict face Z E :=
  rightTransformationsRestrict_comp_rightTransformationsToEnd face Z E

-- The comparison at the restricted endpoints factors through the strict fiber.
example : rightTransformationsToEnd (face ≫ Z) (face ≫ E) =
    rightMappingSpaceToTwistedArrowFiber (diagramVertex (face ≫ Z)) (diagramVertex (face ≫ E)) ≫
      twistedArrowFiberToEnd (face ≫ Z) (face ≫ E) :=
  rightTransformationsToEnd_eq_comp _ _

-- Its second factor is an isomorphism for the point.
example : IsIso (twistedArrowFiberToEnd (face ≫ Z) (face ≫ E)) :=
  isIso_twistedArrowFiberToEnd_stdSimplex_zero _ _

-- Hence the comparison at the restricted endpoints is a homotopy equivalence.
example : HasSimplicialHomotopyInverse (rightTransformationsToEnd (face ≫ Z) (face ≫ E)) :=
  endComparisonEquivalence_stdSimplex_zero C _ _

-- The two restricted endpoints are the distinct vertices `1` and `2`.
example : (yonedaEquiv (face ≫ Z)).obj 0 = 1 ∧ (yonedaEquiv (face ≫ E)).obj 0 = 2 :=
  ⟨rfl, rfl⟩

private abbrev pt : Fin 2 → SSet.{0} := fun _ ↦ Δ[0]

-- Diagrams on two points: vertices `1, 2` and `2, 2`.
private abbrev Z₂ : ∐ pt ⟶ C := Sigma.desc ![face ≫ Z, face ≫ E]

private abbrev E₂ : ∐ pt ⟶ C := Sigma.desc ![face ≫ E, face ≫ E]

-- On the summands they restrict to the moving endpoints.
private theorem hZ₀ : Sigma.ι pt 0 ≫ Z₂ = face ≫ Z := Sigma.ι_comp_desc _ _

private theorem hZ₁ : Sigma.ι pt 1 ≫ Z₂ = face ≫ E := Sigma.ι_comp_desc _ _

private theorem hE₁ : Sigma.ι pt 1 ≫ E₂ = face ≫ E := Sigma.ι_comp_desc _ _

-- Restricting to a summand commutes with the comparison.
example : rightTransformationsRestrictTo (Sigma.ι pt 1) hZ₁ hE₁ ≫
      rightTransformationsToEnd (face ≫ E) (face ≫ E) =
    rightTransformationsToEnd Z₂ E₂ ≫ comparisonEndRestrictTo (Sigma.ι pt 1) hZ₁ hE₁ :=
  rightTransformationsRestrictTo_comp_rightTransformationsToEnd _ _ _

-- The coproduct closure and the base case give a homotopy inverse on the two points.
example : HasSimplicialHomotopyInverse (rightTransformationsToEnd Z₂ E₂) :=
  EndComparisonEquivalence.sigma pt (fun _ ↦ endComparisonEquivalence_stdSimplex_zero) C Z₂ E₂

-- The closure properties reduce the comparison for diagrams on `N(Fin 3)` to the simplices.
example (h : ∀ n : ℕ, EndComparisonEquivalence (Δ[n + 1] : SSet.{0})) :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd (𝟙 C) (𝟙 C)) :=
  endComparisonEquivalence_of_stdSimplex_succ h C C _ _

end
