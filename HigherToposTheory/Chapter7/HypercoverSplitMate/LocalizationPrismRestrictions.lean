module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedLocalizationPrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismFaceCoordinates
import HigherToposTheory.Chapter3.CartesianExponentials

/-! The end triangles are evaluation at the two literal index vertices.
The lateral triangles are the two interval-product triangles of the
specified edge transformations. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.BraidedCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex LeanFormalizations.Quasicategories

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev swapInterval := (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom

private theorem simplexPrism_swap (k : Fin 2) :
    prismSimplex.{u} k ≫ swapInterval.{u} = prismSimplex k.rev := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private theorem evaluatePrismEndpoint {I Y : SSet.{u}} {n : ℕ}
    (t : (Δ[n] : SSet.{u}) ⟶ functorSimplicialSet I Y)
    (e : (Δ[1] : SSet.{u}) ⟶ I) (i : Fin 2) :
    lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        (β_ (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ (e ▷ Δ[n]) ≫ uncurry t =
      t ≫ evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) Y := by
  rw [comp_evalAtVertex, ← Category.assoc _ _ (uncurry t), ← Category.assoc _ _ (uncurry t)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [SSet.const_comp]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev localizationFacePrism
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1} :=
  (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
    ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ i) ≫ localizationRefinementPrism T r

private theorem localizationFacePrism_eq
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    localizationFacePrism T r i = (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
      (originalRefinementMap r ▷ Δ[2]) ≫ uncurry (stdSimplex.δ i ≫ T) := by
  rw [localizationFacePrism, localizationRefinementPrism_face]
  change _ ≫ _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ T))) = _
  rw [Equiv.symm_apply_apply]

/-- The lateral face of the actual refinement prism uses the original
diagram edge, with the two ordinal triangle indices exchanged. -/
private theorem localizationFacePrism_side
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (j : Fin 3) (k : Fin 2) :
    prismSimplex k ≫ (stdSimplex.δ j ▷ Δ[1]) ≫ localizationFacePrism T r i =
      prismSimplex k.rev ≫ (originalRefinementMap r ▷ Δ[1]) ≫
        uncurry (stdSimplex.δ j ≫ stdSimplex.δ i ≫ T) := by
  rw [localizationFacePrism_eq, braiding_naturality_left_assoc, whisker_exchange_assoc,
    ← Category.assoc (prismSimplex k), simplexPrism_swap]
  exact congrArg (fun f => prismSimplex k.rev ≫ (originalRefinementMap r ▷ Δ[1]) ≫ f)
    (uncurry_natural_left (stdSimplex.δ j) (stdSimplex.δ i ≫ T)).symm

/-- The two end faces of the actual refinement prism are obtained by
evaluating the original diagram face at the actual refinement endpoints. -/
private theorem localizationFacePrism_endpoints
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    SSet.ι₀ ≫ localizationFacePrism T r i =
      stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage b) spaces.{u + 1} ∧
    SSet.ι₁ ≫ localizationFacePrism T r i =
      stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage a) spaces.{u + 1} := by
  let q := edgeULiftUp.{u + 2} (literalRefinementEdge r)
  have h₀ : (originalRefinementMap r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = originalLiftedStage b := by
    rw [originalRefinementMap, SSet.yonedaEquiv_symm_app]
    have h : stdSimplex.objEquiv.{u + 2} (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    rw [h]
    exact q.src_eq
  have h₁ : (originalRefinementMap r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = originalLiftedStage a := by
    rw [originalRefinementMap, SSet.yonedaEquiv_symm_app]
    have h : stdSimplex.objEquiv.{u + 2} (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by decide
    rw [h]
    exact q.tgt_eq
  rw [localizationFacePrism_eq]
  constructor
  · simpa only [h₀, SSet.ι₀, Category.assoc] using
      evaluatePrismEndpoint (stdSimplex.δ i ≫ T) (originalRefinementMap r) 0
  · simpa only [h₁, SSet.ι₁, Category.assoc] using
      evaluatePrismEndpoint (stdSimplex.δ i ≫ T) (originalRefinementMap r) 1

end

end HigherToposTheory.HoyoisEquivalenceRecognition
