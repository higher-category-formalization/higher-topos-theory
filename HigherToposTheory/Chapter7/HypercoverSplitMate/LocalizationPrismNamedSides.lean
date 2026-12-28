module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismRestrictions
import all HigherToposTheory.Chapter7.HypercoverSplitMateEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.AlignedUnitRefinementPrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalStrictPrismFaces
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Identify the exact lateral triangles on both localization prisms
with the original displayed cone and lifted transformations. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex FilteredDiagonalBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem constantDiagramPrismTriangle {I Y : SSet.{u}} (i : (Δ[1] : SSet.{u}) ⟶ I)
    (e : (Δ[1] : SSet.{u}) ⟶ Y) (k : Fin 2) :
    prismSimplex k ≫ (i ▷ Δ[1]) ≫ uncurry (e ≫ diagonalFunctor I Y) =
      stdSimplex.σ k.rev ≫ e := by
  rw [uncurry_natural_left, diagonalFunctor, uncurry_curry, whiskerLeft_snd,
    whiskerRight_snd_assoc]
  rw [← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases k <;> fin_cases j <;> rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev prismLateralTriangle
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (j : Fin 3) (k : Fin 2) :
    (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  prismSimplex k ≫ (stdSimplex.δ j ▷ Δ[1]) ≫ localizationFacePrism T r i

private theorem localizationPrism_unitSides
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    (h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    prismLateralTriangle T r 2 2 0 = SSet.yonedaEquiv.symm (originalSourceConeTriangle K r).simplex ∧
    prismLateralTriangle T r 2 2 1 =
      stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (originalComponentLeg K b).edge := by
  have ordinal : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have edge : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge := by
    rwa [← Category.assoc, ordinal, Category.assoc]
  constructor
  · rw [prismLateralTriangle, localizationFacePrism_side, edge]
    exact originalUnit_refinementTriangle K r
  · rw [prismLateralTriangle, localizationFacePrism_side, edge]
    exact originalUnit_refinementDegenerate K r

private theorem localizationPrism_mateSides
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
    (h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (m.map (diagonalFunctor (largeComparisonIndex J X) spaces.{u + 1})).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    prismLateralTriangle T r 0 2 k = stdSimplex.σ k ≫ SSet.yonedaEquiv.symm m.edge := by
  rw [prismLateralTriangle, localizationFacePrism_side, h, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    constantDiagramPrismTriangle, Fin.rev_rev]

private theorem localizationPrism_augmentationSides
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    (h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (liftedAugmentationEdge M dM K).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
      SSet.yonedaEquiv (prismLateralTriangle T r 0 0 k) =
        (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  rw [prismLateralTriangle, localizationFacePrism_side, h]
  exact originalAugmentationPrism_strict M dM K r k.rev

private theorem localizationPrism_coefficientSides
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    (h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (liftedCoefficientEdge M dM K).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
      SSet.yonedaEquiv (prismLateralTriangle T r 2 1 k) =
        (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  have ordinal : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have edge : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (liftedCoefficientEdge M dM K).edge := by
    rwa [← Category.assoc, ordinal, Category.assoc]
  rw [prismLateralTriangle, localizationFacePrism_side, edge]
  exact originalCoefficientPrism_strict M dM K r k.rev

/-- The two nonconstant diagonal side prisms agree on the identical
diagram edge shared by the middle and mate-augmentation faces. -/
private theorem localizationPrism_diagonalSides
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    prismLateralTriangle T r 2 0 k = prismLateralTriangle T r 0 1 k := by
  have ordinal : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  rw [prismLateralTriangle, prismLateralTriangle, localizationFacePrism_side,
    localizationFacePrism_side, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), ordinal, Category.assoc]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
