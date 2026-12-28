module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismTetrahedronFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismWhiskerEdges
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement

/-! Horizontal whiskers are evaluated native stage edges. Vertical
whiskers are the actual diagram maps on the strict refinement. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison HypercoverIndex CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev diagramAtVertex {I Y : SSet.{u}} {n : ℕ}
    (t : (Δ[n] : SSet.{u}) ⟶ functorSimplicialSet I Y) (j : Fin (n + 1)) :=
  functorSimplicialSetVertexEquiv I Y
    (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ t : (Δ[0] : SSet.{u}) ⟶ _))

private theorem evaluatePrismVertical {I Y : SSet.{u}} {n : ℕ}
    (t : (Δ[n] : SSet.{u}) ⟶ functorSimplicialSet I Y)
    (e : (Δ[1] : SSet.{u}) ⟶ I) (j : Fin (n + 1)) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u})) ≫
        (β_ (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ (e ▷ Δ[n]) ≫ uncurry t =
      e ≫ diagramAtVertex t j := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm j)
  have hc := functorSimplicialSetVertexEquiv_apply (K := I) (C := Y) (SSet.yonedaEquiv (c ≫ t))
  change diagramAtVertex t j = _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (c ≫ t))) at hc
  rw [Equiv.symm_apply_apply, uncurry_natural_left] at hc
  rw [hc]
  simp only [← Category.assoc]
  congr 1

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private theorem localizationPrismWhisker_first_horizontal
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 2) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ localizationPrismTetrahedron T r i k.succ =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage b) spaces.{u + 1} := by
  rw [localizationPrismTetrahedron, ← Category.assoc _ (prismSimplex _) _,
    ← Category.assoc, prismWhisker_first_horizontal, Category.assoc,
    (localizationFacePrism_endpoints T r i).1]

private theorem localizationPrismWhisker_last_horizontal
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 2) :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ localizationPrismTetrahedron T r i k.castSucc =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage a) spaces.{u + 1} := by
  rw [localizationPrismTetrahedron, ← Category.assoc _ (prismSimplex _) _,
    ← Category.assoc, prismWhisker_last_horizontal, Category.assoc,
    (localizationFacePrism_endpoints T r i).2]

private theorem localizationPrismWhisker_first_vertical
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ localizationPrismTetrahedron T r i 0 =
      originalRefinementMap r ≫ diagramAtVertex (stdSimplex.δ i ≫ T) 0 := by
  rw [localizationPrismTetrahedron, ← Category.assoc _ (prismSimplex _) _,
    ← Category.assoc, prismWhisker_first_vertical, localizationFacePrism_eq]
  exact evaluatePrismVertical (stdSimplex.δ i ≫ T) (originalRefinementMap r) 0

private theorem localizationPrismWhisker_last_vertical
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ localizationPrismTetrahedron T r i 2 =
      originalRefinementMap r ≫ diagramAtVertex (stdSimplex.δ i ≫ T) 2 := by
  rw [localizationPrismTetrahedron, ← Category.assoc _ (prismSimplex _) _,
    ← Category.assoc, prismWhisker_last_vertical, localizationFacePrism_eq]
  exact evaluatePrismVertical (stdSimplex.δ i ≫ T) (originalRefinementMap r) 2

end

end HigherToposTheory.HoyoisEquivalenceRecognition
