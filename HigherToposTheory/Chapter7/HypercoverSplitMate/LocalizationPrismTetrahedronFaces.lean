module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismNamedSides
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictTetrahedronSide
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEndpointHom

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Locate the two original stage triangles and the named lateral
triangles in the actual native tetrahedra. -/

open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison HypercoverIndex CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev localizationPrismTetrahedron
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 3) :
    (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  prismSimplex k ≫ localizationFacePrism T r i

/-- The four sides of the actual square are indexed by faces of the
tetrahedron. The lateral triangle uses the specified prism index. -/
private theorem localizationPrismTetrahedron_lateral
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (j : Fin 3) (k : Fin 2) :
    stdSimplex.δ (prismBoundaryTriangle j k).2 ≫
        localizationPrismTetrahedron T r i (prismBoundaryTriangle j k).1 =
      prismLateralTriangle T r i j k := by
  rw [localizationPrismTetrahedron, ← Category.assoc, prismBoundaryTriangle_eq]
  exact Category.assoc _ _ _

private theorem localizationPrismTetrahedron_endpoints
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    stdSimplex.δ (3 : Fin 4) ≫ localizationPrismTetrahedron T r i 2 =
      stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage b) spaces.{u + 1} ∧
    stdSimplex.δ (0 : Fin 4) ≫ localizationPrismTetrahedron T r i 0 =
      stdSimplex.δ i ≫ T ≫ evalAtVertex (originalLiftedStage a) spaces.{u + 1} := by
  obtain ⟨h₀, h₁⟩ := localizationFacePrism_endpoints T r i
  exact ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) trianglePrism_first).trans h₀),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) trianglePrism_last).trans h₁)⟩

private theorem nativePrismTetrahedron_boundary
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 3) :
    prismTetraBoundary (localizationFacePrism T r i ≫ nativeNerveChart.{u}) k =
      (boundary 3).ι ≫ localizationPrismTetrahedron T r i k ≫ nativeNerveChart.{u} := by
  simp only [prismTetraBoundary, localizationPrismTetrahedron, Category.assoc]

/-- A literal degenerate native face gives a constant side in every
position of the actual tetrahedral square. -/
private theorem nativeTetrahedronSide_constant_of_degenerate
    (t : (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1}) (i : Fin 4)
    {s : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}} {j : Fin 2}
    (h : stdSimplex.δ i ≫ t = stdSimplex.σ j ≫ s) :
    let B := (boundary 3).ι ≫ t ≫ nativeNerveChart.{u}
    let k := tetrahedronSideIndices i
    ∃ p, coherentNerveTetrahedronSide B k.1 k.2 = SSet.const p := by
  let B := (boundary 3).ι ≫ t ≫ nativeNerveChart.{u}
  have hB : boundary.ι i ≫ B = stdSimplex.σ j ≫ s ≫ nativeNerveChart.{u} := by
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, ← Category.assoc, h, Category.assoc]
  have hh := tetraTrianglePath_degenerate B i hB
  change ∃ p, coherentNerveTetrahedronSide B (tetrahedronSideIndices i).1 (tetrahedronSideIndices i).2 =
    SSet.const p
  fin_cases i
  · exact tetraSide_precompose_constant B hh
  · exact hh
  · exact hh
  · exact tetraSide_postcompose_constant B hh

end

end HigherToposTheory.HoyoisEquivalenceRecognition
