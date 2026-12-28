module

public import HigherToposTheory.Chapter7.DisjointEtaleChartAugmentationCylinder
public import Examples.ChartGeneratedEtaleComponentCollapse
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! Both endpoints of an original moving chart refinement carry the inverse
augmentation for a finitely truncated Kan test. -/

public noncomputable section

open CategoryTheory Opposite SSet
open HigherToposTheory.SliceClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private abbrev chartStageNerve (K : I → Type u) [∀ i, Field (K i)] :=
  nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)

private abbrev movingChartSimplex {a b : ChartGeneratedStrict K} (r : b ⟶ a) :
    (chartStageNerve K) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map (Quiver.Hom.op r))

set_option backward.isDefEq.respectTransparency false in
/-- For the discrete two-point test, the original moving refinement gives
a square between both inverse augmentation legs. The strict refinement still
collapses distinct vertices in its actual affine colimit. -/
theorem exists_chartAugmentationInverse_moving (a : ChartGeneratedStrict K) (i : I)
    (x : ((originalSummandDiagram K i).obj a.obj).obj (op ⦋0⦌)) :
    ∃ (b : ChartGeneratedStrict K) (r : b ⟶ a)
      (z w : ((chartAffineStages K).obj b).obj (op ⦋0⦌)),
      z ≠ w ∧ ((chartAffineStages K).map r).app (op ⦋0⦌) z =
        ((chartAffineStages K).map r).app (op ⦋0⦌) w ∧
      let Y := discreteKan (ULift.{u} Bool)
      IsTruncatedObject 0 (spaces.ofKan Y) ∧
      let D := mappingSpaceDiagram (discreteMappingDiagram K Y)
      let F := mappingSpaceDiagram (chartComponentMappingDiagram K Y)
      let N := nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)
      let s : N _⦋1⦌ := ComposableArrows.mk₁ (AsSmall.up.map (Quiver.Hom.op r))
      let e := Edge.mk' s
      ∃ H : SSet.Homotopy F D,
        homMk (e.map F) ≫ homMk (homEdge H (N.δ 0 s)) =
          homMk (homEdge H (N.δ 1 s)) ≫ homMk (e.map D) ∧
        ∀ k : Fin 2,
          homMk (homEdge (chartAugmentationCylinder K Y) (N.δ k s)) ≫
              homMk (homEdge H (N.δ k s)) = 𝟙 _ := by
  obtain ⟨b, r, z, w, hne, he⟩ := exists_chartAffineMovingRefinement K a i x
  let Y := discreteKan (ULift.{u} Bool)
  obtain ⟨H, hH⟩ := exists_chartAugmentationInverse K Y
  let s := movingChartSimplex K r
  exact ⟨b, r, z, w, hne, he, isTruncatedObject_ofKan_discreteKan _, H,
    homEdge_naturality H (Edge.mk' s), fun k ↦ (hH ((chartStageNerve K).δ k s)).1⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
