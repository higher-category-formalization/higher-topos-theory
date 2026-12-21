module

import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.LeftFibrationRelativeColimits
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter5.RelativeColimitProductCones

/-!
The projection from the undercategory of the first vertex of `Δ[2]` is a
categorical fibration. Its arrow given by the whole triangle supplies a
moving vertical slice in a product diagram with constant horizontal slices.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory SSet
open scoped Simplicial

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev edge : SSet.{0} := Δ[1]
private abbrev triangle : SSet.{0} := Δ[2]
private abbrev pointCone := simplicialJoin point point

private def firstVertex : point ⟶ triangle :=
  simplicialJoinInl point edge ≫ (simplicialJoinStdIso 0 1).hom

private abbrev undercategory := simplicialUndercategory firstVertex
private abbrev projection : undercategory ⟶ triangle :=
  simplicialUndercategoryProjection firstVertex

private def triangleEdge : edge ⟶ undercategory :=
  (simplicialUndercategoryHomEquiv firstVertex edge).symm ⟨(simplicialJoinStdIso 0 1).hom, rfl⟩

private def diagram : pointCone ⊗ pointCone ⟶ undercategory :=
  snd _ _ ≫ (simplicialJoinStdIso 0 0).hom ≫ triangleEdge

private def apexSlice : pointCone ⟶ undercategory :=
  lift (𝟙 pointCone) (stdSimplex.isTerminalObj₀.from pointCone ≫
    simplicialJoinInr point point) ≫ diagram

example : IsRelativeColimitDiagram projection apexSlice ∧
    apexSlice = stdSimplex.isTerminalObj₀.from pointCone ≫ simplicialJoinInr point point ≫
      (simplicialJoinStdIso 0 0).hom ≫ triangleEdge := by
  refine ⟨?_, by simp [apexSlice, diagram]⟩
  have hLeft := isLeftFibration_simplicialUndercategoryProjection firstVertex
  have hJoyal := categoricalFibrations_of_isLeftFibration hLeft
  have hProjection : SimplicialMap.IsCategoricalFibration projection :=
    SimplicialMap.IsCategoricalFibration.of_categoricalFibrations hJoyal
  let : InnerFibration projection := hProjection.innerFibration
  let : undercategory.Quasicategory := quasicategory_of_innerFibration projection
  have hPoint : IsWeaklyContractible point := isWeaklyContractible_stdSimplex ⦋0⦌
  exact isRelativeColimitDiagram_productRightCones projection hProjection diagram
    (fun _ ↦ isRelativeColimitDiagram_of_isLeftFibration projection hLeft hPoint _)
    (fun _ ↦ isRelativeColimitDiagram_of_isLeftFibration projection hLeft hPoint _)
