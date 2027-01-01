module

import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SpacesColimitExistence
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
The actual pointed-spaces left fibration remains completely compact after base
change along the map from two discrete points to one point. Apply the conclusion
to a colimit of the edge sending the empty space to a one-point space.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.CompactLeftFibrationBaseChange

noncomputable section

private abbrev C := spaces.{0}
private abbrev P : Over C := Over.mk pointedSpacesProjection
private abbrev two := (discreteKan (ULift.{1} Bool)).obj
private abbrev point : SSet.{1} := Δ[0]
private abbrev f : two ⟶ point := stdSimplex.isTerminalObj₀.from two

private instance : point.KanComplex := kanComplex_standardPoint

private theorem f_not_mono : ¬ Mono f := by
  intro hf
  let a : point ⟶ two := yonedaEquiv.symm (ULift.up false)
  let b : point ⟶ two := yonedaEquiv.symm (ULift.up true)
  have hab := (cancel_mono f).1 (stdSimplex.isTerminalObj₀.hom_ext (a ≫ f) (b ≫ f))
  have : (ULift.up false : ULift.{1} Bool) = ULift.up true := yonedaEquiv.symm.injective hab
  exact Bool.noConfusion (congrArg ULift.down this)

private theorem pointedSpaces_completelyCompact : IsCompletelyCompactLeftFibration.{1, 0} P := by
  refine ⟨leftFibrations_pointedSpacesProjection, ?_⟩
  intro K _ c hc
  exact (compactTestCone_iff_geometric P leftFibrations_pointedSpacesProjection c).2
    ((isColimitDiagram_iff_geometric_pointedBaseInclusion c).1 hc)

private def toPointProduct (T : Over C) : T ⟶ constantLeftFibration C point :=
  Over.homMk (lift (stdSimplex.isTerminalObj₀.from T.left) T.hom)
    (CartesianMonoidalCategory.lift_snd _ _)

private def pointProduct_terminal : IsTerminal (constantLeftFibration C point) :=
  IsTerminal.ofUnique _ (h := fun T ↦ {
    default := toPointProduct T
    uniq := fun m ↦ by
      apply Over.OverMorphism.ext
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact (CategoryTheory.Over.w m).trans (CategoryTheory.Over.w (toPointProduct T)).symm })

private abbrev pullbackP := pullback (constantLeftFibrationMap C f) (toPointProduct P)

private theorem pullbackP_completelyCompact : IsCompletelyCompactLeftFibration.{1, 0} pullbackP := by
  let : Fibration f := (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  let g := toPointProduct P
  let : Fibration (constantLeftFibrationMap C f).left := fibration_constantLeftFibrationMap C f
  have hf := covariantHFibrations_of_kanFibration (constantLeftFibrationMap C f)
  have hg := covariantHFibrations_to_terminal leftFibrations_pointedSpacesProjection pointProduct_terminal g
  have hp := IsCovariantHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback (constantLeftFibrationMap C f) g)
    (leftFibrations_constantLeftFibration C two) leftFibrations_pointedSpacesProjection
    (leftFibrations_constantLeftFibration C point) hf hg
  exact completelyCompactLeftFibration_of_constantSpaceBaseChange f hp
    (leftFibrations_overPullback leftFibrations_pointedSpacesProjection hf) pointedSpaces_completelyCompact

private def emptyToPoint : (PEmpty.{1} : Type) ⟶ PUnit.{1} := ↾PEmpty.elim

private def emptyToPointDiagram : (Δ[1] : SSet.{1}) ⟶ C :=
  yonedaEquiv.symm ((nerve.edgeMk emptyToPoint).map discreteSpaces.{0}).edge

private theorem emptyToPoint_distinct_vertices :
    stdSimplex.δ (1 : Fin 2) ≫ emptyToPointDiagram ≠
      stdSimplex.δ (0 : Fin 2) ≫ emptyToPointDiagram := by
  simp only [emptyToPointDiagram, Edge.δ_one_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm, ne_eq]
  intro he
  have he' := yonedaEquiv.symm.injective he
  rw [discreteSpaces_vertex, discreteSpaces_vertex] at he'
  have hv := congrArg spaces.vertexEquiv he'
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hv
  have ht := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hv
  change PEmpty.{1} = PUnit.{1} at ht
  exact (cast ht.symm PUnit.unit).elim

private instance : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun d ↦
  Small.mk' (((uliftStdIso.{0, 1} ⦋1⦌).app d).symm.toEquiv.trans Equiv.ulift)

example : ¬ Mono f ∧
    (stdSimplex.δ (1 : Fin 2) ≫ emptyToPointDiagram ≠ stdSimplex.δ (0 : Fin 2) ≫ emptyToPointDiagram) ∧
    (∃ c : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = emptyToPointDiagram ∧
      IsColimitDiagram c ∧ IsColimitDiagram (compactLeftFibrationTestCone pullbackP c) ∧
      ∀ v : Fin 2,
        compactLeftFibrationTestCone pullbackP
          (simplicialRightConeFunctor.map (stdSimplex.δ v) ≫ c) =
        simplicialRightConeFunctor.map ((SSet.uliftFunctor.{2, 1}).map (stdSimplex.δ v)) ≫
          compactLeftFibrationTestCone pullbackP c) := by
  obtain ⟨c, hbase, hc⟩ := exists_colimitDiagram_spaces emptyToPointDiagram
  exact ⟨f_not_mono, emptyToPoint_distinct_vertices, c, hbase, hc, pullbackP_completelyCompact.2 c hc,
    fun v ↦ compactLeftFibrationTestCone_reindex_eq (stdSimplex.δ v) pullbackP c⟩

end

end HigherToposTheory.Examples.CompactLeftFibrationBaseChange
