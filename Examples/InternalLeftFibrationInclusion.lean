module

import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.CompactArrowPointComma

/-! The comparison square over the identity of the walking edge retains the actual
empty-to-point arrow when the coefficient category changes to spaces. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.InternalLeftFibration
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let K := (Δ[1] : SSet.{1})
    let I := SSet.functionSpaceVertexEquiv K K (𝟙 K)
    let a := overcategoryVertex (Edge.id I)
    let b := (pointSliceMap ((ihom K).map baseChange) I).app (op ⦋0⦌) a
    comparisonSquare (imageDiagram baseChange I) b (𝟙 K) = fst K K ≫ baseChange ∧
      IsPullbackSquare (comparisonSquare (imageDiagram baseChange I) b (𝟙 K)) ∧
      edgeEndpointPoint baseChange 0 ≠ edgeEndpointPoint baseChange 1 := by
  intro K I a b
  have h : comparisonSquare (imageDiagram baseChange I) b (𝟙 K) = fst K K ≫ baseChange := by
    rw [comparisonSquare_pointSliceMap, comparisonSquare_identity]
    change (fst K K ≫ 𝟙 K ≫ (SSet.functionSpaceVertexEquiv K K).symm
      (SSet.functionSpaceVertexEquiv K K (𝟙 K))) ≫ baseChange = fst K K ≫ baseChange
    rw [Equiv.symm_apply_apply, Category.id_comp, Category.comp_id]
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    apply isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  · rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
      HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one]
    intro e
    have hVU : V = U := by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e
    have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
    change PEmpty = Fin 1 at hT
    exact (cast hT.symm (0 : Fin 1)).elim

example :
    let K := (Δ[1] : SSet.{1})
    let I := SSet.functionSpaceVertexEquiv K Y baseChange
    let hR : HigherToposTheory.IsLeftExact (FilteredDiagonalBaseChange.diagonalFunctor K Y) :=
      FilteredDiagonalBaseChange.isLeftExact_diagonalFunctor K Y admitsFiniteColimits_op_spaces
    HigherToposTheory.IsLeftExact (map hR (fun _ : Unit ↦ 𝟙 K) I) := by
  intro K I hR
  exact isLeftExact_map admitsFiniteColimits_op_spaces hR (fun _ : Unit ↦ 𝟙 K) I

/-! A family in the slice over the constant point diagram uses the actual empty-to-point edge
as its parameter. Lifting to the subcomplex with no selected comparison edges retains that edge
under every vertex evaluation. -/

example :
    let K := (Δ[1] : SSet.{1})
    let I := (FilteredDiagonalBaseChange.diagonalFunctor K Y).app (op ⦋0⦌) U
    let edges : Empty → ((Δ[1] : SSet.{1}) ⟶ K) := Empty.elim
    ∃ d : K ⟶ (diagrams edges I : SSet.{1}), ∀ k : K _⦋0⦌,
      d ≫ (diagrams edges I).ι ≫ simplicialOvercategoryProjection (SSet.const I) ≫
        evalAtVertex k Y = baseChange := by
  intro K I edges
  let δ := FilteredDiagonalBaseChange.diagonalFunctor K Y
  let Q := (ihom K).obj Y
  let : Q.Quasicategory := functorSimplicialSet_quasicategory _ _
  let π : DiagramSlice I ⟶ Q := simplicialOvercategoryProjection (SSet.const I)
  have hf : IsFinal Q I := by
    apply SliceClassification.isFinal_functor_of_pointwise
    intro k
    change IsFinal Y ((δ ≫ evalAtVertex k Y).app (op ⦋0⦌) U)
    rw [FilteredDiagonalBaseChange.diagonalFunctor_comp_evalAtVertex]
    exact isFinal_ofKan_discreteKan (Fin 1)
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection I).1 hf)
  let f : K ⟶ DiagramSlice I := (baseChange ≫ δ) ≫ σ
  let h := range_le_diagrams_of_vertices edges I f fun _ ↦
    hasPullbackComparisons_of_isPullbackSquare edges I _ (fun n ↦ nomatch n)
  refine ⟨Subcomplex.lift f h, fun k ↦ ?_⟩
  change Subcomplex.lift f h ≫ (diagrams edges I).ι ≫ π ≫ evalAtVertex k Y = _
  rw [← Category.assoc, ← Category.assoc, Subcomplex.lift_ι]
  change (((baseChange ≫ δ) ≫ σ) ≫ π) ≫ evalAtVertex k Y = _
  rw [Category.assoc (baseChange ≫ δ) σ, show σ ≫ π = 𝟙 _ from hσ, Category.comp_id,
    Category.assoc, FilteredDiagonalBaseChange.diagonalFunctor_comp_evalAtVertex, Category.comp_id]
