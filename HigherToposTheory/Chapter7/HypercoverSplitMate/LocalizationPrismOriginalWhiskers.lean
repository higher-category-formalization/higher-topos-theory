module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismWhiskerEdges
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMateEvaluation

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement

/-! The native whisker edges of the two localization prisms are
the actual stage legs, refinements, and the shared intermediate edge. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison HoyoisDegreeZero LocalModelStructure HypercoverIndex FilteredDiagonalBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem diagramAtVertex_of_edge {I Y : SSet.{u}}
    (t : (Δ[2] : SSet.{u}) ⟶ functorSimplicialSet I Y) (k : Fin 3) (j : Fin 2)
    {x y : (functorSimplicialSet I Y) _⦋0⦌} (e : Edge x y)
    (he : stdSimplex.δ k ≫ t = SSet.yonedaEquiv.symm e.edge) :
    diagramAtVertex t (k.succAbove j) =
      functorSimplicialSetVertexEquiv I Y (if j = 0 then x else y) := by
  have hc : SSet.const (stdSimplex.obj₀Equiv.symm (k.succAbove j)) =
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ k := by
    rw [SSet.const_comp]
    rfl
  unfold diagramAtVertex
  rw [hc, Category.assoc, he]
  congr 1
  fin_cases j
  · change SSet.yonedaEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.yonedaEquiv.symm e.edge) = x
    rw [← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]
  · change SSet.yonedaEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        SSet.yonedaEquiv.symm e.edge) = y
    rw [← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev Dom := largeComparisonIndex J X

private theorem localizationPrism_whiskerSource
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (Dom (J := J) (X := X)) spaces.{u + 1})
    (h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K))).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (∀ k : Fin 2, stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫
        localizationPrismTetrahedron T r 2 k.succ =
      SSet.yonedaEquiv.symm (originalComponentLeg K b).edge) ∧
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ localizationPrismTetrahedron T r 2 0 =
      SSet.yonedaEquiv.symm (sourceStageRefinement K r).edge := by
  have ord : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  let e := spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K))
  have h' : stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.δ (2 : Fin 4) ≫ T) =
      SSet.yonedaEquiv.symm e.edge := by rwa [← Category.assoc, ord, Category.assoc]
  constructor
  · intro k
    rw [localizationPrismWhisker_first_horizontal, ← Category.assoc (stdSimplex.δ (2 : Fin 4)),
      ← Category.assoc (stdSimplex.δ (2 : Fin 3)), h']
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (evaluatedUnit K b))
  · rw [localizationPrismWhisker_first_vertical]
    have hv := diagramAtVertex_of_edge (stdSimplex.δ (2 : Fin 4) ≫ T) 2 0 e h'
    change diagramAtVertex (stdSimplex.δ (2 : Fin 4) ≫ T) 0 = _ at hv
    rw [hv]
    change originalRefinementMap r ≫ functorSimplicialSetVertexEquiv _ _
        (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K)) = _
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_comp _ _

set_option maxHeartbeats 500000 in
private theorem localizationPrism_whiskerTarget
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (Dom (J := J) (X := X)) spaces.{u + 1})
    {i : Fin 4} (k : Fin 3)
    (h : k.succAbove (1 : Fin 2) = 2)
    (he : ∃ x : (functorSimplicialSet (Dom (J := J) (X := X)) spaces.{u + 1}) _⦋0⦌,
      ∃ e : Edge x (coconeDiagramVertex (liftedDiagram (localDiagram M dM K))),
        stdSimplex.δ k ≫ stdSimplex.δ i ≫ T = SSet.yonedaEquiv.symm e.edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ localizationPrismTetrahedron T r i 2 =
      SSet.yonedaEquiv.symm (targetRefinement M dM K r).edge := by
  obtain ⟨x, e, he⟩ := he
  have hv := diagramAtVertex_of_edge (stdSimplex.δ i ≫ T) k 1 e he
  rw [h] at hv
  rw [localizationPrismWhisker_last_vertical, hv]
  change originalRefinementMap r ≫ functorSimplicialSetVertexEquiv _ _
      (coconeDiagramVertex (liftedDiagram (localDiagram M dM K))) = _
  rw [Equiv.apply_symm_apply]
  change originalRefinementMap r ≫ liftedDiagram (localDiagram M dM K) = SSet.yonedaEquiv.symm
    ((liftedDiagram (localDiagram M dM K)).app (op ⦋1⦌)
      (edgeULiftUp.{u + 2} (literalRefinementEdge r)).edge)
  exact SSet.yonedaEquiv_symm_comp _ _

private theorem localizationPrism_whiskerMateSource
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (Dom (J := J) (X := X)) spaces.{u + 1})
    {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
    (h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
      SSet.yonedaEquiv.symm (m.map (diagonalFunctor (Dom (J := J) (X := X)) spaces.{u + 1})).edge)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ localizationPrismTetrahedron T r 0 0 =
      SSet.yonedaEquiv.symm (Edge.id (originalComparisonSource (J := J) (X := X) K)).edge := by
  let e := m.map (diagonalFunctor (Dom (J := J) (X := X)) spaces.{u + 1})
  have hv := diagramAtVertex_of_edge (stdSimplex.δ (0 : Fin 4) ≫ T) 2 0 e h
  change diagramAtVertex (stdSimplex.δ (0 : Fin 4) ≫ T) 0 =
    functorSimplicialSetVertexEquiv _ _
      ((diagonalFunctor (Dom (J := J) (X := X)) spaces.{u + 1}).app (op ⦋0⦌) (originalComparisonSource (J := J) (X := X) K)) at hv
  rw [localizationPrismWhisker_first_vertical, hv, diagonalFunctor_vertex, SSet.comp_const,
    ← yonedaEquiv_const_path, Equiv.symm_apply_apply]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
