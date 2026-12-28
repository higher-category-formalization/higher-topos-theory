module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart

/-! Read the whole-chart comparison on the legs of the original colimit cones. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

private theorem exists_chartedBoundedSourceBaseEdge (Y : KanCat.{u}) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X Y)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X Y))),
      homMk e = (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Y).hom := by
  let D := (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X)
  let Q := functorSimplicialSet D spaces.{u+1}
  let hQ : Q.Quasicategory := functorSimplicialSet_quasicategory D spaces.{u+1}
  exact @exists_edge_of_homotopyCategory_hom Q hQ _ _
    (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Y).hom

private def chartedBoundedSourceBaseEdge (Y : KanCat.{u}) :=
  (exists_chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y).choose

private theorem chartedBoundedSourceBaseEdge_class (Y : KanCat.{u}) :
    homMk (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y) =
      (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Y).hom :=
  (exists_chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y).choose_spec

private theorem chartedBoundedSourceBaseEdge_isIso (Y : KanCat.{u}) :
    IsIso (homMk (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y)) := by
  rw [chartedBoundedSourceBaseEdge_class]
  infer_instance

private def chartedBoundedSourceApexEdge (Y : KanCat.{u}) :=
  (exists_boundedSourceCone_legComparison Y (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y)
    (chartedBoundedSourceBaseEdge_isIso J hX I hIcof hIw dI Y)).choose

private theorem chartedBoundedSourceApexEdge_isIso (Y : KanCat.{u}) :
    IsIso (homMk (chartedBoundedSourceApexEdge J hX I hIcof hIw dI Y)) :=
  (exists_boundedSourceCone_legComparison Y (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y)
    (chartedBoundedSourceBaseEdge_isIso J hX I hIcof hIw dI Y)).choose_spec.1

private theorem chartedBoundedSourceApexEdge_leg (Y : KanCat.{u}) (j : _ ) :
    homMk (colimitConeLeg (liftedOriginalEvaluationCone J X Y) j) ≫
        homMk (chartedBoundedSourceApexEdge J hX I hIcof hIw dI Y) =
      homMk (functionSpaceEdgeValue (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y) j) ≫
        homMk (colimitConeLeg (boundedSourceCone J X Y) j) :=
  (exists_boundedSourceCone_legComparison Y (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y)
    (chartedBoundedSourceBaseEdge_isIso J hX I hIcof hIw dI Y)).choose_spec.2 j

end

end HigherToposTheory.HoyoisTestSpaceNaturality
