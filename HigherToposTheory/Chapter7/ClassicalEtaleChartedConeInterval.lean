module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedCoefficientInterval
import all HigherToposTheory.Chapter7.ClassicalEtaleUniformConeExtension
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation

/-! The actual space-valued colimit cone comparison over a coefficient edge. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem coefficientInterval_vertex {T V : SSet.{v}} {q r : T ⟶ V}
    (H : SSet.Homotopy q r) (i : Fin 2) :
    (functionSpaceVertexEquiv _ _).symm
      ((coefficientInterval H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = ![q, r] i := by
  rw [edge_app (natTransEdge H)]
  fin_cases i <;> exact Equiv.symm_apply_apply _ _

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C}

private theorem liftedCoefficientInterval_isColimit {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (x : (Δ[1] : SSet.{u + 2}) _⦋0⦌) :
    IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
      ((liftedCoefficientInterval J (X := X) f).app (op ⦋0⦌) x)) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
    ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
  rw [coefficientInterval_vertex]
  fin_cases i
  · exact liftedOriginalEvaluationCone_isColimit Y
  · exact liftedOriginalEvaluationCone_isColimit Z

private theorem sourceCoefficientInterval_isColimit {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (x : (Δ[1] : SSet.{u + 2}) _⦋0⦌) :
    IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
      ((sourceCoefficientInterval J (X := X) f).app (op ⦋0⦌) x)) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
    ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
  rw [coefficientInterval_vertex]
  fin_cases i
  · exact boundedSourceCone_isColimit Y
  · exact boundedSourceCone_isColimit Z

variable (hX : IsTerminal X)
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 900000 in
/-- One equivalence compares the actual colimit cones along the original strict
coefficient edge. At the two ends its restriction to the base recovers the
already specified charted comparison edges. -/
private theorem exists_chartedBoundedConeInterval_aux {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let p := boundedIntervalBase J (X := X)
    ∃ t : Edge (functionSpaceVertexEquiv _ _ (liftedCoefficientInterval J (X := X) f))
        (functionSpaceVertexEquiv _ _ (sourceCoefficientInterval J (X := X) f)),
      IsIso (homMk t) ∧
        ((t.map (arrowEndpoint _ 0)).map p).edge =
          (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y).edge ∧
        ((t.map (arrowEndpoint _ 1)).map p).edge =
          (chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Z).edge := by
  let T := UL.obj (BoundedMappingIndex J X)
  let p := boundedIntervalBase J (X := X)
  let : FunctorToTypes.Small.{u + 1} T :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  obtain ⟨e, he, h₀, h₁⟩ := exists_chartedBoundedBaseInterval J hX I hIcof hIw dI f
  obtain ⟨t, ht, htbase⟩ := exists_spaceColimitConeFamilyComparison (I := T)
    (liftedCoefficientInterval_isColimit J (X := X) f)
    (sourceCoefficientInterval_isColimit J (X := X) f) e he
  have h (i : Fin 2) : ((t.map (arrowEndpoint _ i)).map p).edge =
      (e.map (arrowEndpoint _ i)).edge := by
    change (arrowEndpoint _ i ≫ p).app (op ⦋1⦌) t.edge = _
    rw [← LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i p]
    change (arrowEndpoint _ i).app (op ⦋1⦌)
      (((ihom (Δ[1] : SSet.{u + 2})).map p).app (op ⦋1⦌) t.edge) = _
    rw [htbase]
    rfl
  exact ⟨t, ht, (h 0).trans h₀, (h 1).trans h₁⟩


/-- The actual lifted evaluation cone family along the given Kan coefficient interval. -/
public def chartedLiftedEvaluationInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (Δ[1] : SSet.{u + 2}) ⟶
      (ihom (simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (BoundedMappingIndex J X)))).obj spaces.{u + 1} :=
  liftedCoefficientInterval J (X := X) f

/-- The actual bounded source cone family along the given Kan coefficient interval. -/
public def chartedBoundedSourceInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (Δ[1] : SSet.{u + 2}) ⟶
      (ihom (simplicialRightCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (BoundedMappingIndex J X)))).obj spaces.{u + 1} :=
  sourceCoefficientInterval J (X := X) f

/-- The selected edge of the original charted comparison at one coefficient. -/
public def chartedBoundedBaseEdge (Y : KanCat.{u}) :
    Edge (functionSpaceVertexEquiv _ _ (liftedOriginalEvaluationBase J (X := X) Y))
      (functionSpaceVertexEquiv _ _ (originalBoundedSourceBase J (X := X) Y)) :=
  chartedBoundedSourceBaseEdge J hX I hIcof hIw dI Y

/-- The actual colimit cone families over one strict coefficient edge admit an
equivalence whose two base restrictions are the selected charted edges. -/
public theorem exists_chartedBoundedConeInterval {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let T := (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X)
    let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
    ∃ t : Edge (functionSpaceVertexEquiv _ _ (chartedLiftedEvaluationInterval J (X := X) f))
        (functionSpaceVertexEquiv _ _ (chartedBoundedSourceInterval J (X := X) f)),
      IsIso (homMk t) ∧
        ((t.map (arrowEndpoint _ 0)).map p).edge =
          (chartedBoundedBaseEdge J hX I hIcof hIw dI Y).edge ∧
        ((t.map (arrowEndpoint _ 1)).map p).edge =
          (chartedBoundedBaseEdge J hX I hIcof hIw dI Z).edge := by
  unfold chartedLiftedEvaluationInterval chartedBoundedSourceInterval chartedBoundedBaseEdge
  exact exists_chartedBoundedConeInterval_aux J hX I hIcof hIw dI f

end

end HigherToposTheory.HoyoisTestSpaceNaturality
