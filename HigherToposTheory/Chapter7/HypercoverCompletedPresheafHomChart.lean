module

public import HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
public import HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# The completed presheaf Hom chart of the bounded hypercover projection

The chart evaluates the Ex∞-completed strict presheaves of the original
hypercovers on the ordinary site nerve. The same chart supplies the fixed
coefficient of the small native Hom diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory DerivedHypercoverColimit HypercoverExInfinity
  CoherentHypercoverIndex HypercoverIndex HypercoverInitiality LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence

universe u v

noncomputable section

attribute [local instance] diagramSimplicialEnrichment prodEnrichment
attribute [local instance 4000] StrictDiagram.kanEnriched
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C]

private abbrev completedStrictProjection {J : GrothendieckTopology C} {X : C} :=
  enrichedFunctorTransport exInfinity (strictDiagramProjection (J := J) (X := X))

private def completedStrictEvaluation {T : Type v} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (Completed.{u} (AllStrict C)))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    EnrichedFunctor SSet.{u} T KanCat.{u} :=
  (pairCompleted α (β.comp _ HypercoverExInfinity.unit)).comp _
    ((enrichedFunctorTransport exInfinity (strictEvaluation (C := C))).comp _ kanCompletion)

private theorem completedStrictEvaluation_precomp {T U : Type v} [EnrichedCategory SSet.{u} T]
    [EnrichedCategory SSet.{u} U] (θ : EnrichedFunctor SSet.{u} U T)
    (α : EnrichedFunctor SSet.{u} T (Completed.{u} (AllStrict C)))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    completedStrictEvaluation (θ.comp _ α) (θ.comp _ β) =
      θ.comp _ (completedStrictEvaluation α β) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [completedStrictEvaluation, EnrichedFunctor.comp, pairCompleted, mergeMaps, eqToHom_refl,
    Category.comp_id, Category.assoc]
  rw [← prod.comp_lift, Category.assoc]

/-- Evaluate a completed simplex of strict presheaves along the ordinary site nerve. -/
private def completedStrictEvaluationMap :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ) ⊗
      SimplicialNerve (Completed.{u} (AllStrict C)) ⟶ spaces.{u} where
  app n := ↾fun p ↦ completedStrictEvaluation p.2
    ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n p.1.down)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨β, α⟩
    let τ := SimplicialThickening.functor θ.unop.toOrderHom.uliftMap
    change completedStrictEvaluation (τ.comp _ α)
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app m ((nerve Cᵒᵖ).map θ β.down)) =
      τ.comp _ (completedStrictEvaluation α ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down))
    rw [← completedStrictEvaluation_precomp]
    congr 1

/-- The presheaf chart on the coherent nerve of completed strict diagrams. -/
private def completedStrictPresheafChart (C : Type u) [SmallCategory C] :
    SimplicialNerve (Completed.{u} (AllStrict C)) ⟶ presheaves (nerve C) :=
  MonoidalClosed.curry completedStrictEvaluationMap ≫
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv)).app spaces.{u}

/-- The original projection factors through the same chart on every completed simplex. -/
private theorem completedPresheafProjection_eq_chart {J : GrothendieckTopology C} {X : C} :
    completedPresheafProjection (J := J) (X := X) =
      SimplicialNerve.map completedStrictProjection ≫ completedStrictPresheafChart C := by
  rw [completedStrictPresheafChart, ← Category.assoc, ← curry_natural_left]
  rfl

private def strictPresheafDiagrams (C : Type u) [SmallCategory C] :
    EnrichedFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) (AllStrict C) :=
  { obj := fun P ↦ ⟨(presheafToStrict C).obj P, trivial⟩
    map := (presheafToStrict C).map
    map_id := (presheafToStrict C).map_id
    map_comp := (presheafToStrict C).map_comp }

/-- The objectwise Ex∞ chart with the original strict presheaves as objects and the completed
original mapping spaces as enriched Homs. -/
def completedPresheafHomChart (C : Type u) [SmallCategory C] :
    SimplicialNerve (Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) ⟶ presheaves (nerve C) :=
  SimplicialNerve.map (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C)) ≫
    completedStrictPresheafChart C

/-- Forgetting the fixed augmentation and applying the Hom chart recovers the exact original
projection, including its action on all completed refinement simplices. -/
theorem completedPresheafProjection_eq_homChart {J : GrothendieckTopology C} {X : C} :
    completedPresheafProjection (J := J) (X := X) =
      SimplicialNerve.map (enrichedFunctorTransport exInfinity
        (forgetAugmentation (A := ObjectClass.split J X))) ≫ completedPresheafHomChart C := by
  rw [completedPresheafProjection_eq_chart, completedPresheafHomChart, ← Category.assoc]
  apply congrArg (· ≫ completedStrictPresheafChart C)
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  change σ.comp _ completedStrictProjection =
    (σ.comp _ (enrichedFunctorTransport exInfinity (forgetAugmentation (A := ObjectClass.split J X)))).comp _
      (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C))
  rw [EnrichedFunctor.comp_assoc, ← enrichedFunctorTransport_comp]
  rfl

variable (C) (J : GrothendieckTopology C) (X : C)

/-- The same completed presheaf category with its Hom universe raised. -/
abbrev raisedCompletedPresheaves : SmallSimplicialCategory.{u + 1} :=
  simplicialEnrichmentULift.{u, u + 1} (Completed.{u} (Cᵒᵖ ⥤ SSet.{u}))

/-- The nerve isomorphism used to move the completed presheaves to the chart's universe. -/
abbrev raisedPresheafNerveIso :=
  simplicialNerveEnrichmentULiftIso.{u, u + 1}
    (ForgetEnrichment SSet.{u} (Completed.{u} (Cᵒᵖ ⥤ SSet.{u})))

/-- The completed presheaf chart evaluated on the raised nerve. -/
def raisedCompletedPresheafHomChart :
    simplicialNerveFunctor.obj (raisedCompletedPresheaves C) ⟶ presheaves (nerve C) :=
  (raisedPresheafNerveIso C).hom ≫ completedPresheafHomChart C

/-- The original strict coefficient as a vertex of the raised completed nerve. -/
def completedCoefficientVertex (P : Cᵒᵖ ⥤ SSet.{u}) :
    (simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).symm P

/-- The image of the original coefficient in the very same chart as the projection. -/
abbrev chartedCoefficientVertex (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (raisedCompletedPresheafHomChart C).app (op ⦋0⦌) (completedCoefficientVertex C P)

/-- The native small Hom from the original projected hypercovers to the charted coefficient. -/
abbrev fixedChartNativeDiagram (P : Cᵒᵖ ⥤ SSet.{u}) :=
  smallMappingDiagram (isLocallySmallQuasicategory_printedPresheaves (nerve C)) (boundedPresheafProjectionOp J X)
    (SSet.const (chartedCoefficientVertex C P))

end
end HigherToposTheory.HoyoisTestSpaceNaturality
