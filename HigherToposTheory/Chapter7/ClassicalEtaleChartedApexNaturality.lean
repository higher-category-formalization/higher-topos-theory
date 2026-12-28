module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedComponentReadback
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBaseNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient

/-! Pass the original bounded base square to the original colimit cones on components. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition
open SmallEtaleLimitSite SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

private def baseComponentsNatTrans {T : SSet.{v+1}} [T.Quasicategory]
    {a b : T ⟶ spaces.{v}} (φ : functorHomotopyObj a ⟶ functorHomotopyObj b) :
    mapHomotopyCategory a ⋙ spacesπ₀ ⟶ mapHomotopyCategory b ⋙ spacesπ₀ where
  app j := spacesπ₀.map (stageValueHom φ (HomotopyCategory.objEquiv j))
  naturality x y g := by
    have := functorSimplicialSet_quasicategory T spaces.{v}
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨r, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    simp only [stageValueHom_edge, Functor.comp_map, mapHomotopyCategory_map_homMk, ← Functor.map_comp]
    exact congrArg spacesπ₀.map (functionSpaceEdgeValue_naturality e r)

private def apexComponentsMap {T : SSet.{v+1}} [T.Quasicategory]
    {q r : simplicialJoin T (Δ[0] : SSet.{v+1}) ⟶ spaces.{v}} (hq : IsColimitDiagram q)
    (φ : functorHomotopyObj (colimitConeDiagram q) ⟶ functorHomotopyObj (colimitConeDiagram r)) :
    (spaceComponentsCocone (K := T) q).pt ⟶ (spaceComponentsCocone (K := T) r).pt :=
  (isColimit_spaceComponentsCocone (K := T) hq).desc
    ((Cocone.precompose (baseComponentsNatTrans φ)).obj (spaceComponentsCocone (K := T) r))

private theorem apexComponentsMap_leg {T : SSet.{v+1}} [T.Quasicategory]
    {q r : simplicialJoin T (Δ[0] : SSet.{v+1}) ⟶ spaces.{v}} (hq : IsColimitDiagram q)
    (φ : functorHomotopyObj (colimitConeDiagram q) ⟶ functorHomotopyObj (colimitConeDiagram r))
    (j : T _⦋0⦌) :
    spacesπ₀.map (homMk (colimitConeLeg q j)) ≫ apexComponentsMap (T := T) hq φ =
      spacesπ₀.map (stageValueHom φ j) ≫ spacesπ₀.map (homMk (colimitConeLeg r j)) :=
  (isColimit_spaceComponentsCocone (K := T) hq).fac
    ((Cocone.precompose (baseComponentsNatTrans φ)).obj (spaceComponentsCocone (K := T) r)) (.mk j)

variable (S : AlgebraicGeometry.Scheme.{u})

private theorem chartedBoundedApex_naturality
    (I : ModelCategory ((Site S)ᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations ((Site S)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Site S)ᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences ((Site S)ᵒᵖ ⥤ SSet.{u}) =
      diagramWeakEquivalences (Site S)ᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations ((Site S)ᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (hS : IsTerminal (⊤_ (Site S))) {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let J := topology S
    let a (K : KanCat.{u}) := chartedBoundedSourceApexEdge J hS I hIcof hIw dI K
    let T := SmallEtaleLimitSite.ClassicalEtaleRestriction.D S
    let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site S))
    letI : (BoundedMappingIndex J (⊤_ (Site S))).Quasicategory :=
      (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
    letI : T.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    apexComponentsMap (T := T) (liftedOriginalEvaluationCone_isColimit (J := J) (X := ⊤_ (Site S)) Y)
        (chartedEvaluatedCoefficient J f) ≫ πEdge (a Z) =
      πEdge (a Y) ≫ apexComponentsMap (T := T) (boundedSourceCone_isColimit (J := J) (X := ⊤_ (Site S)) Y)
        (chartedSourceCoefficient J f) := by
  dsimp only
  let J := topology S
  let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site S))
  let : (BoundedMappingIndex J (⊤_ (Site S))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
  let T := SmallEtaleLimitSite.ClassicalEtaleRestriction.D S
  let : T.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let e (K : KanCat.{u}) := chartedBoundedSourceBaseEdge J hS I hIcof hIw dI K
  let a (K : KanCat.{u}) := chartedBoundedSourceApexEdge J hS I hIcof hIw dI K
  refine originalApexComparison_components_square S (e Y) (e Z) (a Y) (a Z)
    (chartedBoundedSourceApexEdge_leg J hS I hIcof hIw dI Y)
    (chartedBoundedSourceApexEdge_leg J hS I hIcof hIw dI Z)
    _ _ (fun j ↦ spacesπ₀.map (stageValueHom (chartedEvaluatedCoefficient J f) j))
    (fun j ↦ spacesπ₀.map (stageValueHom (chartedSourceCoefficient J f) j))
    (fun j ↦ apexComponentsMap_leg (T := T) _ _ j) (fun j ↦ apexComponentsMap_leg (T := T) _ _ j) ?_
  intro j
  have h := chartedBoundedSourceBase_naturality J hS I hIcof hIw dI f
  rw [← chartedBoundedSourceBaseEdge_class, ← chartedBoundedSourceBaseEdge_class] at h
  have hh := congrArg (fun g ↦ stageValueHom g j) h
  rw [stageValueHom_comp, stageValueHom_comp, stageValueHom_edge, stageValueHom_edge] at hh
  simpa only [← Functor.map_comp] using congrArg spacesπ₀.map hh

end

end HigherToposTheory.HoyoisTestSpaceNaturality
