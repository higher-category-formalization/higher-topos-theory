module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
public import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! Coefficient transport on the original bounded evaluation cone. -/

open AlgebraicGeometry CategoryTheory MonoidalClosed CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

section Evaluation

variable {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ (ihom spaces.{u}).obj spaces.{u})

public abbrev evaluated (Y : KanCat.{u}) := q ≫ evalAtVertex (spaces.ofKan Y) spaces.{u}

private abbrev coneVertex (i : K _⦋0⦌) :=
  (simplicialRightConeDiagram.app K).app (op ⦋0⦌) i

private abbrev stageFunctor (i : K _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (coneVertex i))

private abbrev apexFunctor : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)

private theorem evalVertexEq (Y : KanCat.{u}) (v : ((ihom spaces.{u}).obj spaces.{u}) _⦋0⦌) :
    (evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌) v =
      ((functionSpaceVertexEquiv _ _).symm v).app (op ⦋0⦌) (spaces.ofKan Y) := by
  let E := functionSpaceVertexEquiv spaces.{u} spaces.{u}
  exact (congrArg ((evalAtVertex (spaces.ofKan Y) spaces.{u}).app (op ⦋0⦌))
    (E.apply_symm_apply v).symm).trans (evalAtVertex_app_functionSpaceVertexEquiv (E.symm v) _)

private abbrev stageEq (Y : KanCat.{u}) (i : K _⦋0⦌) :
    (colimitConeDiagram (evaluated q Y)).app (op ⦋0⦌) i =
      (stageFunctor q i).app (op ⦋0⦌) (spaces.ofKan Y) :=
  evalVertexEq Y (q.app (op ⦋0⦌) (coneVertex i))

private abbrev apexEq (Y : KanCat.{u}) :
    colimitConeApex (evaluated q Y) = (apexFunctor q).app (op ⦋0⦌) (spaces.ofKan Y) :=
  (ColimitCompletion.colimitConeApex_comp q _).trans (evalVertexEq Y (colimitConeApex q))

public def evalCoefficientStage {Y Z : KanCat.{u}} (f : Y ⟶ Z) (i : K _⦋0⦌) :
    HomotopyCategory.mk ((colimitConeDiagram (evaluated q Y)).app (op ⦋0⦌) i) ⟶
      HomotopyCategory.mk ((colimitConeDiagram (evaluated q Z)).app (op ⦋0⦌) i) :=
  eqToHom (congrArg HomotopyCategory.mk (stageEq q Y i)) ≫
    homMk ((spacesEdgeOfHom f).map (stageFunctor q i)) ≫
    eqToHom (congrArg HomotopyCategory.mk (stageEq q Z i).symm)

public def evalCoefficientApex {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    HomotopyCategory.mk (colimitConeApex (evaluated q Y)) ⟶
      HomotopyCategory.mk (colimitConeApex (evaluated q Z)) :=
  eqToHom (congrArg HomotopyCategory.mk (apexEq q Y)) ≫
    homMk ((spacesEdgeOfHom f).map (apexFunctor q)) ≫
    eqToHom (congrArg HomotopyCategory.mk (apexEq q Z).symm)

set_option backward.isDefEq.respectTransparency false in
public theorem evalCoefficient_leg {Y Z : KanCat.{u}} (f : Y ⟶ Z) (i : K _⦋0⦌) :
    homMk (colimitConeLeg (evaluated q Y) i) ≫ evalCoefficientApex q f =
      evalCoefficientStage q f i ≫ homMk (colimitConeLeg (evaluated q Z) i) := by
  obtain ⟨η, hη⟩ := exists_natTrans_evalAtVertex (C := spaces.{u}) (spacesEdgeOfHom f)
  let e := (rightConeEdge i).map q
  have h := η.naturality (homMk e)
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
  have hs := hη (stageFunctor q i) _ (Equiv.apply_symm_apply _ _)
  have ht := hη (apexFunctor q) _ ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp _ _))
  erw [hs, ht] at h
  let c (A : KanCat.{u}) : HomotopyCategory.mk (colimitConeApex (evaluated q A)) ⟶
      .mk ((evaluated q A).app (op ⦋0⦌) (simplicialRightConeVertex K)) :=
    eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _))
  have hl (A : KanCat.{u}) :
      homMk (colimitConeLeg (evaluated q A) i) ≫ c A =
        homMk (e.map (evalAtVertex (spaces.ofKan A) spaces.{u})) :=
    leg_comp_apexCast (evaluated q A) i
  let : IsIso (c Z) := by dsimp only [c]; infer_instance
  apply (cancel_mono (c Z)).1
  erw [← hl Y, ← hl Z] at h
  simpa only [evalCoefficientStage, evalCoefficientApex, c, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    using h

end Evaluation

private abbrev Q (X : Scheme.{u}) := boundedMappingCone (topology X) (⊤_ (Site X))

section Comparison

variable (X : Scheme.{u})

private abbrev D := (SSet.uliftFunctor.{u + 2, u + 1}).obj
  (BoundedMappingIndex (topology X) (⊤_ (Site X)))

private abbrev evLift (Y : KanCat.{u}) :=
  liftedOriginalEvaluationCone (topology X) (⊤_ (Site X)) Y

private abbrev source (Y : KanCat.{u}) :=
  boundedSourceCone (topology X) (⊤_ (Site X)) Y

private abbrev BaseComparison (Y : KanCat.{u}) :=
  Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (evLift X Y)))
    (functionSpaceVertexEquiv _ _ (colimitConeDiagram (source X Y)))

private abbrev ApexComparison (Y : KanCat.{u}) :=
  Edge (colimitConeApex (evLift X Y)) (colimitConeApex (source X Y))

private abbrev πEdge {a b : spaces.{u + 1} _⦋0⦌} (e : Edge a b) :=
  spacesπ₀.map (homMk e)

private abbrev ReadsOriginalLegs {Y : KanCat.{u}} (e : BaseComparison X Y)
    (a : ApexComparison X Y) : Prop :=
  ∀ j, homMk (colimitConeLeg (evLift X Y) j) ≫ homMk a =
    homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg (source X Y) j)

private def originalApexComparison {Y : KanCat.{u}} (e : BaseComparison X Y) (he : IsIso (homMk e)) :
    ApexComparison X Y :=
  (exists_boundedSourceCone_legComparison Y e he).choose

private theorem originalApexComparison_readsLegs {Y : KanCat.{u}}
    (e : BaseComparison X Y) (he : IsIso (homMk e)) :
    ReadsOriginalLegs X e (originalApexComparison X e he) :=
  (exists_boundedSourceCone_legComparison Y e he).choose_spec.2

private theorem evalLiftComponents_hom_ext {Y : KanCat.{u}} {T : Type (u + 1)}
    {f g : spacesπ₀.obj (.mk (colimitConeApex (evLift X Y))) ⟶ T}
    (h : ∀ j, πEdge (colimitConeLeg (evLift X Y) j) ≫ f =
      πEdge (colimitConeLeg (evLift X Y) j) ≫ g) : f = g := by
  let A := HypercoverIndex.ObjectClass.split (topology X) (⊤_ (Site X))
  let : (BoundedMappingIndex (topology X) (⊤_ (Site X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
  let : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply (isColimit_spaceComponentsCocone (K := D X)
    (liftedOriginalEvaluationCone_isColimit (J := topology X) (X := ⊤_ (Site X)) Y)).hom_ext
  intro j
  induction j using HomotopyCategory.rec with | mk j
  exact h j

/-- The chosen apex lift is unique on components for a given base comparison. -/
private theorem originalApexComparison_component_unique {Y : KanCat.{u}}
    (e : BaseComparison X Y) (a b : ApexComparison X Y)
    (ha : ReadsOriginalLegs X e a) (hb : ReadsOriginalLegs X e b) :
    πEdge a = πEdge b := by
  apply evalLiftComponents_hom_ext X
  intro j
  rw [← Functor.map_comp, ← Functor.map_comp, ha, hb]

/-- The component square at the original apex is forced by the component squares of the
base comparison, for the specified maps of original radial legs. -/
private theorem originalApexComparison_components_square {Y Z : KanCat.{u}}
    (eY : BaseComparison X Y) (eZ : BaseComparison X Z)
    (aY : ApexComparison X Y) (aZ : ApexComparison X Z)
    (haY : ReadsOriginalLegs X eY aY) (haZ : ReadsOriginalLegs X eZ aZ)
    (p : spacesπ₀.obj (.mk (colimitConeApex (evLift X Y))) ⟶
      spacesπ₀.obj (.mk (colimitConeApex (evLift X Z))))
    (r : spacesπ₀.obj (.mk (colimitConeApex (source X Y))) ⟶
      spacesπ₀.obj (.mk (colimitConeApex (source X Z))))
    (pj : ∀ j : (D X) _⦋0⦌,
      spacesπ₀.obj (.mk ((colimitConeDiagram (evLift X Y)).app (op ⦋0⦌) j)) ⟶
        spacesπ₀.obj (.mk ((colimitConeDiagram (evLift X Z)).app (op ⦋0⦌) j)))
    (rj : ∀ j : (D X) _⦋0⦌,
      spacesπ₀.obj (.mk ((colimitConeDiagram (source X Y)).app (op ⦋0⦌) j)) ⟶
        spacesπ₀.obj (.mk ((colimitConeDiagram (source X Z)).app (op ⦋0⦌) j)))
    (hp : ∀ j, πEdge (colimitConeLeg (evLift X Y) j) ≫ p =
      pj j ≫ πEdge (colimitConeLeg (evLift X Z) j))
    (hr : ∀ j, πEdge (colimitConeLeg (source X Y) j) ≫ r =
      rj j ≫ πEdge (colimitConeLeg (source X Z) j))
    (hn : ∀ j, pj j ≫ πEdge (functionSpaceEdgeValue eZ j) =
      πEdge (functionSpaceEdgeValue eY j) ≫ rj j) :
    p ≫ πEdge aZ = πEdge aY ≫ r := by
  have hY (j : (D X) _⦋0⦌) :
      πEdge (colimitConeLeg (evLift X Y) j) ≫ πEdge aY =
        πEdge (functionSpaceEdgeValue eY j) ≫ πEdge (colimitConeLeg (source X Y) j) := by
    rw [← Functor.map_comp, ← Functor.map_comp, haY]
  have hZ (j : (D X) _⦋0⦌) :
      πEdge (colimitConeLeg (evLift X Z) j) ≫ πEdge aZ =
        πEdge (functionSpaceEdgeValue eZ j) ≫ πEdge (colimitConeLeg (source X Z) j) := by
    rw [← Functor.map_comp, ← Functor.map_comp, haZ]
  apply evalLiftComponents_hom_ext X
  intro j
  rw [← Category.assoc, hp, Category.assoc, hZ, ← Category.assoc, hn,
    Category.assoc, ← hr, ← Category.assoc, ← hY, Category.assoc]

end Comparison

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
