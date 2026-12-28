module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.BoundedOrdinaryCofinal
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanEdges
import all HigherToposTheory.Chapter7.SpaceColimitComponents

/-! Cofinal restriction identifies the actual source apex and its components
with the checked bounded ordinary colimit. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisDegreeZero

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex HypercoverDisplayedColimit

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P]

/-- The ordinary reindexing lifted to the universe of the chosen full cone. -/
public abbrev ordinaryComparisonShape (P : Type u) [PartialOrder P] : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P))

public instance ordinaryComparisonShape_quasicategory : (ordinaryComparisonShape P).Quasicategory :=
  (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)

public abbrev fullOrdinaryReindex (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op) :
    ordinaryComparisonShape P ⟶ largeComparisonIndex J X :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map
    (boundedOrdinaryReindex i ≫ SSet.opFunctor.map (smallInclusion (.split J X)))

public abbrev chosenSourceCone (K : KanCat.{u}) :=
  spaceColimitCone (largeComparisonIndex J X) ≫
    evalAtVertex (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K)) spaces.{u + 1}

/-- The literal join restriction of the chosen source cone. -/
public abbrev restrictedSourceCone {D : SSet.{u + 2}}
    (f : D ⟶ largeComparisonIndex J X) (K : KanCat.{u}) :
    simplicialRightCone D ⟶ spaces.{u + 1} :=
  simplicialRightConeFunctor.map f ≫ chosenSourceCone K

public theorem restrictedSourceApex_eq {D : SSet.{u + 2}} (f : D ⟶ largeComparisonIndex J X)
    (K : KanCat.{u}) :
    originalComparisonSource (J := J) (X := X) K = colimitConeApex (restrictedSourceCone f K) :=
  (fullColimitComparison_source_isColimit (J := J) (X := X) K).2.2.trans
    (CoskeletalHypercoverEffectivity.FiniteMatchingComparison.coneApex_restrict
      f (chosenSourceCone K)).symm

/-- A stage of the restriction has the original coefficient value at its image. -/
public theorem restrictedSourceStage_eq {D : SSet.{u + 2}} (f : D ⟶ largeComparisonIndex J X)
    (K : KanCat.{u}) (j : D _⦋0⦌) (a : Index (.split J X))
    (h : f.app (op ⦋0⦌) j = originalLiftedStage a) :
    (largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a) =
      (colimitConeDiagram (restrictedSourceCone f K)).app (op ⦋0⦌) j := by
  have hbase : colimitConeDiagram (restrictedSourceCone f K) = f ≫ largeStrictDiagram K := by
    change simplicialRightConeDiagram.app D ≫
      CoskeletalHypercoverEffectivity.FiniteMatchingComparison.restrictRightCone f ≫
      chosenSourceCone K = _
    rw [← Category.assoc,
      CoskeletalHypercoverEffectivity.FiniteMatchingComparison.rightConeDiagram_restrictRightCone,
      Category.assoc, (fullColimitComparison_source_isColimit (J := J) (X := X) K).1]
  rw [hbase]
  exact congrArg ((largeStrictDiagram K).app (op ⦋0⦌)) h.symm

private theorem restrictedSourceLeg_edge {D : SSet.{u + 2}} (f : D ⟶ largeComparisonIndex J X)
    (K : KanCat.{u}) (j : D _⦋0⦌) :
    (colimitConeLeg (restrictedSourceCone f K) j).edge =
      (spaceColimitLeg (largeStrictDiagram K) (f.app (op ⦋0⦌) j)).edge := by
  rw [colimitConeLeg_edge]
  have hleg : (spaceColimitLeg (largeStrictDiagram K) (f.app (op ⦋0⦌) j)).edge =
      (colimitConeLeg (chosenSourceCone K) (f.app (op ⦋0⦌) j)).edge := rfl
  rw [hleg, colimitConeLeg_edge]
  change SSet.yonedaEquiv (_ ≫ _ ≫
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ chosenSourceCone K) = _
  rw [← Functor.map_comp_assoc, prod_comp, Category.id_comp, SSet.const_comp]
  rfl

/-- The component leg of the literal restriction is the full leg transported across
the stage and apex identifications. -/
public theorem restrictedSourceComponents_leg {D : SSet.{u + 2}}
    (f : D ⟶ largeComparisonIndex J X) (K : KanCat.{u})
    (j : D _⦋0⦌) (a : Index (.split J X))
    (h : f.app (op ⦋0⦌) j = originalLiftedStage a) :
    eqToHom (congrArg (fun x => spacesπ₀.obj (HomotopyCategory.mk x))
      (restrictedSourceStage_eq f K j a h)) ≫
        spacesπ₀.map (homMk (colimitConeLeg (restrictedSourceCone f K) j)) =
      spacesπ₀.map (homMk (spaceColimitLeg (largeStrictDiagram K) (originalLiftedStage a))) ≫
        eqToHom (congrArg (fun x => spacesπ₀.obj (HomotopyCategory.mk x))
          (restrictedSourceApex_eq f K)) := by
  have hleg : colimitConeLeg (restrictedSourceCone f K) j =
      (originalComponentLeg K a).ofEq (restrictedSourceStage_eq f K j a h)
        (restrictedSourceApex_eq f K) := by
    apply Edge.ext
    rw [restrictedSourceLeg_edge, h]
    exact congrArg Edge.edge (originalComponentLeg_eq_spaceColimitLeg K a).symm
  rw [hleg, ← originalComponentLeg_eq_spaceColimitLeg]
  have transport {x y x' y' : spaces.{u + 1} _⦋0⦌} (e : Edge x y)
      (hx : x = x') (hy : y = y') :
      eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v)) hx) ≫
          spacesπ₀.map (homMk (e.ofEq hx hy)) =
        spacesπ₀.map (homMk e) ≫
          eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v)) hy) := by
    subst x' y'
    simp only [congrArg, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact transport _ _ _

/-- Restrict the chosen full cone along the actual ordinary cofinal reindexing. -/
@[expose] public def actualOrdinaryCone
    (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op) (K : KanCat.{u}) :
    simplicialRightCone (ordinaryComparisonShape P) ⟶ spaces.{u + 1} :=
  restrictedSourceCone (fullOrdinaryReindex i) K

public theorem isColimitDiagram_actualOrdinaryCone
    {i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op} (hi : IsCofinal i) (K : KanCat.{u}) :
    IsColimitDiagram (actualOrdinaryCone i K) := by
  have h : IsCofinal (fullOrdinaryReindex i) :=
    (isCofinal_cofinalLift_iff _).2
      ((isCofinal_boundedOrdinaryReindex hi).comp (coherent_small_op_cofinal (.split J X)))
  exact (h.isColimitDiagram_reindex_iff (chosenSourceCone K)).2
    (fullColimitComparison_source_isColimit (J := J) (X := X) K).2.1

/-- The restricted cone retains the actual apex of the chosen full cone. -/
public theorem fullBoundedSourceApex_eq (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op) (K : KanCat.{u}) :
    originalComparisonSource (J := J) (X := X) K = colimitConeApex (actualOrdinaryCone i K) :=
  restrictedSourceApex_eq (fullOrdinaryReindex i) K

/-- Transport the component set through the actual cofinal restriction. -/
public def fullBoundedSourceComponentsIso (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op) (K : KanCat.{u}) :
    spacesπ₀.obj (HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K)) ≅
      spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex (actualOrdinaryCone i K))) :=
  eqToIso (congrArg (fun x => spacesπ₀.obj (HomotopyCategory.mk x)) (fullBoundedSourceApex_eq i K))

/-- At an ordinary stage corresponding to an original split hypercover, the
bounded component leg reads the full component leg through the apex isomorphism. -/
public theorem fullBoundedSourceComponents_leg
    (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op) (K : KanCat.{u})
    (j : ordinaryComparisonShape P _⦋0⦌) (a : Index (.split J X))
    (h : (fullOrdinaryReindex i).app (op ⦋0⦌) j = originalLiftedStage a) :
    eqToHom (congrArg (fun x => spacesπ₀.obj (HomotopyCategory.mk x))
      (restrictedSourceStage_eq (fullOrdinaryReindex i) K j a h)) ≫
        spacesπ₀.map (homMk (colimitConeLeg (actualOrdinaryCone i K) j)) =
      spacesπ₀.map (homMk (originalComponentLeg K a)) ≫
        (fullBoundedSourceComponentsIso i K).hom := by
  rw [originalComponentLeg_eq_spaceColimitLeg]
  exact restrictedSourceComponents_leg (fullOrdinaryReindex i) K j a h

/-- Expressing the original comparison edge at the bounded apex preserves
the induced component map, including its specified source coordinate. -/
public theorem fullBoundedSourceComponents_comp (i : nerve P ⟶ (SmallBoundedIndex (.split J X)).op)
    (K : KanCat.{u}) {b : spaces.{u + 1} _⦋0⦌}
    (e : Edge (originalComparisonSource (J := J) (X := X) K) b)
    (z : spacesπ₀.obj (HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K))) :
    mapπ₀ (spacesHom (e.ofEq (fullBoundedSourceApex_eq i K) rfl)).hom
      ((fullBoundedSourceComponentsIso i K).hom z) = mapπ₀ (spacesHom e).hom z := by
  have transport {x y b : spaces.{u + 1} _⦋0⦌} (h : x = y)
      (e : Edge x b) (z : spacesπ₀.obj (HomotopyCategory.mk x)) :
      mapπ₀ (spacesHom (e.ofEq h rfl)).hom
        (eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v)) h) z) =
      mapπ₀ (spacesHom e).hom z := by
    subst y
    rw [eqToHom_refl]
    rfl
  exact transport (fullBoundedSourceApex_eq i K) e z

end

end HigherToposTheory.HoyoisDegreeZero
