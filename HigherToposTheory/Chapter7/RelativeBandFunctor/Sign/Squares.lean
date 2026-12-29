module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.LocalSystem
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.DiscreteSlice
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.StrictDiagramEvaluation
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.ProductPreservingDiagramNerve
import HigherToposTheory.Chapter5.SpacesEdges

/-!
# The vertical negation and the positive Cartesian square
-/

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem
open scoped Simplicial

namespace SignSquares
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Keep the two strict squares and the prism oriented as in sign_obstruction. -/
theorem signMovingPrism :
    ∃ plus minus : Zdiagram ⟶ Ediagram,
      plus.hom.app 0 = nerveMap mapId ∧ minus.hom.app 0 = nerveMap mapNeg ∧
      plus.hom.app 1 = signPoint ∧ minus.hom.app 1 = signPoint ∧
      HomotopyCategory.homMk (nerveEdgeOfHom plus) =
        HomotopyCategory.homMk (nerveEdgeOfHom minus) ∧
      HomotopyCategory.homMk ((nerveEdgeOfHom plus).map evaluateArrow) =
        HomotopyCategory.homMk ((nerveEdgeOfHom minus).map evaluateArrow) ∧
      Nonempty (Edge
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom minus).map evaluateArrow))
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom plus).map evaluateArrow))) := by
  obtain ⟨plus, minus, hp, hm, _⟩ := evaluatedPath
  have path : Edge (simplicialHomVertex plus) (simplicialHomVertex minus) :=
    Edge.mk (enrichedSignPath.app (op ⦋1⦌) unitIntervalEdge) hp.symm hm.symm
  have eq := homMk_nerveEdgeOfHom_eq path
  have mapped := congrArg (SSet.mapHomotopyCategory evaluateArrow).map eq
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at mapped
  refine ⟨plus, minus, ?_, ?_, ?_, ?_, eq, mapped,
    (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).mp mapped.symm⟩
  · rw [faceComponent plus 1 0 hp (ComposableArrows.ext₀ rfl) 0]
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ (fun x ↦ prism_zero negIso.hom n x)
  · rw [faceComponent minus 0 1 hm (ComposableArrows.ext₀ rfl) 0]
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ (fun x ↦ prism_one negIso.hom n x)
  · rw [faceComponent plus 1 0 hp (ComposableArrows.ext₀ rfl) 1]
    rfl
  · rw [faceComponent minus 0 1 hm (ComposableArrows.ext₀ rfl) 1]
    rfl

/-- The consumer can supply its own strict representatives in composite-first order. -/
theorem signPrismForSquares (minus plus : Zdiagram ⟶ Ediagram)
    (hm : minus.hom.app 0 = nerveMap mapNeg) (hp : plus.hom.app 0 = nerveMap mapId)
    (bm : minus.hom.app 1 = signPoint) (bp : plus.hom.app 1 = signPoint) :
    Nonempty (Edge
      ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom minus).map evaluateArrow))
      ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom plus).map evaluateArrow))) := by
  obtain ⟨p, m, p₀, m₀, p₁, m₁, _, _, H⟩ := signMovingPrism
  have extSquare (a b : Zdiagram ⟶ Ediagram)
      (h₀ : a.hom.app 0 = b.hom.app 0) (h₁ : a.hom.app 1 = b.hom.app 1) : a = b := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  rw [extSquare minus m (hm.trans m₀.symm) (bm.trans m₁.symm),
    extSquare plus p (hp.trans p₀.symm) (bp.trans p₁.symm)]
  exact H

end
end SignSquares
namespace SignSquares
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def verticalNeg : Discrete ℤ ⥤ Discrete ℤ :=
  Discrete.functor (fun n ↦ Discrete.mk (-n))

def signVertical : Zdiagram ⟶ Zdiagram :=
  ⟨ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ r) (G := ComposableArrows.mk₁ r)
    (nerveMap verticalNeg) (𝟙 pt) (by
      change r ≫ 𝟙 pt = nerveMap verticalNeg ≫ r
      rw [Category.comp_id]
      rfl)⟩

theorem signVertical_zero : signVertical.hom.app 0 = nerveMap verticalNeg := rfl
theorem signVertical_one : signVertical.hom.app 1 = 𝟙 pt := rfl

theorem vertical_comp_plus (plus minus : Zdiagram ⟶ Ediagram)
    (hp : plus.hom.app 0 = nerveMap mapId) (hm : minus.hom.app 0 = nerveMap mapNeg)
    (bp : plus.hom.app 1 = signPoint) (bm : minus.hom.app 1 = signPoint) :
    signVertical ≫ plus = minus := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext i
  change signVertical.hom.app i ≫ plus.hom.app i = minus.hom.app i
  fin_cases i
  · change signVertical.hom.app 0 ≫ plus.hom.app 0 = minus.hom.app 0
    rw [signVertical_zero, hp, hm]
    rfl
  · change signVertical.hom.app 1 ≫ plus.hom.app 1 = minus.hom.app 1
    rw [signVertical_one, bp, bm]
    exact Category.id_comp signPoint

open SSet.HomotopyCategory (homMk)

theorem signVertical_prism :
    ∃ plus minus : Zdiagram ⟶ Ediagram,
      plus.hom.app 0 = nerveMap mapId ∧ minus.hom.app 0 = nerveMap mapNeg ∧
      plus.hom.app 1 = signPoint ∧ minus.hom.app 1 = signPoint ∧
      signVertical ≫ plus = minus ∧
      homMk ((nerveEdgeOfHom minus).map evaluateArrow) =
        homMk ((nerveEdgeOfHom signVertical).map evaluateArrow) ≫
          homMk ((nerveEdgeOfHom plus).map evaluateArrow) ∧
      homMk ((nerveEdgeOfHom signVertical).map evaluateArrow) ≫
        homMk ((nerveEdgeOfHom plus).map evaluateArrow) =
          homMk ((nerveEdgeOfHom plus).map evaluateArrow) ∧
      Nonempty (Edge
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom minus).map evaluateArrow))
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom plus).map evaluateArrow))) := by
  obtain ⟨p, m, hp, hm, bp, bm, _, eq, H⟩ := signMovingPrism
  have comp := vertical_comp_plus p m hp hm bp bm
  have h := HomotopyCategory.homMk_comp_homMk
    ((simplicialNerveCompStruct signVertical p).map evaluateArrow)
  rw [comp] at h
  exact ⟨p, m, hp, hm, bp, bm, comp, h.symm, h.trans eq.symm, H⟩

def verticalEndpoint (j : Fin 2) :=
  ((nerveEdgeOfHom signVertical).map evaluateArrow).map (arrowEndpoint spaces.{0} j)

open EnrichedOrdinaryCategory Enriched.FunctorCategory

theorem vertical_source :
    (spacesHom (verticalEndpoint 0)).hom = nerveMap verticalNeg := by
  let X : KanCat.{0} := ⟨topZ, Zdiagram.property 0⟩
  let f : X ⟶ X := ⟨nerveMap verticalNeg⟩
  suffices hh : spacesHom (verticalEndpoint 0) = f from
    congrArg (fun g : X ⟶ X ↦ g.hom) hh
  refine Eq.trans ?_ (show simplicialNerveEdgeHom (verticalEndpoint 0).edge = f from ?_)
  · exact (Category.id_comp _).trans (Category.comp_id _)
  apply (eHomEquiv SSet.{0}).injective
  refine (eHomEquiv_thickeningFunctorHom (C := KanCat.{0}) (verticalEndpoint 0).edge thickenedIntervalPath).trans ?_
  apply (SSet.unitHomEquiv _).injective
  let j : discreteSimplicialCategory (Cat.of (Fin 2)) := (0 : Fin 2)
  change smul (((StrictDiagram.act A).map j j).app (op ⦋0⦌) (one j _))
    (StrictDiagram.comp (F := A) (G := A) (simplicialHomVertex (show A ⟶ A from signVertical.hom)) 0) =
    (eHomEquiv SSet.{0} f).app (op ⦋0⦌) PUnit.unit
  rw [StrictDiagram.map_one, StrictDiagram.one_smul]
  exact ConcreteCategory.congr_hom (congr_app
    (homEquiv_apply_π SSet.{0} (show A ⟶ A from signVertical.hom) 0) (op ⦋0⦌)) PUnit.unit

private theorem endpoint_id {x : spaces.{0} _⦋0⦌} (e : Edge x x)
    (h : spacesHom e = 𝟙 _) : e = Edge.id x := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  exact (spacesEdgeOfHom_spacesHom e).symm.trans
    ((congrArg spacesEdgeOfHom (h.trans (spacesHom_id _).symm)).trans
      (spacesEdgeOfHom_spacesHom (Edge.id _)))

theorem vertical_target : verticalEndpoint 1 = Edge.id _ := by
  apply endpoint_id
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun i ↦ Discrete.ext (Subsingleton.elim _ _))
    (fun _ _ ↦ Subsingleton.elim _ _)

end
end SignSquares

end

section
open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem
open scoped Simplicial

namespace SignSquares
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem evaluatedDiagram (F : D) :
    arrowVertexEquiv spaces.{0}
      (evaluateArrow.app (op ⦋0⦌) ((simplicialNerveVertexEquiv D).symm F)) =
    interval ≫ strictKanDiagramNerve F.obj F.property := by
  have h := ProductPreservingDiagramModel.evalMap_vertex F
  rw [Equiv.eq_symm_apply] at h
  exact congrArg (interval ≫ ·) h

private theorem evaluatedSlice (F : D) :
    evaluateArrow.app (op ⦋0⦌) ((simplicialNerveVertexEquiv D).symm F) =
      (overcategoryArrow (SSet.const (spaces.ofKan (@KanCat.of _ (F.property 1))))).app
        (op ⦋0⦌) (overcategoryVertex (@spacesEdge _ _ (F.property 0) (F.property 1)
          (F.obj.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))) := by
  apply (arrowVertexEquiv spaces.{0}).injective
  rw [evaluatedDiagram]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, interval, Equiv.apply_symm_apply,
    strictKanDiagramNerve_edge_eq_spacesEdge]
  symm
  change (arrowVertexEdge ((overcategoryArrow _).app _ _)).edge = _
  rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]

local instance : topZ.KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : pt.KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (nerve Total).KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (nerve Base).KanComplex := kanComplex_nerve_of_isGroupoid _

theorem evaluateArrow_source :
    evaluateArrow.app (op ⦋0⦌) ((simplicialNerveVertexEquiv D).symm Zdiagram) =
      (overcategoryArrow (SSet.const (spaces.ofKan (KanCat.of pt)))).app (op ⦋0⦌)
        (overcategoryVertex (spacesEdge r)) :=
  evaluatedSlice Zdiagram

theorem evaluateArrow_target :
    evaluateArrow.app (op ⦋0⦌) ((simplicialNerveVertexEquiv D).symm Ediagram) =
      (overcategoryArrow (SSet.const (spaces.ofKan (KanCat.of (nerve Base))))).app (op ⦋0⦌)
        (overcategoryVertex (spacesEdge (nerveMap proj))) :=
  evaluatedSlice Ediagram

end
end SignSquares
namespace SignSquares
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance : topZ.KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : pt.KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (nerve Total).KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (nerve Base).KanComplex := kanComplex_nerve_of_isGroupoid _

open MonoidalCategory EnrichedOrdinaryCategory Enriched.FunctorCategory

private def diagonal (d : Fin 2 ⥤ D) : Fin 2 × Fin 2 ⥤ KanCat.{0} where
  obj p := ⟨(d.obj p.1).obj.obj p.2, (d.obj p.1).property p.2⟩
  map {p q} f := ObjectProperty.homMk
    ((d.obj p.1).obj.map f.2 ≫ (d.map f.1).hom.app q.2)
  map_id p := by
    apply ObjectProperty.hom_ext
    dsimp
    simp
  map_comp {p q r} f g := by
    apply ObjectProperty.hom_ext
    dsimp
    simp [Category.assoc]

private theorem pairComponent {F G : D} (v : F ⟶ G) {a b : Fin 2} (u : a ⟶ b)
    (t : SimplexCategoryᵒᵖ) :
    StrictDiagram.smul ((eHomEquiv SSet.{0} (F.obj.map u)).app t PUnit.unit)
      (StrictDiagram.comp (F := F.obj) (G := G.obj)
        ((eHomEquiv SSet.{0} v).app t PUnit.unit) b) =
    (eHomEquiv SSet.{0} (F.obj.map u ≫ v.hom.app b)).app t PUnit.unit := by
  rw [eHomEquiv_comp]
  exact congrArg (StrictDiagram.smul ((eHomEquiv SSet.{0} (F.obj.map u)).app t PUnit.unit))
    congr($(homEquiv_apply_π SSet.{0} v.hom b).app t PUnit.unit)

private theorem pairChain {n : ℕ} (d : Fin 2 ⥤ D)
    (x y : ComposableArrows (Fin 2) n) :
    pairing (discreteNerveChain y) (ordinaryChainSimplex (x ⋙ d)) =
      ordinaryChainSimplex (x.prod' y ⋙ diagonal d) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) fun i j ↦ ?_
  refine (Category.comp_id _).trans ?_
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro p
  have h := pathDownLE (i := i) (j := j) (p.obj 0)
  rw [ordinaryChainSimplex_map _ i j h]
  unfold pairing
  dsimp only
  rw [ordinaryChainSimplex_map _ i j h]
  exact pairComponent (d.map (x.map (homOfLE h))) (y.map (homOfLE h)) t

private def forgetKan : D ⥤ Fin 2 ⥤ SSet.{0} :=
  ObjectProperty.ι (fun F : Fin 2 ⥤ SSet.{0} ↦ ∀ a, (F.obj a).KanComplex)

private def liftIndex : Fin 2 × Fin 2 ⥤ SquarePoset.{0} where
  obj p := ⟨p⟩
  map f := homOfLE (ULift.up_le.2 ⟨leOfHom f.1, leOfHom f.2⟩)

private theorem diagonal_eq (d : Fin 2 ⥤ D) (G : Fin 2 ⥤ Fin 2 ⥤ SSet.{0})
    (h : d ⋙ forgetKan = G)
    (k : ∀ a : SquarePoset.{0}, ((squarePosetDiagram G).obj a).KanComplex) :
    diagonal d = liftIndex ⋙ strictKanDiagram (squarePosetDiagram G) k := by
  subst G
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun p q f ↦ ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ObjectProperty.hom_ext
  exact (d.map f.1).hom.naturality f.2

private theorem positiveDiagram (plus : Zdiagram ⟶ Ediagram)
    (hp : plus.hom.app 0 = nerveMap mapId) (bp : plus.hom.app 1 = signPoint) :
    diagonal (ComposableArrows.mk₁ plus) = liftIndex ⋙ strictKanDiagram
      (strictSquareDiagram (nerveMap mapId) r (nerveMap proj) signPoint signStrictPullback.w)
      (strictSquareDiagram_kanComplex _ _ _ _ _) := by
  apply diagonal_eq
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ComposableArrows.hom_ext₁ hp bp

/-- The first coordinate of the strict square runs along the transformation.
Evaluation takes the diagram index first, hence the swap in horizontalArrowDiagram. -/
theorem positiveSquare (plus : Zdiagram ⟶ Ediagram)
    (hp : plus.hom.app 0 = nerveMap mapId) (bp : plus.hom.app 1 = signPoint) :
    SSet.yonedaEquiv.symm ((nerveEdgeOfHom plus).map evaluateArrow).edge =
      horizontalArrowDiagram (strictKanSquareNerve (nerveMap mapId) r (nerveMap proj)
        signPoint signStrictPullback.w) := by
  change SSet.yonedaEquiv.symm (evaluateArrow.app (op ⦋1⦌) (nerveEdgeOfHom plus).edge) = _
  rw [← SSet.yonedaEquiv_symm_comp, evaluateArrow, ← MonoidalClosed.curry_natural_left,
    horizontalArrowDiagram, strictKanSquareNerve_eq]
  congr 1
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨y, x⟩
  have h := pairChain (ComposableArrows.mk₁ plus)
    (stdSimplex.asOrderHom x).monotone.functor (stdSimplex.asOrderHom y).monotone.functor
  rw [positiveDiagram plus hp bp] at h
  refine Eq.trans ?_ (h.trans ?_)
  · change pairing (discreteNerveChain (interval.app n y).down) _ = _
    have hi : (interval.app n y).down = (stdSimplex.asOrderHom y).monotone.functor := by
      apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
      intro i
      change (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))).obj
        (stdSimplex.asOrderHom y i) = stdSimplex.asOrderHom y i
      generalize stdSimplex.asOrderHom y i = j
      fin_cases j <;> rfl
    rw [hi]
    change pairing _ ((SSet.yonedaEquiv.symm ((ordinaryToSimplicialNerve D).app (op ⦋1⦌)
      (ComposableArrows.mk₁ plus))).app n x) = _
    rw [← SSet.yonedaEquiv_symm_comp]
    rfl
  · rfl

open scoped SSet.modelCategoryQuillen
attribute [local instance] signFibration

theorem positiveCartesian (plus : Zdiagram ⟶ Ediagram)
    (hp : plus.hom.app 0 = nerveMap mapId) (bp : plus.hom.app 1 = signPoint) :
    HigherToposTheory.IsCartesianEdge (arrowEndpoint spaces.{0} 1)
      (SSet.yonedaEquiv.symm ((nerveEdgeOfHom plus).map evaluateArrow).edge) := by
  rw [positiveSquare plus hp bp, isCartesianEdge_horizontalArrowDiagram_iff]
  exact isPullbackSquare_strictKanSquareNerve _ _ _ _ signStrictPullback

def positiveRepresentative : Zdiagram ⟶ Ediagram :=
  ObjectProperty.homMk (ComposableArrows.homMk₁ (nerveMap mapId) signPoint
    signStrictPullback.w.symm)

theorem positiveRepresentative_cartesian :
    HigherToposTheory.IsCartesianEdge (arrowEndpoint spaces.{0} 1)
      (SSet.yonedaEquiv.symm ((nerveEdgeOfHom positiveRepresentative).map evaluateArrow).edge) :=
  positiveCartesian positiveRepresentative rfl rfl

end
end SignSquares

end
