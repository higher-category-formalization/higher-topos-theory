module

public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointStage
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter5.SpacesEdges
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter7.SpacesConnectivity
import all HigherToposTheory.Chapter7.WielandNativeCoverComparison
import all HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
import all HigherToposTheory.Chapter7.BoundedMappingRectification

/-! Read the chosen whole-cone comparison at the original leg and its strict counterpart. -/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.HypercoverInitiality

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} {Y : KanCat.{u}}

noncomputable section

private abbrev LiftedIndex (P : Type u) [PartialOrder P] :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve P)

private abbrev stageVertex (j : P) : (LiftedIndex P) _⦋0⦌ :=
  ULift.up (nerveVertex j)

/-- The original coherent cocone evaluated at the Kan coefficient, before reindexing. -/
def originalEvaluationCone (J : GrothendieckTopology C) (X : C) (Y : KanCat.{u}) :=
  boundedMappingCone J X ≫ evalAtVertex (spaces.ofKan Y) spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem strictConeLeg_edge (G : P ⥤ SSet.{u}) (c : Cocone G)
    (hG : ∀ j, (G.obj j).KanComplex) (hc : c.pt.KanComplex) (j : P) :
    ((rightConeEdge (stageVertex j)).map (strictKanCoconeNerve c hG hc)).edge =
      (spacesEdgeOfHom (X := ⟨G.obj j, hG j⟩) (Y := ⟨c.pt, hc⟩)
        (ObjectProperty.homMk (c.ι.app j))).edge := by
  let e := OrdinaryPresheafDensity.liftedNerveEdge
    (Join.edge j (ULift.up 0) : Join.left j ⟶ OrdinaryRightCone.apex P)
  have he : (e.map (liftedOrdinaryRightConeIso P).hom).edge =
      (rightConeEdge (stageVertex j)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [WielandProfiniteSite.liftedConeOrdinaryLeg j]
    change WielandProfiniteSite.mixedJoinLeg _ _ = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (WielandProfiniteSite.mixedJoinLeg _ _))
    exact (Equiv.symm_apply_apply _ _).symm
  change (strictKanCoconeNerve c hG hc).app (op ⦋1⦌) (rightConeEdge (stageVertex j)).edge = _
  rw [← he, strictKanCoconeNerve]
  change (strictKanDiagramNerve _ _).app (op ⦋1⦌)
    ((liftedOrdinaryRightConeIso P).inv.app (op ⦋1⦌)
      ((liftedOrdinaryRightConeIso P).hom.app (op ⦋1⦌) e.edge)) = _
  rw [Iso.hom_inv_id_app_apply]
  dsimp only [e]
  let : ((coconeExtendToRightCone c).obj (Join.left j)).KanComplex := hG j
  let : ((coconeExtendToRightCone c).obj (OrdinaryRightCone.apex P)).KanComplex := hc
  rw [OrdinaryPresheafDensity.liftedNerveEdge_eq, strictKanDiagramNerve_edge_eq_spacesEdge,
    spacesEdge_eq_spacesEdgeOfHom]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeEdge_reindex {I K : SSet.{u + 1}} (f : I ⟶ K) (j : I _⦋0⦌) :
    ((rightConeEdge j).map (simplicialRightConeFunctor.map f)).edge =
      (rightConeEdge (f.app (op ⦋0⦌) j)).edge := by
  change (simplicialRightConeFunctor.map f).app (op ⦋1⦌)
    (rightConeEdge j).edge = _
  change (simplicialRightConeFunctor.map f).app (op ⦋1⦌)
    (SSet.yonedaEquiv (WielandProfiniteSite.mixedJoinLeg (SSet.const j) (𝟙 (Δ[0] : SSet.{u + 1})))) =
      SSet.yonedaEquiv (WielandProfiniteSite.mixedJoinLeg
        (SSet.const (f.app (op ⦋0⦌) j)) (𝟙 (Δ[0] : SSet.{u + 1})))
  rw [← SSet.yonedaEquiv_comp]
  unfold WielandProfiniteSite.mixedJoinLeg
  rw [Category.assoc]
  congr 2
  change simplicialJoinBifunctor.map (SSet.const j ×ₘ 𝟙 _) ≫
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 _) = _
  rw [← Functor.map_comp]
  congr 1
  rw [prod_comp, SSet.const_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coneEquivalenceEdge {I : SSet.{u + 1}}
    {q r : I ⟶ spaces.{u}} (h : AreHomotopic q r) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
      ∀ v, IsIso (homMk (functionSpaceEdgeValue e v)) := by
  obtain ⟨s, hs, ht, hIso⟩ := (areHomotopic_iff_exists_equivalenceEdge q r).1 h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hs ht
  let : (functorSimplicialSet I spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory I spaces.{u}
  let : ((ihom I).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory I spaces.{u}
  let e : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r) :=
    (Edge.mk' s).ofEq hs ht
  have he : IsIso (homMk e) :=
    isIso_homMk_of_edge_eq (Edge.mk' s) e rfl hIso
  refine ⟨e, fun v ↦ ?_⟩
  have hEval : IsIso (homMk (e.map (evalAtVertex v spaces.{u}))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory (evalAtVertex v spaces.{u})).map_isIso (homMk e)
  exact isIso_homMk_of_edge_eq (e.map (evalAtVertex v spaces.{u}))
    (functionSpaceEdgeValue e v) rfl hEval

private abbrev strictCone (R : BoundedKanEvaluation i Y) :=
  strictKanCoconeNerve (colimit.cocone R.diagram) R.kanStage R.kanColimit

abbrev originalIndexVertex (j : P) :=
  (boundedOrdinaryReindex i).app (op ⦋0⦌) (ULift.up (nerveVertex j))

abbrev stageSpace (R : BoundedKanEvaluation i Y) (j : P) : KanCat.{u} :=
  ⟨R.diagram.obj j, R.kanStage j⟩

abbrev colimitSpace (R : BoundedKanEvaluation i Y) : KanCat.{u} :=
  ⟨colimit R.diagram, R.kanColimit⟩

abbrev strictLeg (R : BoundedKanEvaluation i Y) (j : P) :=
  spacesEdgeOfHom (X := stageSpace R j) (Y := colimitSpace R)
    (ObjectProperty.homMk (colimit.ι R.diagram j))

set_option backward.isDefEq.respectTransparency false in
private theorem strictBaseVertex (R : BoundedKanEvaluation i Y) (j : P) :
    (strictCone R).app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (stageVertex j)) =
      spaces.ofKan (stageSpace R j) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (strictKanCoconeNerve_base (colimit.cocone R.diagram)
      R.kanStage R.kanColimit) (op ⦋0⦌)) (stageVertex j)
  exact h.trans (strictKanDiagramNerve_vertex _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem strictApexVertex (R : BoundedKanEvaluation i Y) :
    (strictCone R).app (op ⦋0⦌) (simplicialRightConeVertex (LiftedIndex P)) =
      spaces.ofKan (colimitSpace R) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (strictCoconeApex (colimit.cocone R.diagram) R.kanStage R.kanColimit)

set_option backward.isDefEq.respectTransparency false in
private theorem reindexBaseVertex (j : P) :
    (boundedOrdinaryMappingCone i (spaces.ofKan Y)).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (stageVertex j)) =
        (colimitConeDiagram (originalEvaluationCone J X Y)).app (op ⦋0⦌)
          (originalIndexVertex (i := i) j) := by
  change ((simplicialRightConeDiagram.app _ ≫ boundedOrdinaryMappingCone i
    (spaces.ofKan Y)).app (op ⦋0⦌)) (stageVertex j) =
      ((boundedOrdinaryReindex i ≫ simplicialRightConeDiagram.app _ ≫
        originalEvaluationCone J X Y).app (op ⦋0⦌)) (stageVertex j)
  rw [boundedOrdinaryMappingCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Functor.id_map, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem reindexApexVertex :
    (boundedOrdinaryMappingCone i (spaces.ofKan Y)).app (op ⦋0⦌)
      (simplicialRightConeVertex (LiftedIndex P)) =
        colimitConeApex (originalEvaluationCone J X Y) := by
  change (originalEvaluationCone J X Y).app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map (boundedOrdinaryReindex i)).app (op ⦋0⦌)
        (simplicialRightConeVertex (LiftedIndex P))) = _
  rw [simplicialRightConeVertex_map]
  exact (SSet.yonedaEquiv_comp _ _).symm

private theorem homMk_square_readback {D : SSet.{u + 1}}
    {a b c d a' b' c' d' : D _⦋0⦌}
    {f : Edge a b} {g : Edge a c} {h : Edge b d} {k : Edge c d}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (f' : Edge a' b') (k' : Edge c' d')
    (hf : f.edge = f'.edge) (hk : k.edge = k'.edge)
    (comm : homMk f ≫ homMk h = homMk g ≫ homMk k) :
    homMk f' ≫ homMk (h.ofEq hb hd) = homMk (g.ofEq ha hc) ≫ homMk k' := by
  subst a' b' c' d'
  obtain rfl : f = f' := Edge.ext hf
  obtain rfl : k = k' := Edge.ext hk
  exact comm

set_option backward.isDefEq.respectTransparency false in
/-- One equivalence of whole cones supplies both comparison edges and their
commuting leg square in the homotopy category of spaces. -/
theorem exists_boundedEvaluation_legComparison (R : BoundedKanEvaluation i Y) (j : P) :
    ∃ (s : Edge (spaces.ofKan (stageSpace R j))
          ((colimitConeDiagram (originalEvaluationCone J X Y)).app (op ⦋0⦌)
            (originalIndexVertex (i := i) j)))
      (t : Edge (spaces.ofKan (colimitSpace R)) (colimitConeApex (originalEvaluationCone J X Y))),
      IsIso (homMk s) ∧ IsIso (homMk t) ∧
        homMk (strictLeg R j) ≫ homMk t =
          homMk s ≫ homMk (colimitConeLeg (originalEvaluationCone J X Y)
            (originalIndexVertex (i := i) j)) := by
  obtain ⟨e, he⟩ := exists_coneEquivalenceEdge R.coneComparison
  let l := rightConeEdge (stageVertex j)
  let s := functionSpaceEdgeValue e ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (stageVertex j))
  let t := functionSpaceEdgeValue e (simplicialRightConeVertex (LiftedIndex P))
  refine ⟨s.ofEq (strictBaseVertex R j) (reindexBaseVertex j),
    t.ofEq (strictApexVertex R) reindexApexVertex,
    isIso_homMk_of_edge_eq s _ rfl (he _), isIso_homMk_of_edge_eq t _ rfl (he _), ?_⟩
  apply homMk_square_readback (strictBaseVertex R j) (strictApexVertex R)
    (reindexBaseVertex j) reindexApexVertex _ _ (strictConeLeg_edge _ _ _ _ _) ?_
    (functionSpaceEdgeValue_naturality e l)
  change (originalEvaluationCone J X Y).app (op ⦋1⦌)
    (((rightConeEdge (stageVertex j)).map (simplicialRightConeFunctor.map
      (boundedOrdinaryReindex i))).edge) = _
  rw [rightConeEdge_reindex]
  unfold colimitConeLeg originalIndexVertex
  rfl

end

end HigherToposTheory.HypercoverInitiality
