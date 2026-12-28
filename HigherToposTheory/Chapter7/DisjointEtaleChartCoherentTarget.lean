module

public import HigherToposTheory.Chapter7.DisjointEtaleChartValueLiftPoints
public import HigherToposTheory.Chapter7.PointRestrictionValueLift
public import HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import all HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartValueLiftPoints

/-! The direct target comparison and its point action on the original
value-lifted chart section diagram. -/

public noncomputable section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PlusDiagonalAux
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "P" => spaces.ofKan onePointSpace

private abbrev V : SSet.{u + 2} := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}
private local instance : V.{u}.Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance

private abbrev D : V.{u} ⟶ spaces.{u + 1} := directSingularPointDiagram.{u}
private abbrev T : V.{u} ⟶ spaces.{u + 1} := spacesValueUniverseLift.{u}

private theorem direct_edge_eq {y z : spaces.{u} _⦋0⦌} (e : Edge y z) :
    ((edgeULiftUp.{u + 2} e).map D.{u}).edge =
      (spacesEdgeOfHom (X := chartSingularMappingKan P y) (Y := chartSingularMappingKan P z)
        (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint e)))).edge := by
  let r := SSet.yonedaEquiv.symm e.edge
  have h := map_mappingSpaceDiagram r (SSet.const (SSet.opObjEquiv.symm
    (spaces.ofKan onePointSpace.{u}))) (𝟙 spaces.{u})
  rw [SSet.comp_const, Category.comp_id] at h
  have he := congrArg (fun f ↦ f.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) h
  change D.{u}.app (op ⦋1⦌) (ULift.up (r.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)))) = _ at he
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, show SSet.yonedaEquiv r = e.edge from
    Equiv.apply_symm_apply _ _] at he
  exact he.trans (mappingSpaceDiagram_const_edge _ e)

private theorem direct_vertex_eq (y : spaces.{u} _⦋0⦌) :
    D.{u}.app (op ⦋0⦌) (ULift.up y) = spaces.ofKan (chartSingularMappingKan P y) := by
  let e := (edgeULiftUp.{u + 2} (Edge.id y)).map D.{u}
  let X := chartSingularMappingKan (spaces.ofKan onePointSpace.{u}) y
  let f := spacesEdgeOfHom (X := X) (Y := X)
    (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint (Edge.id y))))
  have h : e.edge = f.edge := direct_edge_eq (Edge.id y)
  exact e.src_eq.symm.trans ((congrArg (spaces.{u + 1}.δ 1) h).trans f.src_eq)

private def directEdgePoint {y : spaces.{u} _⦋0⦌} (e : Edge (spaces.ofKan onePointSpace.{u}) y) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P y)) :=
  homMk (spacesEdgeOfHom (ObjectProperty.homMk (singularEdgePoint e)))

private def directIdPoint :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan
        (spaces.ofKan onePointSpace.{u}) (spaces.ofKan onePointSpace.{u}))) :=
  homMk (spacesEdgeOfHom (ObjectProperty.homMk (eId SSet.{u + 1}
    (printedYonedaObject (spaces.ofKan onePointSpace.{u})))))

private theorem directIdPoint_postcompose {y : spaces.{u} _⦋0⦌}
    (e : Edge (spaces.ofKan onePointSpace.{u}) y) :
    directIdPoint.{u} ≫ homMk (spacesEdgeOfHom (X := chartSingularMappingKan P P)
        (Y := chartSingularMappingKan P y)
        (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint e)))) = directEdgePoint e := by
  dsimp only [directIdPoint, directEdgePoint]
  rw [← homMk_spacesEdgeOfHom_comp]
  apply congrArg (homMk ∘ spacesEdgeOfHom)
  apply ObjectProperty.hom_ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  exact id_cmp (B := realizationSingularCategory spaces.{u}) ((singularEdgePoint e).app n PUnit.unit)

private def directValueEquiv (y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P y))) ≃
    (𝟙_ H ⟶ (Q).obj (chartSingularMappingKan P y).obj) :=
  spacesπ₀CorepresentableBy.homEquiv.trans (geometricPointEquiv _)

private theorem directValueEquiv_edge {y : spaces.{u} _⦋0⦌}
    (e : Edge (spaces.ofKan onePointSpace.{u}) y) :
    directValueEquiv y (directEdgePoint e) = singularMappingEdgeClass e := by
  let v := SSet.unitHomEquiv _ (singularEdgePoint e)
  let X := chartSingularMappingKan (spaces.ofKan onePointSpace.{u}) y
  let m : onePointSpace.{u + 1} ⟶ X := ObjectProperty.homMk (singularEdgePoint e)
  change geometricPointEquiv X.obj (spacesπ₀.map (homMk (spacesEdgeOfHom m))
    (π₀.mk (X := onePointSpace.{u + 1}.obj) PUnit.unit)) = _
  rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom, mapπ₀_mk]
  change geometricPointEquiv X.obj (π₀.mk v) = _
  unfold geometricPointEquiv singularMappingEdgeClass
  rw [Equiv.trans_apply, localizedSimplexEquiv_mk, unitPointEquiv_const]
  exact congrArg (Functor.LaxMonoidal.ε Q ≫ ·) (congrArg (Q).map
    ((SSet.unitHomEquiv _).injective (const_app_zero_vertex (A := 𝟙_ SSet.{u + 1}) v PUnit.unit)))

private abbrev diagramObject (f : V.{u} ⟶ spaces.{u + 1}) :=
  HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)

private def baseComparison : diagramObject D.{u} ≅ diagramObject T.{u} := by
  have h := directSingularPointDiagram_areHomotopic_valueLift.{u}
  unfold AreHomotopic at h
  simp only [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  exact h.some

private theorem values_object (f : V.{u} ⟶ spaces.{u + 1}) :
    (valuesFunctor V.{u} spaces.{u + 1}).obj (diagramObject f) = mapHomotopyCategory f := by
  change mapHomotopyCategory ((functionSpaceVertexEquiv _ _).symm
    (functionSpaceVertexEquiv _ _ f)) = _
  rw [Equiv.symm_apply_apply]

private def baseValues : mapHomotopyCategory D.{u} ≅ mapHomotopyCategory T.{u} :=
  eqToIso (values_object D.{u}).symm ≪≫
    (valuesFunctor V.{u} spaces.{u + 1}).mapIso baseComparison.{u} ≪≫ eqToIso (values_object T.{u})

private def baseAt (y : spaces.{u} _⦋0⦌) :
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P y)) ≅
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk y) :=
  eqToIso (congrArg HomotopyCategory.mk (direct_vertex_eq y).symm) ≪≫
    baseValues.app (HomotopyCategory.mk (ULift.up y))

private theorem baseAt_on_edge {y : spaces.{u} _⦋0⦌} (e : Edge P y) :
    directEdgePoint e ≫ (baseAt y).hom = chartLiftedPointEquiv y (homMk e) := by
  let x := spaces.ofKan onePointSpace.{u}
  let l := edgeULiftUp.{u + 2} e
  let h := mapHomotopyCategory D.{u}
  let t := mapHomotopyCategory T.{u}
  let s := congrArg HomotopyCategory.mk (direct_vertex_eq x)
  let w := congrArg HomotopyCategory.mk (direct_vertex_eq y)
  let idPoint : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      h.obj (HomotopyCategory.mk (ULift.up x)) := directIdPoint.{u} ≫ eqToHom s.symm
  have hid : idPoint ≫ baseValues.hom.app (HomotopyCategory.mk (ULift.up x)) =
      chartLiftedPointEquiv x (𝟙 _) := by
    let ht := ((SimplicialMap.isHFinal_of_isFinal isFinal_onePointSpace.{u + 1}).isTerminal_homotopyCategory).some
    let ht' := IsTerminal.ofIso ht (eqToIso chartValueLift_point.{u}).symm
    exact ht'.hom_ext _ _
  let m := spacesEdgeOfHom (X := chartSingularMappingKan x x) (Y := chartSingularMappingKan x y)
    (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint e)))
  have hedge : l.map D.{u} = m.ofEq (direct_vertex_eq x).symm (direct_vertex_eq y).symm :=
    Edge.ext (direct_edge_eq e)
  have hl : idPoint ≫ h.map (homMk l) = directEdgePoint e ≫ eqToHom w.symm := by
    dsimp only [idPoint, h]
    rw [mapHomotopyCategory_map_homMk, hedge, homMk_ofEq]
    change (directIdPoint.{u} ≫ eqToHom s.symm) ≫ eqToHom s ≫ homMk m ≫ eqToHom w.symm = _
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc, directIdPoint_postcompose]
  have hr : t.map (homMk l) = chartValueLiftFunctor.{u}.map (homMk e) := by
    change _ = t.map ((homotopyCategoryULiftUp.{u + 2} spaces.{u}).map (homMk e))
    rw [homotopyCategoryULiftUp_map]
  have hn := congrArg (idPoint ≫ ·) (baseValues.hom.naturality (homMk l))
  rw [← Category.assoc, ← Category.assoc, hl, hid, hr, ← chartLiftedPointEquiv_comp,
    Category.id_comp] at hn
  exact (Category.assoc _ _ _).symm.trans hn

private theorem baseAt_point (y : spaces.{u} _⦋0⦌)
    (q : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P y))) :
    q ≫ (baseAt y).hom =
      chartLiftedPointEquiv y (singularMappingPointEquiv P y (directValueEquiv y q)) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (singularMappingPointEquiv P y (directValueEquiv y q))
  change Edge (spaces.ofKan onePointSpace.{u}) y at e
  have hq : q = directEdgePoint e := by
    apply (directValueEquiv y).injective
    apply (singularMappingPointEquiv P y).injective
    rw [directValueEquiv_edge, singularMappingPointEquiv_edge]
    exact he.symm
  rw [hq, baseAt_on_edge, directValueEquiv_edge, singularMappingPointEquiv_edge]


abbrev chartDirectSectionDiagram (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  mappingSpaceDiagram (chartPointDiagram K) (b ≫ chartSectionsFunctor I)

/-- The actual chart section functor with its native universe lift on values. -/
abbrev chartLiftedSectionDiagram (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (b ≫ chartSectionsFunctor I) ≫ spacesValueUniverseLift.{u}

private abbrev chartPre (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  (MonoidalClosed.pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (b ≫ chartSectionsFunctor I))).app spaces.{u + 1}

private theorem directChart_eq (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (b ≫ chartSectionsFunctor I) ≫ D.{u} = chartDirectSectionDiagram I b := by
  change _ ≫ directSingularPointDiagram = _
  rw [directSingularPointDiagram, map_mappingSpaceDiagram, SSet.comp_const, Category.comp_id]

abbrev chartSectionDiagramObject {K : SSet.{u + 1}} (f : (SSet.uliftFunctor.{u + 2, u + 1}).obj K ⟶ spaces.{u + 1}) :=
  HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm f)

private theorem chartPre_object (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (f : V.{u} ⟶ spaces.{u + 1}) :
    (mapHomotopyCategory (chartPre I b)).obj (diagramObject f) =
      chartSectionDiagramObject ((SSet.uliftFunctor.{u + 2, u + 1}).map (b ≫ chartSectionsFunctor I) ≫ f) := by
  simp only [chartSectionDiagramObject, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)

private theorem chartPre_source (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    (mapHomotopyCategory (chartPre I b)).obj (diagramObject D.{u}) =
      chartSectionDiagramObject (chartDirectSectionDiagram I b) :=
  (chartPre_object I b D.{u}).trans (congrArg chartSectionDiagramObject (directChart_eq I b))

/-- Restrict the coherent direct point comparison along the original chart
section diagram, with its actual mapping-space and lifted-section endpoints. -/
def chartCoherentTargetComparison (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    chartSectionDiagramObject (chartDirectSectionDiagram I b) ≅ chartSectionDiagramObject (chartLiftedSectionDiagram I b) :=
  eqToIso (chartPre_source I b).symm ≪≫
    (mapHomotopyCategory (chartPre I b)).mapIso baseComparison.{u} ≪≫
    eqToIso (chartPre_object I b T.{u})

/-- The actual original chart unit class followed by the coherent comparison
to literal value-lifted sections. -/
def chartCoherentLiftedUnit (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    chartSectionDiagramObject (mappingSpaceDiagram
      (chartPointDiagram K ≫ opFunctor.map (chartSectionsLeft I)) b) ≅
      chartSectionDiagramObject (chartLiftedSectionDiagram I b) :=
  chartSectionMappingComparison I b ≪≫ chartCoherentTargetComparison I b

private theorem chartEval_vertex {K : SSet.{u + 1}} (f : (SSet.uliftFunctor.{u + 2, u + 1}).obj K ⟶ spaces.{u + 1})
    (k : K _⦋0⦌) :
    (mapHomotopyCategory (evalAtVertex (ULift.up k) spaces.{u + 1})).obj (chartSectionDiagramObject f) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up k)) := by
  simp only [chartSectionDiagramObject, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact congrArg HomotopyCategory.mk (eval_functionSpaceVertex f (ULift.up k))

private theorem chartEval_source (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) :
    (mapHomotopyCategory (evalAtVertex (ULift.up k) spaces.{u + 1})).obj
        (chartSectionDiagramObject (chartDirectSectionDiagram I b)) =
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P
        ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k))) := by
  rw [chartEval_vertex, ← directChart_eq]
  exact congrArg HomotopyCategory.mk (direct_vertex_eq _)

/-- Evaluate the same coherent comparison, with the original singular
mapping space and literal value-lifted section as its endpoints. -/
def chartCoherentTargetEvaluation (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    let z := (b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan P z)) ≅
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk z) :=
  let E := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj K)
    (ULift.up k) spaces.{u + 1})
  eqToIso (chartEval_source I b k).symm ≪≫ E.mapIso (chartCoherentTargetComparison I b) ≪≫
    eqToIso (chartEval_vertex (chartLiftedSectionDiagram I b) k)

private theorem chartEval_pre (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) :
    mapHomotopyCategory (chartPre I b) ⋙
        mapHomotopyCategory (evalAtVertex (ULift.up k) spaces.{u + 1}) =
      mapHomotopyCategory (evalAtVertex (ULift.up ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k))
        spaces.{u + 1}) := by
  let g := evalAtVertex (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj K) (ULift.up k) spaces.{u + 1}
  exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (chartPre I b) g)).symm.trans
    (congrArg mapHomotopyCategory (evalAtVertex_pre _ _))

set_option maxHeartbeats 500000 in
private theorem chartCoherentTargetEvaluation_eq (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    (chartCoherentTargetEvaluation I b k).hom =
      (baseAt ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k)).hom := by
  have hc := Functor.congr_hom (chartEval_pre I b k) baseComparison.{u}.hom
  dsimp only [Functor.comp_map] at hc
  simp only [chartCoherentTargetEvaluation, chartCoherentTargetComparison, baseAt, baseValues,
    Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Functor.map_comp, eqToHom_map,
    NatTrans.comp_app, eqToHom_app, Iso.app_hom, hc]
  simp only [valuesFunctor, valueHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- The point of the literal singular Kan model determined by a geometric
mapping class. -/
def chartSingularKanPoint (x y : spaces.{u} _⦋0⦌) :
    (𝟙_ H ⟶ (Q).obj (chartSingularMappingKan x y).obj) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
        HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan x y))) :=
  (geometricPointEquiv _).symm.trans (spacesπ₀CorepresentableBy.homEquiv
    (Y := HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan x y)))).symm

/-- On the actual coherent comparison, reading a singular point class
gives exactly the previously specified point in the lifted section value. -/
theorem chartCoherentTargetEvaluation_point (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    let z := (b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k
    ∀ a : 𝟙_ H ⟶ (Q).obj (chartSingularMappingKan P z).obj,
      chartSingularKanPoint P z a ≫
        (chartCoherentTargetEvaluation I b k).hom =
          chartSingularSectionLiftEquiv I (b.app (op ⦋0⦌) k) a := by
  intro z a
  rw [chartCoherentTargetEvaluation_eq]
  exact (baseAt_point z ((directValueEquiv z).symm a)).trans
    (congrArg (chartLiftedPointEquiv z ∘ singularMappingPointEquiv P z) (Equiv.apply_symm_apply _ _))

set_option maxHeartbeats 650000 in
/-- Evaluate the coherent composite on the original unit mapping space
and transport its endpoints to the original singular and lifted models. -/
def chartCoherentLiftedUnitEvaluation (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    let y := b.app (op ⦋0⦌) k
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan
      ((chartSectionsLeft I).app (op ⦋0⦌) P) y)) ⟶
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((chartSectionsFunctor I).app (op ⦋0⦌) y)) :=
  let E := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj K)
    (ULift.up k) spaces.{u + 1})
  let h := chartSectionMappingComparison_point_aux I b k
  eqToHom h.choose.symm ≫ E.map (chartCoherentLiftedUnit I b).hom ≫
    eqToHom (chartEval_vertex (chartLiftedSectionDiagram I b) k)

set_option maxHeartbeats 500000 in
private theorem chartCoherentLiftedUnitEvaluation_comp (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    chartCoherentLiftedUnitEvaluation I b k =
      chartSectionMappingEvaluation I b k ≫ (chartCoherentTargetEvaluation I b k).hom := by
  simp only [chartCoherentLiftedUnitEvaluation, chartCoherentLiftedUnit, chartSectionMappingEvaluation,
    chartCoherentTargetEvaluation, Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, eqToIso.hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- Apply the coherent lifted unit to the singular image of the original
corepresented class, read using the actual labeled colimit of chart points. -/
def chartCoherentLiftedUnitPoint (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      chartValueLiftFunctor.{u}.obj
        (HomotopyCategory.mk ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k)) :=
  let x := (chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  let y := b.app (op ⦋0⦌) k
  let a := (singularMappingPointEquiv x y).symm
    ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)
  chartSingularKanPoint x y a ≫ chartCoherentLiftedUnitEvaluation I b k

/-- The coherent composite has the original lifted section action. -/
theorem chartCoherentLiftedUnitPoint_evaluation (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartCoherentLiftedUnitPoint I b k f = chartLiftedPointEquiv _
      (chartMappingClassPointAction I _ (chartSectionMappingEvaluation I b k) f) := by
  let m := chartSectionMappingEvaluation I b k
  let x := (chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  let y := b.app (op ⦋0⦌) k
  let z := (chartSectionsFunctor I).app (op ⦋0⦌) y
  let d := (singularMappingPointEquiv x y).symm
    ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)
  let c := (geometricPointEquiv _).symm d
  let q := chartSingularKanPoint x y d
  change q ≫ chartCoherentLiftedUnitEvaluation I b k = _
  rw [chartCoherentLiftedUnitEvaluation_comp, ← Category.assoc]
  let a : 𝟙_ H ⟶ (Q).obj (chartSingularMappingKan P z).obj :=
    geometricPointEquiv (chartSingularMappingKan P z).obj (spacesπ₀.map m c)
  have ha : q ≫ m = chartSingularKanPoint P z a := by
    apply spacesπ₀CorepresentableBy.homEquiv.injective
    refine (spacesπ₀CorepresentableBy.homEquiv_comp m q).trans ?_
    have hq : spacesπ₀CorepresentableBy.homEquiv q = c := Equiv.apply_symm_apply _ _
    have hc : spacesπ₀CorepresentableBy.homEquiv (chartSingularKanPoint P z a) =
        (geometricPointEquiv (chartSingularMappingKan P z).obj).symm a :=
      Equiv.apply_symm_apply _ _
    rw [hq, hc]
    exact (Equiv.symm_apply_apply (geometricPointEquiv (chartSingularMappingKan P z).obj)
      (spacesπ₀.map m c)).symm
  rw [show chartSectionMappingEvaluation I b k = m from rfl, ha]
  exact chartCoherentTargetEvaluation_point I b k a

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
