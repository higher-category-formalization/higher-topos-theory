module

public import HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

/-! The actual opposite counit component acts on the reversal of the
original chart edge. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
  (homMap homMap_comp vertex vertex_map realizedHomMap)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso

/-- The c60 change of index from the original classifier to the opposite
strict Kan nerve presentation. -/
def chartOppositeStrictTransport : spaces.{u} ⟶ chartOppositeStrictIndex.{u} :=
  E.{u}.inv ≫ toOppositeStrict.{u}.hom

/-- The reversed original edge, in the transported strict index. -/
def chartOppositeStrictReversedEdge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    Edge (SSet.opObjEquiv.symm (chartOppositeStrictVertex y))
      (SSet.opObjEquiv.symm (chartOppositeStrictVertex (chartSmallYonedaSource I))) :=
  opEdge (e.map chartOppositeStrictTransport.{u})

/-- The double reversal is the index map in the actual opposite strict
counit. -/
abbrev chartOppositeDoubleReversal :
    chartOppositeStrictIndex.{u}.op ⟶
      simplicialNerveFunctor.obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u}) :=
  (opFunctorCompOpFunctorIso.app
    (simplicialNerveFunctor.obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u}))).hom

private abbrev doubleVertex (y : spaces.{u} _⦋0⦌) :=
  chartOppositeDoubleReversal.{u}.app (op ⦋0⦌)
    (SSet.opObjEquiv.symm (chartOppositeStrictVertex y))

/-- The actual opposite strict object after undoing the double reversal. -/
abbrev chartOppositeCounitObject (y : spaces.{u} _⦋0⦌) :
    NativeCoherentOpposite.O chartStrictKanEnrichment.{u} :=
  coherentNerveVertexEquiv _ (chartOppositeDoubleReversal.{u}.app (op ⦋0⦌)
    (SSet.opObjEquiv.symm (chartOppositeStrictVertex y)))

private abbrev oppUnit :=
  cgEnrichmentAdjunction.unit.app (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})

/-- The singularization of the transported opposite strict object. -/
abbrev chartOppositeCounitSingularObject (y : spaces.{u} _⦋0⦌) :=
  (cgEnrichmentAdjunction.unit.app
    (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})).obj (chartOppositeCounitObject y)

private abbrev revVertex (y : spaces.{u} _⦋0⦌) : chartOppositeStrictIndex.{u}.op _⦋0⦌ :=
  SSet.opObjEquiv.symm (chartOppositeStrictVertex y)

private theorem oppCounit_obj (y : spaces.{u} _⦋0⦌) :
    chartOppositeStrictCounitFunctor.{u}.obj (vertex R rv (revVertex y)) =
      chartOppositeCounitObject y :=
  (congrArg (coherentRealizationAdjunction.counit.app _).obj
    (vertex_map R rv chartOppositeDoubleReversal.{u} (revVertex y))).trans
      (coherentNerveVertexEquiv_apply (doubleVertex y)).symm

/-- The endpoint of the actual singular-enriched counit compared to the
singularization of the chosen strict object. -/
theorem chartOppositeSingularCounit_obj (y : spaces.{u} _⦋0⦌) :
    chartOppositeStrictSingularCounit.{u}.obj (chartOppositeStrictSingularObject y) =
      chartOppositeCounitSingularObject y := by
  let U := cgEnrichmentAdjunction.unit
  have h := congrArg (fun f : (R.obj chartOppositeStrictIndex.{u}.op) ⟶ _ ↦ f.obj (vertex R rv (revVertex y)))
    (U.naturality chartOppositeStrictCounitFunctor.{u}).symm
  exact h.trans (congrArg oppUnit.{u}.obj (oppCounit_obj y))

/-- The actual evaluated prism map with both test and representing
endpoints transported to the chosen opposite strict singular objects. -/
def chartOppositeCounitNormalizedMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeStrictSourceKan I y).obj ⟶
      (chartOppositeCounitSingularObject y ⟶[SSet.{u + 1}]
        chartOppositeCounitSingularObject (chartSmallYonedaSource I)) :=
  homMap chartOppositeStrictSingularCounit.{u}
    (chartOppositeSingularCounit_obj y) (chartOppositeSingularCounit_obj (chartSmallYonedaSource I))

theorem chartOppositeCounitNormalizedMap_eq (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOppositeCounitNormalizedMap I y = (chartOppositeStrictCounitComponent I y).hom ≫
      eqToHom (congrArg₂ (fun a b : ↑((cgRealizationEnrichmentFunctor.{u + 1} ⋙
        cgSingularEnrichmentFunctor.{u + 1}).obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) ↦
        a ⟶[SSet.{u + 1}] b)
        (chartOppositeSingularCounit_obj y) (chartOppositeSingularCounit_obj (chartSmallYonedaSource I))) := by
  rw [chartOppositeStrictCounitComponent_hom]
  rfl

private theorem oppCounit_component_unit (I : Type u) (y : spaces.{u} _⦋0⦌) :
    let x := chartSmallYonedaSource I
    (realizationSingularUnit chartOppositeStrictIndex.{u}.op).map (vertex R rv (revVertex y))
        (vertex R rv (revVertex x)) ≫ chartOppositeCounitNormalizedMap I y =
      realizedHomMap R rv chartOppositeDoubleReversal.{u} (x := revVertex y) (y := revVertex x) rfl rfl ≫
        counitHom (x := doubleVertex y) (y := doubleVertex x) ≫
          oppUnit.{u}.map (chartOppositeCounitObject y) (chartOppositeCounitObject x) := by
  intro x
  let U₀ := realizationSingularUnit chartOppositeStrictIndex.{u}.op
  let U₁ := oppUnit.{u}
  let F := chartOppositeStrictCounitFunctor.{u}
  let J := chartOppositeStrictSingularCounit.{u}
  have hNat : U₀.comp SSet.{u + 1} J = F.comp SSet.{u + 1} U₁ :=
    (cgEnrichmentAdjunction.unit.naturality F).symm
  have hL := homMap_comp hNat (a := vertex R rv (revVertex y)) (b := vertex R rv (revVertex x))
    rfl rfl (chartOppositeSingularCounit_obj y) (chartOppositeSingularCounit_obj x)
    (congrArg U₁.obj (oppCounit_obj y)) (congrArg U₁.obj (oppCounit_obj x))
  have hR := homMap_comp (F := F) (G := U₁) rfl (oppCounit_obj y) (oppCounit_obj x)
    (show U₁.obj (chartOppositeCounitObject y) = chartOppositeCounitSingularObject y from rfl)
    (show U₁.obj (chartOppositeCounitObject x) = chartOppositeCounitSingularObject x from rfl)
    (congrArg U₁.obj (oppCounit_obj y)) (congrArg U₁.obj (oppCounit_obj x))
  have hF := homMap_comp (F := R.map chartOppositeDoubleReversal.{u})
    (G := coherentRealizationAdjunction.counit.app (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) rfl
    (vertex_map R rv chartOppositeDoubleReversal.{u} (revVertex y))
    (vertex_map R rv chartOppositeDoubleReversal.{u} (revVertex x))
    (coherentNerveVertexEquiv_apply (doubleVertex y)).symm
    (coherentNerveVertexEquiv_apply (doubleVertex x)).symm
    (oppCounit_obj y) (oppCounit_obj x)
  have h₀ : homMap U₀ (a := vertex R rv (revVertex y)) (b := vertex R rv (revVertex x)) rfl rfl =
      U₀.map (vertex R rv (revVertex y)) (vertex R rv (revVertex x)) := by
    simp only [homMap, eqToHom_refl, Category.comp_id]
  have h₁ : homMap U₁ (a := chartOppositeCounitObject y) (b := chartOppositeCounitObject x) rfl rfl =
      U₁.map (chartOppositeCounitObject y) (chartOppositeCounitObject x) := by
    simp only [homMap, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, show realizedHomMap R rv chartOppositeDoubleReversal.{u}
      (x := revVertex y) (y := revVertex x) rfl rfl ≫
      counitHom (x := doubleVertex y) (y := doubleVertex x) =
        homMap F (oppCounit_obj y) (oppCounit_obj x) from hF]
  rw [← h₀, ← h₁, hR]
  exact hL

/-- The original reversed edge maps through the actual opposite-prism
component to its strict counit point followed by the strict singular unit. -/
theorem chartOppositeCounitNormalizedMap_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (chartOppositeStrictReversedEdge I e) ≫
      (Q).map (chartOppositeCounitNormalizedMap I y) =
    Functor.LaxMonoidal.ε Q ≫
      (Q).map (coherentNerveEdgePoint ((chartOppositeStrictReversedEdge I e).map
        chartOppositeDoubleReversal.{u})) ≫
      (Q).map ((cgEnrichmentAdjunction.unit.app
        (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})).map
          (chartOppositeCounitObject y) (chartOppositeCounitObject (chartSmallYonedaSource I))) := by
  let e' := chartOppositeStrictReversedEdge I e
  have h := congrArg (Q).map (oppCounit_component_unit I y)
  simp only [Functor.map_comp] at h
  rw [show singularMappingEdgeClass e' = homotopyEnrichmentEdge e' ≫
      (singularMappingSpaceIso (revVertex y) (revVertex (chartSmallYonedaSource I))).hom from
        singularMappingEdgeClass_eq e', Category.assoc, singularMappingSpaceIso_hom, h]
  change homotopyEnrichmentEdge e' ≫
      homotopyHomMap chartOppositeDoubleReversal.{u} rfl rfl ≫ _ = _
  rw [← Category.assoc, homotopyEnrichmentEdge_map, ← Category.assoc, edgePoint_counit, Category.assoc]

private theorem chartOppositeStrictTransport_double :
    opFunctor.map chartOppositeStrictTransport.{u} ≫ chartOppositeDoubleReversal.{u} =
      opFunctor.map E.{u}.inv ≫ (reversedNerveIso B.{u}).hom := by
  unfold chartOppositeStrictTransport toOppositeStrict chartOppositeDoubleReversal
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hn := opFunctorCompOpFunctorIso.hom.naturality (reversedNerveIso B.{u}).hom
  change opFunctor.map (opFunctor.map (reversedNerveIso B.{u}).hom) ≫
      (opFunctorCompOpFunctorIso.app (N.obj (O B.{u}))).hom =
      (opFunctorCompOpFunctorIso.app Z.{u}.op).hom ≫ (reversedNerveIso B.{u}).hom at hn
  rw [hn, ← Category.assoc _ (opFunctorCompOpFunctorIso.app Z.{u}.op).hom]
  have hd : opFunctor.map (opFunctorCompOpFunctorIso.app Z.{u}).inv ≫
      (opFunctorCompOpFunctorIso.app Z.{u}.op).hom = 𝟙 Z.{u}.op :=
    (opFunctorCompOpFunctorIso.app Z.{u}.op).inv_hom_id
  rw [hd]
  exact congrArg (opFunctor.map E.{u}.inv ≫ ·) (Category.id_comp (reversedNerveIso B.{u}).hom)

private theorem chartOppositeDoubleVertex_eq (y : spaces.{u} _⦋0⦌) :
    doubleVertex y =
      (reversedNerveIso B.{u}).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (chartStrictVertexOf y)) :=
  congrArg (fun f : spaces.{u}.op ⟶ N.obj (O B.{u}) ↦
    f.app (op ⦋0⦌) (SSet.opObjEquiv.symm y)) chartOppositeStrictTransport_double.{u}

/-- After double reversal, the opposite counit uses exactly the opposite
of the strict Kan object in the direct comparison. -/
theorem chartOppositeCounitObject_eq (y : spaces.{u} _⦋0⦌) :
    chartOppositeCounitObject y = op (chartStrictObject y) := by
  change coherentNerveVertexEquiv (O B.{u}) (doubleVertex y) = _
  rw [chartOppositeDoubleVertex_eq]
  exact (coherentNerveVertexEquiv_eval _).trans
    (congrArg op (coherentNerveVertexEquiv_eval (chartStrictVertexOf y)).symm)

private theorem chartOppositeStrictReversedEdge_double (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    ((chartOppositeStrictReversedEdge I e).map chartOppositeDoubleReversal.{u}).edge =
      ((opEdge (chartStrictSourceEdge I e)).map (reversedNerveIso B.{u}).hom).edge := by
  change (opFunctor.map chartOppositeStrictTransport.{u} ≫ chartOppositeDoubleReversal.{u}).app
      (op ⦋1⦌) (opEdge e).edge =
    (opFunctor.map E.{u}.inv ≫ (reversedNerveIso B.{u}).hom).app (op ⦋1⦌) (opEdge e).edge
  rw [chartOppositeStrictTransport_double]

private theorem chartOppositeCounitEdge_val (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    (markedNerveEdge ((chartOppositeStrictReversedEdge I e).map chartOppositeDoubleReversal.{u})).val =
      (markedNerveEdge (chartStrictSourceEdge I e)).op.val := by
  change SSet.yonedaEquiv.symm
      (((chartOppositeStrictReversedEdge I e).map chartOppositeDoubleReversal.{u}).edge) = _
  rw [chartOppositeStrictReversedEdge_double]
  let d := chartStrictSourceEdge I e
  let f : Z.{u}.op ⟶ N.obj (O B.{u}) := (reversedNerveIso B.{u}).hom
  change SSet.yonedaEquiv.symm ((opEdge d).map f).edge =
    opEdgeMap (SSet.yonedaEquiv.symm d.edge) ≫ f
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  apply congrArg (· ≫ f)
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, opEdgeMap, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
  rfl

private theorem oppositeStrictEdgePoint_cast {a b : OpB.{u}}
    {x y : B.{u}} (m : CoherentNerveEdge (C := OpB.{u}) a b) (n : CoherentNerveEdge x y)
    (ha : a = op y) (hb : b = op x) (h : m.val = n.op.val) :
    (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ m) ≫
        eqToHom (congrArg₂ (fun a b : OpB.{u} ↦ a ⟶[SSet.{u + 1}] b) ha hb) =
      (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ n) := by
  subst a b
  obtain rfl : m = n.op := Subtype.ext h
  rw [eqToHom_refl, Category.comp_id, coherentNerveEdgeEquiv_op]
  rfl

/-- The opposite strict Hom endpoints are those of the direct strict Hom
in reverse order. -/
def chartOppositeCounitHomTransport (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeCounitObject y ⟶[SSet.{u + 1}] chartOppositeCounitObject (chartSmallYonedaSource I)) ⟶
      (chartStrictObject (chartSmallYonedaSource I) ⟶[SSet.{u + 1}] chartStrictObject y) :=
  eqToHom (congrArg₂ (fun a b : NativeCoherentOpposite.O chartStrictKanEnrichment.{u} ↦ a ⟶[SSet.{u + 1}] b)
    (chartOppositeCounitObject_eq y) (chartOppositeCounitObject_eq (chartSmallYonedaSource I)))

/-- The c64 opposite strict counit edge gives exactly the original direct
strict edge point after transporting its two endpoints. -/
theorem chartOppositeCounitEdgePoint_eq (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    coherentNerveEdgePoint ((chartOppositeStrictReversedEdge I e).map chartOppositeDoubleReversal.{u}) ≫
      chartOppositeCounitHomTransport I y =
        coherentNerveEdgePoint (chartStrictSourceEdge I e) :=
  oppositeStrictEdgePoint_cast _ _ (chartOppositeCounitObject_eq y)
    (chartOppositeCounitObject_eq (chartSmallYonedaSource I)) (chartOppositeCounitEdge_val I e)

/-- The singular Hom transport induced by the same two strict
opposite endpoints. -/
def chartOppositeCounitSingularHomTransport (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeCounitSingularObject y ⟶[SSet.{u + 1}]
      chartOppositeCounitSingularObject (chartSmallYonedaSource I)) ⟶
      (chartStrictSingularObject (chartSmallYonedaSource I) ⟶[SSet.{u + 1}] chartStrictSingularObject y) :=
  eqToHom (congrArg₂ (fun a b : ↑((cgRealizationEnrichmentFunctor.{u + 1} ⋙
      cgSingularEnrichmentFunctor.{u + 1}).obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) ↦
    a ⟶[SSet.{u + 1}] b)
    (congrArg oppUnit.{u}.obj (chartOppositeCounitObject_eq y))
    (congrArg oppUnit.{u}.obj (chartOppositeCounitObject_eq (chartSmallYonedaSource I))))

private theorem strictOppositeUnit_transport_aux {a b : OpB.{u}} {x y : B.{u}}
    (ha : a = op y) (hb : b = op x) :
    oppUnit.{u}.map a b ≫
        eqToHom (congrArg₂ (fun a b : ↑((cgRealizationEnrichmentFunctor.{u + 1} ⋙
            cgSingularEnrichmentFunctor.{u + 1}).obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) ↦
          a ⟶[SSet.{u + 1}] b)
          (congrArg oppUnit.{u}.obj ha) (congrArg oppUnit.{u}.obj hb)) =
      eqToHom (congrArg₂ (fun a b : OpB.{u} ↦ a ⟶[SSet.{u + 1}] b) ha hb) ≫
        (cgEnrichmentAdjunction.unit.app B.{u}).map x y := by
  subst a b
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- Transport of the opposite Hom commutes with the singular unit on
the same two strict objects. -/
theorem chartOppositeStrictUnit_transport (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (cgEnrichmentAdjunction.unit.app (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})).map
        (chartOppositeCounitObject y) (chartOppositeCounitObject (chartSmallYonedaSource I)) ≫
      chartOppositeCounitSingularHomTransport I y =
        chartOppositeCounitHomTransport I y ≫
          (cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).map
            (chartStrictObject (chartSmallYonedaSource I)) (chartStrictObject y) :=
  strictOppositeUnit_transport_aux (chartOppositeCounitObject_eq y)
    (chartOppositeCounitObject_eq (chartSmallYonedaSource I))

/-- After the c64 opposite prism acts on the reversed edge and both
endpoints pass through the strict singular Hom transport, its point is
the c63 direct counit point on the original edge. -/
theorem chartOppositeCounitNormalizedMap_edge_compare (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (chartOppositeStrictReversedEdge I e) ≫
      (Q).map (chartOppositeCounitNormalizedMap I y) ≫
        (Q).map (chartOppositeCounitSingularHomTransport I y) =
    singularMappingEdgeClass e ≫ (Q).map (chartStrictSingularCounitMap I y) := by
  rw [← Category.assoc, chartOppositeCounitNormalizedMap_edge, chartStrictSingularCounitMap_edge]
  simp only [Category.assoc]
  rw [← Functor.map_comp, chartOppositeStrictUnit_transport, Functor.map_comp]
  rw [← Functor.map_comp_assoc, chartOppositeCounitEdgePoint_eq]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
