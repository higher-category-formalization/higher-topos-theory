module

public import HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter2.TopologicalNerveCounit
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

/-!
# Realization–singular representatives for covariant Yoneda

The actual unit of the topological coherent realization adjunction gives the
presentation used for the realization–singular construction in
[HTT §5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338).
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet SimplicialThickening
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev L := SSet.uliftFunctor.{u + 1, u}
attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev thick (d : SimplexCategory) : SmallSimplicialCategory.{u} :=
  cosimplicialThickening.{u}.obj d

private def relabel {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    EnrichedFunctor SSet.{u} A (ULift.{u + 1} B) where
  obj x := ULift.up (F.obj x)
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

private def relabelMap {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    EnrichedFunctor SSet.{u} (ULift.{u + 1} A) (ULift.{u + 1} B) where
  obj x := ULift.up (F.obj x.down)
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

private def liftMap {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    coherentYonedaLift A ⟶ coherentYonedaLift B :=
  enrichedFunctorTransport (C := ULift.{u + 1} A) (D := ULift.{u + 1} B) L.{u} (relabelMap F)

private def relabelEquiv (A B : SmallSimplicialCategory.{u}) :
    (A ⟶ B) ≃ EnrichedFunctor SSet.{u} A (ULift.{u + 1} B) := by
  refine ⟨relabel, fun F ↦ F.comp SSet.{u} (coherentYonedaLiftForgetObject B), ?_, ?_⟩
  · intro F
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ Category.comp_id _)
  · intro F
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ Category.comp_id _)

private def ordinalComparison (d : SimplexCategory) :
    TransportEnrichment L.{u} (thick.{u} d) ≃ thick.{u + 1} d where
  toFun x := ⟨⟨x.as.down⟩⟩
  invFun x := ⟨⟨x.as.down⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ordinalPrecomp (B : SmallSimplicialCategory.{u}) (d : SimplexCategory) :=
  EnrichedFunctor.precompEquiv (C := TransportEnrichment L.{u} (ULift.{u + 1} B))
    (uliftOrdinalEnrichedFunctor.{u, u + 1} d.len) (ordinalComparison.{u} d)
    (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u, u + 1} d.len x.as.down y.as.down).hom
      infer_instance)

private def nerveSimplexEquiv (B : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ) :
    (L.{u}.obj (simplicialNerveFunctor.obj B)).obj d ≃
      (simplicialNerveFunctor.obj (coherentYonedaLift B)).obj d :=
  Equiv.ulift.trans ((relabelEquiv (thick.{u} d.unop) B).trans
    ((enrichedFunctorTransportEquiv L.{u} fullyFaithfulSSetULift).trans
      (ordinalPrecomp B d.unop).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSimplexEquiv_precomp (B : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ)
    (x : (L.{u}.obj (simplicialNerveFunctor.obj B)).obj d) :
    ordinalPrecomp B d.unop (nerveSimplexEquiv B d x) =
      enrichedFunctorTransport L.{u} (relabel x.down) := by
  exact (ordinalPrecomp B d.unop).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The nerve of the lifted enriched category is the lift of its original
nerve. The original object label is carried to the corresponding lifted label. -/
def coherentYonedaLiftNerveIso (B : SmallSimplicialCategory.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj B) ≅
      simplicialNerveFunctor.obj (coherentYonedaLift B) := by
  refine NatIso.ofComponents (fun d ↦ (nerveSimplexEquiv B d).toIso) ?_
  intro d e f
  apply ConcreteCategory.hom_ext
  intro x
  change nerveSimplexEquiv B e ((L.{u}.obj (simplicialNerveFunctor.obj B)).map f x) =
    (cosimplicialThickening.{u + 1}.map f.unop).comp _ (nerveSimplexEquiv B d x)
  apply (ordinalPrecomp B e.unop).injective
  rw [nerveSimplexEquiv_precomp]
  have h := nerveSimplexEquiv_precomp B d x
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h ⊢
  rw [← EnrichedFunctor.comp_assoc]
  change _ = (((uliftOrdinalEnrichedFunctor.{u, u + 1} e.unop.len).comp _
    (SimplicialThickening.functor f.unop.toOrderHom.uliftMap)).comp _
      (nerveSimplexEquiv B d x))
  rw [← uliftOrdinalEnrichedFunctor_naturality, EnrichedFunctor.comp_assoc, h]
  change enrichedFunctorTransport L.{u} (relabel ((cosimplicialThickening.{u}.map f.unop).comp _ x.down)) =
    (enrichedFunctorTransport L.{u} (cosimplicialThickening.{u}.map f.unop)).comp _
      (enrichedFunctorTransport L.{u} (relabel x.down))
  rw [← enrichedFunctorTransport_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coherentYonedaLiftNerveIso_naturality {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) :
    L.{u}.map (simplicialNerveFunctor.map F) ≫ (coherentYonedaLiftNerveIso B).hom =
      (coherentYonedaLiftNerveIso A).hom ≫ simplicialNerveFunctor.map (liftMap F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change nerveSimplexEquiv B d (ULift.up (x.down.comp SSet.{u} F)) =
    (nerveSimplexEquiv A d x).comp SSet.{u + 1} (liftMap F)
  apply (ordinalPrecomp B d.unop).injective
  rw [nerveSimplexEquiv_precomp]
  have h := nerveSimplexEquiv_precomp A d x
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h ⊢
  rw [← EnrichedFunctor.comp_assoc, h, liftMap, ← enrichedFunctorTransport_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On vertices the lifted coherent nerve carries the original object to its lift. -/
theorem coherentYonedaLiftNerveIso_vertex (B : SmallSimplicialCategory.{u})
    (x : (simplicialNerveFunctor.obj B) _⦋0⦌) :
    coherentNerveVertexEquiv (coherentYonedaLift B)
      ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌) (ULift.up x)) =
      coherentYonedaLiftObject (coherentNerveVertexEquiv B x) := by
  rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
  have h := nerveSimplexEquiv_precomp B (op ⦋0⦌) (ULift.up x)
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  exact congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) h

/-- The actual simplicial category with Hom objects `Sing | C[K](x,y) |`. -/
abbrev realizationSingularCategory (K : SSet.{u}) : SmallSimplicialCategory.{u} :=
  cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj K)

/-- The action of a simplicial map on realization–singular categories. -/
abbrev realizationSingularFunctor {A B : SSet.{u}} (f : A ⟶ B) :
    realizationSingularCategory A ⟶ realizationSingularCategory B :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

/-- The realization–singular coherent nerve unit for the opposite index,
reversed and lifted into the universe of the spaces classifier. -/
def realizationSingularCovariantPresentation (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory K.op))).op :=
  L.{u}.map ((opFunctorCompOpFunctorIso.app K).inv ≫
    opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K.op)) ≫
      opFunctor.map (coherentYonedaLiftNerveIso (realizationSingularCategory K.op)).hom

/-- The canonical realization–singular presentation is a categorical equivalence
for every simplicial set in the universe of the space values. -/
theorem realizationSingularCovariantPresentation_isCategoricalEquivalence (K : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (realizationSingularCovariantPresentation K) := by
  let f := topologicalCoherentRealizationAdjunction.unit.app K.op
  have hf : categoricalEquivalences (opFunctor.map f) :=
    (categoricalEquivalences_op_iff f).2 (topologicalCoherentRealizationUnit_isCategoricalEquivalence _).categoricalEquivalences
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map
      (categoricalEquivalences.comp_mem _ _
        (MorphismProperty.of_isIso _ ((opFunctorCompOpFunctorIso.app K).inv)) hf))
    (MorphismProperty.of_isIso _ (opFunctor.map (coherentYonedaLiftNerveIso _).hom))

private abbrev vertexObject {K : SSet.{u}} (x : K _⦋0⦌) :=
  vertex coherentRealization coherentRealizationObjectsIso x

/-- The chosen vertex of the original index specifies an object of `Sing |C[Kᵒᵖ]|`. -/
abbrev realizationSingularCovariantObject {K : SSet.{u}} (x : K _⦋0⦌) :
    realizationSingularCategory K.op :=
  vertex coherentRealization coherentRealizationObjectsIso (opObjEquiv.symm x)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationSingularCovariantPresentation_op (K : SSet.{u}) :
    opFunctor.map (realizationSingularCovariantPresentation K) ≫ (opFunctorCompOpFunctorIso.app _).hom =
      L.{u}.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
        (coherentYonedaLiftNerveIso (realizationSingularCategory K.op)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual topological unit retains the label of the given vertex. -/
theorem realizationSingularCovariantPresentation_vertex {K : SSet.{u}} (x : K _⦋0⦌) :
    (realizationSingularCovariantPresentation K).app (op ⦋0⦌) (ULift.up x) =
      coherentCovariantYonedaVertex (realizationSingularCovariantObject x) := by
  let f := topologicalCoherentRealizationAdjunction.unit.app K.op
  let z := (SSet.opObjEquiv.symm x : K.op _⦋0⦌)
  let t := topologicalCoherentRealization.obj K.op
  let B := realizationSingularCategory K.op
  let v := coherentNerveVertexEquiv (coherentYonedaLift B)
  apply SSet.opObjEquiv.injective
  apply v.injective
  change v ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌) (ULift.up (f.app (op ⦋0⦌) z))) =
    v (v.symm (coherentYonedaLiftObject (realizationSingularCovariantObject x)))
  rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
  apply congrArg coherentYonedaLiftObject
  change topologicalNerveVertexEquiv t (f.app (op ⦋0⦌) z) = vertexObject z
  rw [← topologicalCoherentRealizationCounit_obj, ← vertex_map coherentRealization coherentRealizationObjectsIso f]
  exact congrArg (fun g : t ⟶ t ↦ g.obj (vertexObject z))
    (topologicalCoherentRealizationAdjunction.left_triangle_components K.op)

private theorem realizationSingularCategory_kan (K : SSet.{u})
    (a b : realizationSingularCategory K) : (a ⟶[SSet.{u}] b).KanComplex :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj K) a b

/-- Restrict the original enriched Hom at `a` along the realization–singular
unit, using the actual composition on the singular Homs. -/
@[expose] def realizationSingularHomPresheaf {K : SSet.{u}} (a : coherentRealization.obj K) :
    SimplicialPresheaf (coherentRealization.obj K) :=
  enrichedHomPresheaf (cgEnrichmentAdjunction.unit.app (coherentRealization.obj K)) a

/-- At each original object the presheaf takes the singular complex of the
realization of the original coherent Hom. -/
theorem realizationSingularHomPresheaf_value {K : SSet.{u}} (a b : coherentRealization.obj K) :
    (realizationSingularHomPresheaf a).value b =
      cgSingular.obj (cgGeometricRealization.obj (b ⟶[SSet.{u}] a)) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem realizationSingularHomPresheaf_action {K : SSet.{u}}
    (a b c : coherentRealization.obj K) :
    (realizationSingularHomPresheaf a).action b c =
      (coherentRepresentableDiagram a).presheaf.pointwiseKanReplacement.action b c := by
  unfold realizationSingularHomPresheaf
  rw [enrichedHomPresheaf_action,
    SimplicialPresheaf.pointwiseKanReplacement_action]
  have h : (coherentRepresentableDiagram a).presheaf.action b c = eComp SSet.{u} b c a := by
    unfold coherentRepresentableDiagram
    rw [enrichedHomPresheaf_action]
    change (𝟙 _) ▷ _ ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]
    rfl
  rw [h]
  change _ ≫ (Functor.LaxMonoidal.μ cgSingular _ _ ≫ cgSingular.map
    (Functor.LaxMonoidal.μ cgGeometricRealization _ _ ≫ _)) = _
  rw [Functor.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ cgSingular _ _),
    ← Functor.LaxMonoidal.comp_μ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The restricted Hom is the pointwise realization–singular replacement
of the original representable, including its enriched action. -/
theorem realizationSingularHomPresheaf_eq_pointwiseKanReplacement {K : SSet.{u}}
    (a : coherentRealization.obj K) :
    realizationSingularHomPresheaf a =
      (coherentRepresentableDiagram a).presheaf.pointwiseKanReplacement := by
  refine EnrichedFunctor.ext SSet.{u} (F := realizationSingularHomPresheaf a)
    (G := (coherentRepresentableDiagram a).presheaf.pointwiseKanReplacement) (fun _ ↦ rfl) ?_
  intro b c
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  have h := realizationSingularHomPresheaf_action a c.unop b.unop
  exact (cancel_epi (β_ _ _).hom).mp h

/-- The fixed-object covariant Hom diagram of the realization–singular
presentation, on the original index lifted to the classifier universe. -/
def realizationSingularCovariantYoneda {K : SSet.{u}} (x : K _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u} :=
  coherentCovariantYonedaDiagram (realizationSingularCovariantPresentation K)
    (realizationSingularCovariantObject x) (fun a ↦ realizationSingularCategory_kan K.op a _)

/-- The realization–singular replacement as a label in the lifted opposite
Kan enrichment. -/
def realizationSingularHomLabel {K : SSet.{u}} (a : coherentRealization.obj K) :
    coherentYonedaLift (coherentRealization.obj K) ⟶ coherentOppositeSpaces.{u} :=
  enrichedFunctorTransport (C := ULift.{u + 1} (coherentRealization.obj K)) (D := KanCat.{u}ᵒᵖ)
    L.{u} ((coherentYonedaLiftForgetObject _).comp SSet.{u}
    (coherentKanPresheafLabel ((coherentRepresentableDiagram a).presheaf.pointwiseKanReplacement)
      (SimplicialPresheaf.pointwiseKanReplacement_kanComplex _)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem liftMap_comp_kanLabel {K : SSet.{u}} (a : coherentRealization.obj K) :
    liftMap (cgEnrichmentAdjunction.unit.app (coherentRealization.obj K)) ≫
      coherentRepresentableKanLabel (B := realizationSingularCategory K) a
        (fun b ↦ realizationSingularCategory_kan K b a) = realizationSingularHomLabel a := by
  let B := coherentRealization.obj K
  let C := realizationSingularCategory K
  let j : B ⟶ C := cgEnrichmentAdjunction.unit.app B
  let P := (coherentRepresentableDiagram (B := C) a).presheaf
  let Q := realizationSingularHomPresheaf a
  have hQ (F G : SimplicialPresheaf B) (hF : ∀ b, (F.value b).KanComplex)
      (hG : ∀ b, (G.value b).KanComplex) (h : F = G) :
      coherentKanPresheafLabel F hF = coherentKanPresheafLabel G hG := by
    subst G
    rfl
  unfold realizationSingularHomLabel
  rw [← hQ Q _ (fun b ↦ realizationSingularCategory_kan K (j.obj b) a) _
    (realizationSingularHomPresheaf_eq_pointwiseKanReplacement a)]
  let G := (coherentYonedaLiftForgetObject C).comp SSet.{u} (coherentKanPresheafLabel P
    (fun b ↦ realizationSingularCategory_kan K b a))
  let H := (coherentYonedaLiftForgetObject B).comp SSet.{u} (coherentKanPresheafLabel Q
    (fun b ↦ realizationSingularCategory_kan K (j.obj b) a))
  have hc : (relabelMap j).comp SSet.{u} G = H := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ by with_unfolding_all rfl) (fun b c ↦ ?_)
    change (j.map b.down c.down ≫ (𝟙 _ ≫ P.map (op (j.obj c.down)) (op (j.obj b.down)))) ≫ 𝟙 _ =
      𝟙 _ ≫ Q.map (op c.down) (op b.down)
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    change j.map b.down c.down ≫ MonoidalClosed.curry
        ((β_ _ _).hom ≫ (show EnrichedFunctor SSet.{u} C C from 𝟙 C).map (j.obj b.down) (j.obj c.down) ▷ _ ≫ _) =
      MonoidalClosed.curry ((β_ _ _).hom ≫ j.map b.down c.down ▷ _ ≫ _)
    rw [← curry_natural_left, braiding_naturality_right_assoc]
    change MonoidalClosed.curry (_ ≫ _ ≫ (𝟙 _) ▷ _ ≫ _) = _
    rw [id_whiskerRight, Category.id_comp]
    rfl
  have hh := congrArg (enrichedFunctorTransport (C := ULift.{u + 1} B) (D := KanCat.{u}ᵒᵖ) L.{u}) hc
  rw [enrichedFunctorTransport_comp] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- On reversing the index, the actual simplicial map is obtained by taking
the nerve of the realization–singular replacement of the original enriched
representable. This identifies its action on every simplex. -/
theorem realizationSingularCovariantYoneda_op {K : SSet.{u}} (x : K _⦋0⦌) :
    opFunctor.map (realizationSingularCovariantYoneda x) ≫ (simplicialNerveOppositeIso KanCat.{u}).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.unit.app K.op) ≫
        (coherentYonedaLiftNerveIso (coherentRealization.obj K.op)).hom ≫
        simplicialNerveFunctor.map (realizationSingularHomLabel (realizationSingularCovariantObject x)) ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom := by
  rw [realizationSingularCovariantYoneda, coherentCovariantYonedaDiagram_op,
    realizationSingularCovariantPresentation_op]
  let j := cgEnrichmentAdjunction.unit.app (coherentRealization.obj K.op)
  let η := coherentRealizationAdjunction.unit.app K.op
  let N := simplicialNerveFunctor.{u}
  have hu : L.{u}.map (topologicalCoherentRealizationAdjunction.unit.app K.op) =
      L.{u}.map η ≫ L.{u}.map (N.map j) := by
    exact (congrArg (fun f : K.op ⟶ N.obj (realizationSingularCategory K.op) ↦ L.{u}.map f)
      (Adjunction.comp_unit_app coherentRealizationAdjunction cgEnrichmentAdjunction K.op)).trans
        (L.{u}.map_comp η (N.map j))
  let A := coherentRealization.obj K.op
  let B := realizationSingularCategory K.op
  let a := realizationSingularCovariantObject x
  let g := coherentRepresentableKanLabel a (fun b ↦ realizationSingularCategory_kan K.op b a)
  let r := (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom
  let M := simplicialNerveFunctor.{u + 1}
  change (L.{u}.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
      (coherentYonedaLiftNerveIso B).hom) ≫ M.map g ≫ r =
    L.{u}.map η ≫ (coherentYonedaLiftNerveIso A).hom ≫ M.map (realizationSingularHomLabel a) ≫ r
  rw [hu]
  calc
    _ = L.{u}.map η ≫ ((L.{u}.map (N.map j) ≫ (coherentYonedaLiftNerveIso B).hom) ≫ M.map g ≫ r) := by
      simp only [Category.assoc]
    _ = _ := by
      rw [coherentYonedaLiftNerveIso_naturality (A := A) (B := B) j, Category.assoc,
        ← M.map_comp_assoc, liftMap_comp_kanLabel (K := K.op) a]

set_option backward.isDefEq.respectTransparency false in
/-- At the original vertex `y`, the diagram has the actual value
`Sing | C[Kᵒᵖ](y,x) |` in the original space universe. -/
theorem realizationSingularCovariantYoneda_vertex {K : SSet.{u}} (x y : K _⦋0⦌) :
    (spaces.vertexEquiv ((realizationSingularCovariantYoneda x).app (op ⦋0⦌) (ULift.up y))).obj =
      cgSingular.obj (cgGeometricRealization.obj
        (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv.symm y : K.op _⦋0⦌)
          ⟶[SSet.{u}] vertex coherentRealization coherentRealizationObjectsIso
            (SSet.opObjEquiv.symm x : K.op _⦋0⦌))) := by
  rw [realizationSingularCovariantYoneda, coherentCovariantYonedaDiagram_vertex,
    realizationSingularCovariantPresentation_vertex]
  change _ = cgSingular.obj (cgGeometricRealization.obj
    (vertexObject (SSet.opObjEquiv.symm y : K.op _⦋0⦌) ⟶[SSet.{u}] vertexObject (SSet.opObjEquiv.symm x)))
  simp only [coherentCovariantYonedaVertex, Equiv.apply_symm_apply]
  rfl

/-- The point undercategory over the realization–singular presentation pulls
back to the actual classifier pullback of the fixed-object Hom diagram. -/
def realizationSingularCovariantYonedaPullbackIso {K : SSet.{u}} (x : K _⦋0⦌) :
    Over.mk (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (X := Δ[0]) ((realizationSingularCovariantPresentation K).app (op ⦋0⦌) (ULift.up x))))
      (realizationSingularCovariantPresentation K)) ≅
    Over.mk (pullback.snd pointedSpacesProjection (realizationSingularCovariantYoneda x)) :=
  realizationSingularCovariantPresentation_vertex x ▸
    coherentCovariantYonedaDiagramIso (realizationSingularCovariantPresentation K)
      (realizationSingularCovariantObject x) (fun a ↦ realizationSingularCategory_kan K.op a _)

/-- An equivalence in the original functor quasicategory compares the actual
pointed-spaces pullback to the point undercategory of the canonical presentation. -/
theorem realizationSingularCovariantYoneda_zigzag {K : SSet.{u}} (x : K _⦋0⦌)
    {f : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}}
    (hf : AreHomotopic f (realizationSingularCovariantYoneda x)) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (X := Δ[0]) ((realizationSingularCovariantPresentation K).app (op ⦋0⦌) (ULift.up x))))
        (realizationSingularCovariantPresentation K))) := by
  rw [realizationSingularCovariantPresentation_vertex]
  exact coherentCovariantYonedaDiagram_zigzag (realizationSingularCovariantPresentation K)
    (realizationSingularCovariantObject x) _ hf

/-- Restricting a chosen cocone along the actual realization–singular unit
preserves and reflects its colimit property. -/
theorem realizationSingularCovariantPresentation_colimit_iff (K : SSet.{u})
    (q : simplicialRightCone
      (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory K.op))).op ⟶ spaces.{u}) :
    IsColimitDiagram (simplicialRightConeFunctor.map (realizationSingularCovariantPresentation K) ≫ q) ↔
      IsColimitDiagram q :=
  (isColimitDiagram_restrict_iff
    (isCofinal_of_isCategoricalEquivalence (realizationSingularCovariantPresentation_isCategoricalEquivalence K)) q).symm

/-- Restriction retains the actual apex of the chosen cocone. -/
theorem realizationSingularCovariantPresentation_colimitApex (K : SSet.{u})
    (q : simplicialRightCone
      (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory K.op))).op ⟶ spaces.{u}) :
    colimitConeApex (simplicialRightConeFunctor.map (realizationSingularCovariantPresentation K) ≫ q) =
      colimitConeApex q := by
  apply congrArg SSet.yonedaEquiv
  change simplicialRightConePoint.app _ ≫
    simplicialRightConeFunctor.map (realizationSingularCovariantPresentation K) ≫ q =
      simplicialRightConePoint.app _ ≫ q
  rw [← Category.assoc]
  exact congrArg (· ≫ q)
    ((simplicialRightConePoint.naturality (realizationSingularCovariantPresentation K)).symm.trans
      (Category.id_comp _))

/-- A colimit of a diagram equivalent to the fixed-object realization–singular
Hom diagram is weakly contractible. The index may be any simplicial set
in the universe of the space values. The cone and its apex are the given ones. -/
theorem isWeaklyContractible_colimitApex_of_realizationSingularCovariantYoneda
    {K : SSet.{u}} (x : K _⦋0⦌)
    (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u})
    (hq : IsColimitDiagram q)
    (hf : AreHomotopic (simplicialRightConeDiagram.app _ ≫ q) (realizationSingularCovariantYoneda x)) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj :=
  isWeaklyContractible_colimitApex_of_equivalent_coherentCovariantYoneda
    (realizationSingularCategory_kan K.op) (realizationSingularCovariantPresentation K)
    (realizationSingularCovariantPresentation_isCategoricalEquivalence K)
    (realizationSingularCovariantObject x) q hq hf

end

end HigherToposTheory
