module

import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.TopologicalNerveCounit
import all HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter1.TopologicalEquivalences
import all HigherToposTheory.Chapter5.LocalizationColimits

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev U := SSet.uliftFunctor.{u+1,u}

private abbrev restrictedHomPresheaf {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (a : D) : SimplicialPresheaf B :=
  (opHom i).comp SSet.{u} (coherentRepresentableDiagram a).presheaf

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedHomPresheaf_action {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (a : D) (x y : B) :
    (restrictedHomPresheaf i a).action x y =
      i.map x y ▷ (i.obj y ⟶[SSet.{u}] a) ≫ eComp SSet.{u} (i.obj x) (i.obj y) a := by
  unfold SimplicialPresheaf.action
  change (β_ _ _).hom ≫ MonoidalClosed.uncurry
    (i.map x y ≫ MonoidalClosed.curry ((β_ _ _).hom ≫
      (𝟙 _) ▷ _ ≫ eComp SSet.{u} (i.obj x) (i.obj y) a)) = _
  rw [uncurry_natural_left, uncurry_curry, id_whiskerRight, Category.id_comp]
  rw [braiding_naturality_right_assoc]
  simp only [SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
private def coherentHomTransformation {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (a : B) :
    ((coherentRepresentableDiagram a).presheaf).Transformation (restrictedHomPresheaf i (i.obj a)) := by
  apply SimplicialPresheaf.Transformation.ofAction (fun x ↦ i.map x a)
  intro x y
  change (enrichedHomPresheaf (𝟙 B) a).action x y ≫ i.map x a =
    _ ◁ i.map y a ≫ (restrictedHomPresheaf i (i.obj a)).action x y
  rw [enrichedHomPresheaf_action, restrictedHomPresheaf_action]
  change ((𝟙 _) ▷ _) ≫ eComp SSet.{u} x y a ≫ i.map x a =
    _ ◁ i.map y a ≫ i.map x y ▷ _ ≫ eComp SSet.{u} (i.obj x) (i.obj y) (i.obj a)
  rw [id_whiskerRight, Category.id_comp, i.map_comp, tensorHom_def', Category.assoc]

private theorem coherentHomTransformation_value {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (a x : B) :
    SimplicialPresheaf.Transformation.mapValue (coherentHomTransformation i a) x = i.map x a := by
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fullyFaithful_printedHomDiagram {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (a : B) (hB : ∀ x, (x ⟶[SSet.{u}] a).KanComplex)
    (hD : ∀ x : D, (x ⟶[SSet.{u}] i.obj a).KanComplex)
    (hf : ∀ x : B, simplicialGeometricWeakEquivalences (i.map x a)) :
    AreHomotopic
      (liftedSimplicialNerveMap (kanLabel (coherentRepresentableDiagram a).presheaf hB))
      (U.map (simplicialNerveFunctor.map (opHom i)) ≫ liftedSimplicialNerveMap
        (kanLabel (coherentRepresentableDiagram (i.obj a)).presheaf hD)) := by
  rw [liftedNerve_precomp, kanLabel_precomp]
  apply kanLabelPrism_homotopic _ _ (coherentHomTransformation i a)
  intro x
  rw [coherentHomTransformation_value]
  exact hf x

private abbrev covariantLabelIndex (K : SSet.{u}) :=
  U.map ((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
    SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
    (reversedNerveIso (realizationSingularCategory K.op)).hom)

set_option backward.isDefEq.respectTransparency false in
private theorem printedCovariantYonedaRestriction_eq_label {K : SSet.{u}} (x : K _⦋0⦌) :
    printedCovariantYonedaRestriction x =
      covariantLabelIndex K ≫ liftedSimplicialNerveMap
        (kanLabel (coherentRepresentableDiagram (realizationSingularCovariantObject x)).presheaf
          (fun b ↦ realizationSingularCategory_kan K.op b _)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let y := s.down
  let a := realizationSingularCovariantObject x
  let z : K.op _⦋0⦌ := SSet.opObjEquiv.symm x
  let F := (topUnit K.op).app d (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y))
  change (printedYonedaMap K.op).app d
    (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y),
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ K.op).app d (SSet.const (X := K) (Y := Δ[0])
        (SSet.yonedaEquiv (𝟙 Δ[0])) |>.app d y))) = _
  rw [printedYonedaMap_simplex, topUnit_const]
  have hF : (SSet.opFunctor.map (topUnit K.op)).app d (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)) =
      SSet.opObjEquiv.symm F := rfl
  change (SimplicialCategoryProduct.pair ((reversedNerveIso _).hom.app d
    ((SSet.opFunctor.map (topUnit K.op)).app d _))
      (constantLabel _ _ a)).comp _ _ = _
  rw [hom_fixed]
  rfl

private abbrev singularMap {K T : SSet.{u}} (G : K ⟶ T) :
    realizationSingularCategory K.op ⟶ realizationSingularCategory T.op :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map (SSet.opFunctor.map G))

set_option backward.isDefEq.respectTransparency false in
private theorem covariantLabelIndex_natural {K T : SSet.{u}} (G : K ⟶ T) :
    U.map G ≫ covariantLabelIndex T =
      covariantLabelIndex K ≫ U.map (simplicialNerveFunctor.map (opHom (singularMap G))) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg U.map
  have h₂ :
      SSet.opFunctor.map (simplicialNerveFunctor.map (singularMap G)) ≫
          (reversedNerveIso (realizationSingularCategory T.op)).hom =
        (reversedNerveIso (realizationSingularCategory K.op)).hom ≫
          simplicialNerveFunctor.map (opHom (singularMap G)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  have h₁ : SSet.opFunctor.map (SSet.opFunctor.map G) ≫
        SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app T.op) =
      SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
        SSet.opFunctor.map (simplicialNerveFunctor.map (singularMap G)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg SSet.opFunctor.map
    exact topologicalCoherentRealizationAdjunction.unit.naturality (SSet.opFunctor.map G)
  have h₀ : G ≫ (SSet.opFunctorCompOpFunctorIso.app T).inv =
      (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map G) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality G
  simp only [← Category.assoc]
  rw [h₀, Category.assoc _ (SSet.opFunctor.map (SSet.opFunctor.map G)), h₁]
  simp only [Category.assoc]
  rw [h₂]

set_option backward.isDefEq.respectTransparency false in
private theorem singularMap_vertex {K T : SSet.{u}} (G : K ⟶ T) (x : K _⦋0⦌) :
    (singularMap G).obj (realizationSingularCovariantObject x) =
      realizationSingularCovariantObject (G.app (op ⦋0⦌) x) := by
  let e := coherentRealizationObjectsIso.{u}
  apply ((e.app T.op).toEquiv).injective
  have h := e.hom.naturality_apply (SSet.opFunctor.map G) (realizationSingularCovariantObject x)
  change (e.hom.app T.op) ((singularMap G).obj (realizationSingularCovariantObject x)) =
    (SSet.opFunctor.map G).app (op ⦋0⦌) ((e.hom.app K.op) (realizationSingularCovariantObject x)) at h
  change e.hom.app T.op ((singularMap G).obj (realizationSingularCovariantObject x)) =
    e.hom.app T.op (e.inv.app T.op (SSet.opObjEquiv.symm (G.app (op ⦋0⦌) x)))
  rw [Iso.inv_hom_id_app_apply, h]
  change (SSet.opFunctor.map G).app (op ⦋0⦌)
    (e.hom.app K.op (e.inv.app K.op (SSet.opObjEquiv.symm x))) = _
  rw [Iso.inv_hom_id_app_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem singularMap_geometric {K T : SSet.{u}} [K.Quasicategory] [T.Quasicategory]
    (G : K ⟶ T) (hG : SimplicialMap.IsFullyFaithful G) (a b : realizationSingularCategory K.op) :
    simplicialGeometricWeakEquivalences ((singularMap G).map a b) := by
  let g := SSet.opFunctor.map G
  have hff := (SimplicialMap.isFullyFaithful_iff_geometric g).2 (isIso_op_enrichedMap hG)
  let J := topologicalCoherentRealization.map g
  change simplicialGeometricWeakEquivalences (cgSingular.map (J.map a b))
  exact (cgSingular_weakEquivalence_iff _).2
    ((isIso_toGeometricHomotopyCategory_map_iff _).1
      ((TopologicalCategory.isFullyFaithful_iff J).1
        ((SimplicialMap.isFullyFaithful_iff_topological g).1 hff) a b))

set_option backward.isDefEq.respectTransparency false in
/-- On the two original coherently specified Yoneda classifiers, restriction
along a fully faithful map is itself an actual natural equivalence. -/
theorem fullyFaithful_covariantYonedaRestriction {K T : SSet.{u}} [K.Quasicategory]
    [T.Quasicategory] (G : K ⟶ T) (hG : SimplicialMap.IsFullyFaithful G) (x : K _⦋0⦌) :
    AreHomotopic (printedCovariantYonedaRestriction x)
      (U.map G ≫ printedCovariantYonedaRestriction (G.app (op ⦋0⦌) x)) := by
  let a := realizationSingularCovariantObject x
  let i := singularMap G
  have h := fullyFaithful_printedHomDiagram i a (fun b ↦ realizationSingularCategory_kan K.op b _)
    (fun b ↦ realizationSingularCategory_kan T.op b _) (fun b ↦ singularMap_geometric G hG b a)
  have hn := h.comp_left (covariantLabelIndex K)
  rw [printedCovariantYonedaRestriction_eq_label, printedCovariantYonedaRestriction_eq_label,
    ← Category.assoc, covariantLabelIndex_natural, Category.assoc]
  have he : i.obj a = realizationSingularCovariantObject (G.app (op ⦋0⦌) x) :=
    singularMap_vertex G x
  rw [← he]
  exact hn

end
end HigherToposTheory.PresentableRepresentability
