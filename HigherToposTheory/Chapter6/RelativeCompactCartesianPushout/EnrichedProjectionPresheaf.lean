module

import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYoneda

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory BraidedCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- Projection of an enriched Hom gives a transformation of the original
restricted presheaves, with its actual Hom map as component. -/
private def enrichedHomPresheaf_post
    {B D E : SmallSimplicialCategory.{u}} (i : B ⟶ D) (p : D ⟶ E) (v : D) :
    (enrichedHomPresheaf i v).Transformation (enrichedHomPresheaf (i ≫ p) (p.obj v)) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ p.map (i.obj x) v) (fun x y ↦ by
    rw [enrichedHomPresheaf_action, enrichedHomPresheaf_action, Category.assoc, p.map_comp]
    change i.map x y ▷ (i.obj y ⟶[SSet.{u}] v) ≫
      (p.map (i.obj x) (i.obj y) ⊗ₘ p.map (i.obj y) v) ≫ _ =
      (x ⟶[SSet.{u}] y) ◁ p.map (i.obj y) v ≫
        (i.map x y ≫ p.map (i.obj x) (i.obj y)) ▷ _ ≫ _
    rw [← Category.assoc, ← Category.assoc]
    congr 1)

@[simp] private theorem enrichedHomPresheaf_post_map
    {B D E : SmallSimplicialCategory.{u}} (i : B ⟶ D) (p : D ⟶ E) (v : D) (x : B) :
    SimplicialPresheaf.Transformation.mapValue (enrichedHomPresheaf_post i p v) x =
      p.map (i.obj x) v :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _


private abbrev U := SSet.uliftFunctor.{u + 1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev rsUnit (A : SSet.{u}) : A ⟶ N.obj (realizationSingularCategory A) :=
  topologicalCoherentRealizationAdjunction.unit.app A

private abbrev rsIndex (A : SSet.{u}) :=
  U.map (SSet.opFunctor.map (rsUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom)

private theorem printedYonedaPresheaf_eq_enrichedLabel {A : SSet.{u}} (a : A _⦋0⦌) :
    printedYonedaPresheaf a = rsIndex A ≫ liftedSimplicialNerveMap
      (kanLabel (coherentRepresentableDiagram (printedYonedaObject a)).presheaf
        (fun b ↦ singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj A) b
          (printedYonedaObject a))) := by
  apply reversedPresheaf_injective
  let h (b : realizationSingularCategory A) := singularEnrichmentHom_kanComplex
    (topologicalCoherentRealization.obj A) b (printedYonedaObject a)
  refine Eq.trans ?_ (reversedPresheaf_from_label (rsUnit A)
    (coherentKanPresheafLabel (coherentRepresentableDiagram (printedYonedaObject a)).presheaf h)).symm
  rw [reversedPresheaf, printedYonedaPresheaf_eq,
    coherentCovariantYonedaDiagram_op, printedYonedaPresheafPresentation_op,
    Category.assoc, liftedRepresentableNerve]
  have h : (liftedOpposite A.op).hom = 𝟙 _ := rfl
  erw [h, Category.id_comp]
  change U.map (opFunctorCompOpFunctorIso.app A).inv ≫
    U.map ((opFunctorCompOpFunctorIso.app A).hom ≫ rsUnit A) ≫ _ = U.map (rsUnit A) ≫ _
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]

private abbrev RS : SSet.{u} ⥤ SmallSimplicialCategory.{u} :=
  topologicalCoherentRealization ⋙ cgSingularEnrichmentFunctor

private theorem rsUnit_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    f ≫ rsUnit B = rsUnit A ≫ N.map (RS.map f) :=
  topologicalCoherentRealizationAdjunction.unit.naturality f

private theorem rsIndex_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    U.map (SSet.opFunctor.map f) ≫ rsIndex B =
      rsIndex A ≫ U.map (N.map (NativeCoherentOpposite.opHom (RS.map f))) := by
  dsimp only [rsIndex]
  rw [← U.map_comp, ← U.map_comp]
  apply congrArg U.map
  have hNat : SSet.opFunctor.map (N.map (RS.map f)) ≫
      (reversedNerveIso (realizationSingularCategory B)).hom =
    (reversedNerveIso (realizationSingularCategory A)).hom ≫
      N.map (NativeCoherentOpposite.opHom (RS.map f)) := reverseNerve_naturality (RS.map f)
  rw [← Category.assoc, ← SSet.opFunctor.map_comp, rsUnit_naturality,
    SSet.opFunctor.map_comp, Category.assoc, hNat, Category.assoc]

private theorem restrictedRepresentableLabel
    {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B) (a : B) :
    (NativeCoherentOpposite.opHom i).comp SSet.{u}
      (coherentRepresentableDiagram a).presheaf = enrichedHomPresheaf i a := by
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  change uncurry ((i.map y.unop x.unop ≫
    (enrichedHomPresheaf (𝟙 B) a).map (op (i.obj x.unop)) (op (i.obj y.unop))) ≫ 𝟙 _) = _
  simp only [Category.comp_id, uncurry_natural_left]
  apply (cancel_epi (β_ _ _).hom).1
  rw [← braiding_naturality_left_assoc]
  change i.map y.unop x.unop ▷ _ ≫ (enrichedHomPresheaf (𝟙 B) a).action (i.obj y.unop)
    (i.obj x.unop) = (enrichedHomPresheaf i a).action y.unop x.unop
  rw [enrichedHomPresheaf_action, enrichedHomPresheaf_action]
  rfl

private theorem rsMap_yonedaObject {A B : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (RS.map f).obj (printedYonedaObject a) = printedYonedaObject (f.app (op ⦋0⦌) a) :=
  (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
    coherentRealization coherentRealizationObjectsIso f a)

/-- If the actual projection induces equivalences on the relevant enriched
Homs, its retained components give a coherent equivalence of presheaves. -/
private theorem restrict_printedYonedaPresheaf_of_projection
    {A B : SSet.{u}} (i : A ⟶ B) (p : B ⟶ A) (hip : i ≫ p = 𝟙 A)
    (b : B _⦋0⦌)
    (h : ∀ x : realizationSingularCategory A,
      simplicialGeometricWeakEquivalences ((RS.map p).map ((RS.map i).obj x) (printedYonedaObject b))) :
    AreHomotopic (U.map (SSet.opFunctor.map i) ≫ printedYonedaPresheaf b)
      (printedYonedaPresheaf (p.app (op ⦋0⦌) b)) := by
  let A' := realizationSingularCategory A
  let B' := realizationSingularCategory B
  let j : A' ⟶ B' := RS.map i
  let q : B' ⟶ A' := RS.map p
  let b' := printedYonedaObject b
  let a' := printedYonedaObject (p.app (op ⦋0⦌) b)
  have hja : j ≫ q = 𝟙 A' := by
    change RS.map i ≫ RS.map p = 𝟙 _
    rw [← Functor.map_comp, hip]
    exact RS.map_id A
  have ha : q.obj b' = a' := rsMap_yonedaObject p b
  let F := enrichedHomPresheaf j b'
  let G := enrichedHomPresheaf (j ≫ q) (q.obj b')
  let hF (x : A') : (F.value x).KanComplex :=
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj B) (j.obj x) b'
  let hG (x : A') : (G.value x).KanComplex :=
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj A) ((j ≫ q).obj x) (q.obj b')
  let α : F.Transformation G := enrichedHomPresheaf_post j q b'
  have hα (x : A') : simplicialGeometricWeakEquivalences
      (SimplicialPresheaf.Transformation.mapValue α x) := h x
  have H := (kanLabelPrism_homotopic hF hG α hα).comp_left (rsIndex A)
  have ee (F₁ F₂ : SimplicialPresheaf A') (h₁ : ∀ x, (F₁.value x).KanComplex)
      (h₂ : ∀ x, (F₂.value x).KanComplex) (hEq : F₁ = F₂) :
      kanLabel F₁ h₁ = kanLabel F₂ h₂ := by subst F₂; rfl
  have hLeft : U.map (SSet.opFunctor.map i) ≫ printedYonedaPresheaf b =
      rsIndex A ≫ liftedSimplicialNerveMap (kanLabel F hF) := by
    rw [printedYonedaPresheaf_eq_enrichedLabel, ← Category.assoc, rsIndex_naturality,
      Category.assoc, liftedNerve_precomp, kanLabel_precomp]
    rw [ee _ F _ hF (restrictedRepresentableLabel j b')]
  have hRight : printedYonedaPresheaf (p.app (op ⦋0⦌) b) =
      rsIndex A ≫ liftedSimplicialNerveMap (kanLabel G hG) := by
    rw [printedYonedaPresheaf_eq_enrichedLabel]
    have hG' : G = (coherentRepresentableDiagram a').presheaf := by
      change enrichedHomPresheaf (j ≫ q) (q.obj b') = _
      rw [hja, ha]
      rfl
    rw [ee G _ hG _ hG']
  exact hLeft.symm ▸ hRight.symm ▸ H

end
end HigherToposTheory.RelativeCompactCartesianPushout
