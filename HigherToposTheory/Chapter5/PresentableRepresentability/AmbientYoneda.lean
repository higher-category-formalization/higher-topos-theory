module

import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientValues
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientNerve
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictModelValueLift
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization

open CategoryTheory BraidedCategory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet SimplicialThickening
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

attribute [local instance] ambientObjectEnrichment

private abbrev L := SSet.uliftFunctor.{w,u}
private abbrev U := SSet.uliftFunctor.{u+1,u}
set_option linter.checkUnivs false in
private abbrev Q := SSet.uliftFunctor.{(max u w)+1,max u w}
private abbrev V := SSet.uliftFunctor.{(max u w)+1,u+1}
private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u}

private def classifierDomainIso (X : SSet.{u}) :
    Q.{u,w}.obj (L.{u,w}.obj X) ≅ V.{u,w}.obj (U.{u}.obj X) :=
  NatIso.ofComponents (fun _ ↦ ((Equiv.ulift.trans Equiv.ulift).trans
    (Equiv.ulift.trans Equiv.ulift).symm).toIso) (by intros; rfl)

private theorem classifierDomainIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    Q.{u,w}.map (L.{u,w}.map f) ≫ (classifierDomainIso.{u,w} Y).hom =
      (classifierDomainIso.{u,w} X).hom ≫ V.{u,w}.map (U.{u}.map f) := rfl

private abbrev ambientLabel {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    EnrichedFunctor SSet.{max u w} (ambientCategory.{u,w} B) KanCat.{max u w} :=
  (enrichedFunctorTransport (C := ULift.{w} B) (D := KanCat.{u}) L.{u,w}
    ((ambientCategoryForgetObject.{u,w} B).comp _ F)).comp _ ambientKanLift.{u,w}

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerve_ambientValueLift {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    Q.{u,w}.map (ambientCategoryNerveIso.{u,w} B).hom ≫
        liftedSimplicialNerveMap (ambientLabel.{u,w} F) =
      (classifierDomainIso.{u,w} (N.obj B)).hom ≫ V.{u,w}.map (liftedSimplicialNerveMap F) ≫
        ambientSpacesValueLift.{u,w} := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let k := (ambientCategoryNerveIso.{u,w} B).hom.app d s.down
  change k.comp _ (ambientLabel.{u,w} F) = (spacesOrdinalPrecomp.{u,w} d.unop).symm
    ((enrichedFunctorTransport L.{u,w} (s.down.down.comp _ F)).comp _ ambientKanLift.{u,w})
  apply (spacesOrdinalPrecomp.{u,w} d.unop).injective
  rw [Equiv.apply_symm_apply, spacesOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply,
    ← EnrichedFunctor.comp_assoc]
  have hk := nerveSimplexEquiv_precomp.{u,w} B d s.down
  rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hk
  change (uliftOrdinalEnrichedFunctor.{u,w} d.unop.len).comp _ k = _ at hk
  rw [hk, ambientLabel, ← EnrichedFunctor.comp_assoc, ← enrichedFunctorTransport_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem strictHomLabel_lift_map {B : SmallSimplicialCategory.{u}}
    (a : B) (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex)
    (x y : NativeCoherentOpposite.O (ambientCategory.{u,w} B)) :
    L.{u,w}.map ((kanLabel (coherentRepresentableDiagram a).presheaf h).map
        (op x.unop.down) (op y.unop.down)) ≫
      simplicialULiftExpComparison (x.unop.down ⟶[SSet.{u}] a) (y.unop.down ⟶[SSet.{u}] a) =
      (kanLabel (coherentRepresentableDiagram ((show ambientCategory.{u,w} B from ULift.up a))).presheaf
        (fun t ↦ (kanComplex_ulift_iff _).2 (h t.down))).map x y := by
  let U := L.{u,w}
  let S := (x.unop.down ⟶[SSet.{u}] a)
  let T := (y.unop.down ⟶[SSet.{u}] x.unop.down)
  let R := eComp SSet.{u} y.unop.down x.unop.down a
  apply uncurry_injective
  change uncurry (U.map (MonoidalClosed.curry ((β_ S T).hom ≫ (𝟙 T) ▷ S ≫ R)) ≫
    simplicialULiftExpComparison S (y.unop.down ⟶[SSet.{u}] a)) =
    uncurry (MonoidalClosed.curry ((β_ (U.obj S) (U.obj T)).hom ≫
      (𝟙 (U.obj T)) ▷ U.obj S ≫ (Functor.LaxMonoidal.μ U T S ≫ U.map R)))
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_curry, uncurry_curry,
    id_whiskerRight, Category.id_comp, id_whiskerRight, Category.id_comp,
    Functor.map_comp]
  have hμ : (β_ (U.obj S) (U.obj T)).hom ≫ Functor.LaxMonoidal.μ U T S =
      Functor.LaxMonoidal.μ U S T ≫ U.map (β_ S T).hom := by
    rw [← cancel_mono (Functor.Monoidal.μIso U T S).inv]
    apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.map R) hμ.symm).trans (Category.assoc _ _ _))


set_option backward.isDefEq.respectTransparency false in
private theorem strictNerveRepresentable_ambientValueLift
    {B : SmallSimplicialCategory.{u}} (a : B) (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex) :
    Q.{u,w}.map (SSet.opFunctor.map (ambientCategoryNerveIso.{u,w} B).hom) ≫
        strictNerveRepresentable (show ambientCategory.{u,w} B from ULift.up a)
          (fun x ↦ (kanComplex_ulift_iff _).2 (h x.down)) =
      (classifierDomainIso.{u,w} (N.obj B).op).hom ≫ V.{u,w}.map (strictNerveRepresentable a h) ≫
        ambientSpacesValueLift.{u,w} := by
  let B' := ambientCategory.{u,w} B
  let a' : B' := ULift.up a
  let F := kanLabel (coherentRepresentableDiagram a).presheaf h
  let F' := kanLabel (coherentRepresentableDiagram a').presheaf
    (fun x ↦ (kanComplex_ulift_iff _).2 (h x.down))
  have hEq : (ambientOppositeComparison.{u,w} B).comp SSet.{max u w} F' = ambientLabel.{u,w} F := by
    refine EnrichedFunctor.ext SSet.{max u w} (fun _ ↦ rfl) (fun x y ↦ ?_)
    let i := ambientOppositeComparison.{u,w} B
    change (𝟙 (L.{u,w}.obj (x.down ⟶[SSet.{u}] y.down)) ≫ F'.map (i.obj x) (i.obj y)) ≫ eqToHom _ =
      (L.{u,w}.map ((𝟙 (x.down ⟶[SSet.{u}] y.down)) ≫ F.map x.down y.down) ≫
        ambientKanLift.{u,w}.map (F.obj x.down) (F.obj y.down))
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, Category.id_comp]
    exact (strictHomLabel_lift_map.{u,w} a h ((ambientOppositeComparison.{u,w} B).obj x)
      ((ambientOppositeComparison.{u,w} B).obj y)).symm
  change Q.{u,w}.map (SSet.opFunctor.map (ambientCategoryNerveIso.{u,w} B).hom) ≫
      Q.{u,w}.map (reversedNerveIso B').hom ≫ liftedSimplicialNerveMap F' = _
  rw [← Functor.map_comp_assoc, ambientOppositeComparison_nerve.{u,w} B]
  simp only [Functor.map_comp, Category.assoc]
  rw [liftedNerve_precomp, hEq, liftedNerve_ambientValueLift]
  change _ = (classifierDomainIso.{u,w} (N.obj B).op).hom ≫
    V.{u,w}.map (U.{u}.map (reversedNerveIso B).hom ≫ liftedSimplicialNerveMap F) ≫ _
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc, classifierDomainIso_naturality, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem printedCovariantYonedaRestriction_ambientValueLift
    {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    AreHomotopic
      (printedCovariantYonedaRestriction (K := L.{u,w}.obj X) (ULift.up x))
      ((classifierDomainIso.{u,w} X).hom ≫ V.{u,w}.map (printedCovariantYonedaRestriction x) ≫
        ambientSpacesValueLift.{u,w}) := by
  let B := realizationSingularCategory X.op
  let B' := ambientCategory.{u,w} B
  let K := (N.obj B).op
  let K' := (simplicialNerveFunctor.obj B').op
  let hB (a b : B) := realizationSingularCategory_kan X.op a b
  let hB' (a b : B') := (kanComplex_ulift_iff _).2 (hB a.down b.down)
  let : (N.obj B).Quasicategory := nerve_quasicategory_of_locallyKan B hB
  let : K.Quasicategory := quasicategory_op
  let : (simplicialNerveFunctor.obj B').Quasicategory := nerve_quasicategory_of_locallyKan B' hB'
  let : K'.Quasicategory := quasicategory_op
  let : (L.{u,w}.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let p : X ⟶ K := (SSet.opFunctorCompOpFunctorIso.app X).inv ≫
    SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app X.op)
  have hp : categoricalEquivalences p := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    ((categoricalEquivalences_op_iff _).2
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence _).categoricalEquivalences)
  let e := SSet.opFunctor.mapIso (ambientCategoryNerveIso.{u,w} B)
  let a := coherentNerveVertexEquiv B (SSet.opObjEquiv (p.app (op ⦋0⦌) x))
  have ha : p.app (op ⦋0⦌) x =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm a) := by simp [a]
  have ha' : (L.{u,w}.map p ≫ e.hom).app (op ⦋0⦌) (ULift.up x) =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B').symm (ULift.up a)) := by
    apply SSet.opObjEquiv.injective
    apply (coherentNerveVertexEquiv B').injective
    change coherentNerveVertexEquiv B' ((ambientCategoryNerveIso.{u,w} B).hom.app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv (p.app (op ⦋0⦌) x)))) =
      coherentNerveVertexEquiv B' ((coherentNerveVertexEquiv B').symm (ULift.up a))
    rw [ambientCategoryNerveIso_vertex, Equiv.apply_symm_apply]
  have hp' : categoricalEquivalences (L.{u,w}.map p ≫ e.hom) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hp)
      (categoricalEquivalences.of_isIso _)
  have hx := fullyFaithful_covariantYonedaRestriction p (categoricalEquivalences.fullyFaithful hp) x
  rw [ha] at hx
  have hx' := fullyFaithful_covariantYonedaRestriction (L.{u,w}.map p ≫ e.hom)
    (categoricalEquivalences.fullyFaithful hp') (ULift.up x)
  rw [ha'] at hx'
  have h₀ := hx.trans ((printedCovariantYonedaRestriction_homotopic_strictNerve B hB a).comp_left
    (U.{u}.map p))
  have h₁ := hx'.trans ((printedCovariantYonedaRestriction_homotopic_strictNerve B' hB' (ULift.up a)).comp_left
    (Q.{u,w}.map (L.{u,w}.map p ≫ e.hom)))
  have h₂ :
      AreHomotopic (V.{u,w}.map (printedCovariantYonedaRestriction x))
        (V.{u,w}.map (U.{u}.map p ≫ strictNerveRepresentable a (fun x ↦ hB x a))) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₀))
  have h₃ := (h₂.comp_right ambientSpacesValueLift.{u,w}).comp_left (classifierDomainIso.{u,w} X).hom
  change AreHomotopic _ (Q.{u,w}.map (L.{u,w}.map p ≫
    SSet.opFunctor.map (ambientCategoryNerveIso.{u,w} B).hom) ≫ _) at h₁
  rw [Functor.map_comp, Category.assoc,
    strictNerveRepresentable_ambientValueLift.{u,w} a (fun y ↦ hB y a)] at h₁
  have hNat := classifierDomainIso_naturality.{u,w} p
  have h₂' : AreHomotopic (printedCovariantYonedaRestriction (K := L.{u,w}.obj X) (ULift.up x))
      ((classifierDomainIso.{u,w} X).hom ≫
        V.{u,w}.map (U.{u}.map p ≫ strictNerveRepresentable a (fun y ↦ hB y a)) ≫
          ambientSpacesValueLift.{u,w}) := by
    rw [reassoc_of% hNat] at h₁
    simpa only [Category.assoc, Functor.map_comp] using h₁
  exact h₂'.trans h₃.symm

end
end HigherToposTheory.PresentableRepresentability
