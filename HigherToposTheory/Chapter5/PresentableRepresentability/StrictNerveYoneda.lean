module

import all HigherToposTheory.Chapter5.PresentableRepresentability.RelativeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter1.CGGeometricRealization
import all HigherToposTheory.Chapter1.SingularWeakEquivalences

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev R := coherentRealization.{u}
private abbrev strictSingular := cgRealizationEnrichmentFunctor.{u} ⋙ cgSingularEnrichmentFunctor.{u}

private theorem geometric_of_localized_iso {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : IsIso (toSimplicialGeometricHomotopyCategory.map f)) :
    simplicialGeometricWeakEquivalences f := by
  let H := toSimplicialGeometricHomotopyCategory.{u}
  let K := toKanHomotopyCategory.{u}
  have hi : simplicialGeometricWeakEquivalences.IsInvertedBy K :=
    fun _ _ g hg ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g hg
  let L := Localization.lift K hi H
  let e := Localization.fac K hi H
  let : IsIso (H.map f) := hf
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
  exact (NatIso.isIso_map_iff e f).1 (inferInstanceAs (IsIso (L.map (H.map f))))

private theorem singularEnrichment_geom {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    (x y : A) (h : simplicialGeometricWeakEquivalences (i.map x y)) :
    simplicialGeometricWeakEquivalences ((strictSingular.map i).map x y) :=
  (cgSingular_weakEquivalence_iff _).2 ((cgGeometricRealization_weakEquivalence_iff _).2 h)

set_option backward.isDefEq.respectTransparency false in
private theorem reversedNerveIso_natural_direct {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B) :
    SSet.opFunctor.map (N.map i) ≫ (reversedNerveIso B).hom =
      (reversedNerveIso A).hom ≫ N.map (opHom i) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

private def strictNerveRepresentable {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex) : U.obj (N.obj B).op ⟶ spaces.{u} :=
  U.map (reversedNerveIso B).hom ≫ liftedSimplicialNerveMap
    (kanLabel (coherentRepresentableDiagram a).presheaf h)

set_option backward.isDefEq.respectTransparency false in
/-- On the actual nerve of a locally Kan simplicial category the original
printed representable agrees coherently with the strict Hom label. -/
theorem printedCovariantYonedaRestriction_homotopic_strictNerve
    (B : SmallSimplicialCategory.{u}) (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) :
    AreHomotopic (printedCovariantYonedaRestriction
      (SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm a)))
      (strictNerveRepresentable a (fun x ↦ hB x a)) := by
  let K := (N.obj B).op
  let e : K.op ≅ N.obj B := SSet.opFunctorCompOpFunctorIso.app (N.obj B)
  let x : K _⦋0⦌ := SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm a)
  let c := coherentRealizationAdjunction.counit.app B
  let F : R.obj K.op ⟶ B := R.map e.hom ≫ c
  let D := strictSingular.obj B
  let J := strictSingular.map F
  let I := cgEnrichmentAdjunction.unit.app B
  let m := realizationSingularCovariantObject x
  let : ∀ p q : B, (p ⟶[SSet.{u}] q).KanComplex := hB
  have hJ (y : realizationSingularCategory K.op) :
      simplicialGeometricWeakEquivalences (J.map y m) := by
    apply singularEnrichment_geom
    have hC := (SimplicialFunctor.isGeometricEquivalence_iff _).1
      (coherentNerveCounit_isGeometricEquivalence B)
    have hff := (SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 hC.1
    have hIso := SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom
    have hG := ((SimplicialMap.isGeometricEquivalence_iff _).1 hIso).1
    have hE := (SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 hG
    change simplicialGeometricWeakEquivalences
      ((R.map e.hom).map y m ≫ c.map ((R.map e.hom).obj y) ((R.map e.hom).obj m))
    let : IsIso (toSimplicialGeometricHomotopyCategory.map ((R.map e.hom).map y m)) := hE y m
    let : IsIso (toSimplicialGeometricHomotopyCategory.map
      (c.map ((R.map e.hom).obj y) ((R.map e.hom).obj m))) := hff _ _
    apply geometric_of_localized_iso
    rw [Functor.map_comp]
    infer_instance
  have hI (y : B) : simplicialGeometricWeakEquivalences (I.map y a) :=
    cgGeometricRealization_unit_weakEquivalence _
  have hnJ := fullyFaithful_printedHomDiagram J m
    (fun y ↦ realizationSingularCategory_kan K.op y m)
    (fun y ↦ singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj B) y _) hJ
  have hnI := fullyFaithful_printedHomDiagram I a (fun y ↦ hB y a)
    (fun y ↦ singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj B) y _) hI
  have hVert : J.obj m = I.obj a := by
    change c.obj ((R.map e.hom).obj m) = a
    rw [vertex_map R coherentRealizationObjectsIso e.hom (SSet.opObjEquiv.symm x)]
    change c.obj (vertex R coherentRealizationObjectsIso ((coherentNerveVertexEquiv B).symm a)) = a
    exact coherentNerveCounit_obj_vertexOf B a
  have hIndex : covariantLabelIndex K ≫ U.map (N.map (opHom J)) =
      U.map (reversedNerveIso B).hom ≫ U.map (N.map (opHom I)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg U.map
    have ht : topologicalCoherentRealizationAdjunction.unit.app K.op ≫ N.map J = e.hom ≫ N.map I := by
      let j₀ := cgEnrichmentAdjunction.unit
      have hunit := topologicalUnit_eq K.op
      change topologicalCoherentRealizationAdjunction.unit.app K.op = _ at hunit
      rw [hunit]
      change (coherentRealizationAdjunction.unit.app K.op ≫ N.map (j₀.app (R.obj K.op))) ≫
        N.map (strictSingular.map F) = _
      rw [Category.assoc, ← Functor.map_comp, ← j₀.naturality F, Functor.map_comp, ← Category.assoc]
      change (coherentRealizationAdjunction.unit.app K.op ≫ N.map F) ≫ N.map I = _
      suffices hF : coherentRealizationAdjunction.unit.app K.op ≫ N.map F = e.hom by rw [hF]
      change coherentRealizationAdjunction.unit.app K.op ≫ N.map (R.map e.hom ≫ c) = _
      have ht₀ : coherentRealizationAdjunction.unit.app K.op ≫ N.map (R.map e.hom) =
          e.hom ≫ coherentRealizationAdjunction.unit.app (N.obj B) :=
        (coherentRealizationAdjunction.unit.naturality e.hom).symm
      have ht₁ : coherentRealizationAdjunction.unit.app (N.obj B) ≫ N.map c = 𝟙 (N.obj B) :=
        coherentRealizationAdjunction.right_triangle_components B
      rw [Functor.map_comp, ← Category.assoc, ht₀, Category.assoc, ht₁, Category.comp_id]
    have hOpE : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map e.hom = 𝟙 K := by
      rw [show SSet.opFunctor.map e.hom = (SSet.opFunctorCompOpFunctorIso.app K).hom from rfl,
        Iso.inv_hom_id]
      rfl
    change ((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
      (reversedNerveIso (realizationSingularCategory K.op)).hom) ≫ N.map (opHom J) = _
    have hNJ := reversedNerveIso_natural_direct (A := realizationSingularCategory K.op) J
    rw [Category.assoc, Category.assoc, ← hNJ,
      ← SSet.opFunctor.map_comp_assoc, ht, SSet.opFunctor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hOpE]
    exact reversedNerveIso_natural_direct I
  have h₁ := hnJ.comp_left (covariantLabelIndex K)
  have h₂ := hnI.comp_left (U.map (reversedNerveIso B).hom)
  rw [← Category.assoc, hIndex, Category.assoc] at h₁
  rw [hVert] at h₁
  rw [printedCovariantYonedaRestriction_eq_label]
  exact h₁.trans h₂.symm

end
end HigherToposTheory.PresentableRepresentability
