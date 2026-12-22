module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import all HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter5.EnrichedProductExtensionCofibrancy
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# The projective model structure on simplicial presheaves

The projective case of
[HTT Proposition A.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=888)
for simplicial presheaves on a small simplicial category, carried over to the Book's
`SimplicialPresheafDiagram`. Enriched left Kan extension is left Quillen for these
structures (HTT Proposition A.3.3.7), so it preserves weak equivalences between
projectively cofibrant diagrams.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

local instance (priority := 2000) selfEnriched : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 3000) selfEnrichedCategory : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {B D : SmallSimplicialCategory.{u}}

/-- Pointwise geometric weak equivalences of simplicial presheaves. -/
@[expose] def pointwiseWeakEquivalences (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (SimplicialPresheafDiagram B) :=
  fun _ _ f ↦ ∀ b : B, simplicialGeometricWeakEquivalences (component f b)

/-- Pointwise Kan fibrations of simplicial presheaves. -/
@[expose] def pointwiseFibrations (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (SimplicialPresheafDiagram B) :=
  fun _ _ f ↦ ∀ b : B, SSet.modelCategoryQuillen.J.rlp (component f b)

section Transport

private abbrev Enriched (B : SmallSimplicialCategory.{u}) :=
  EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}

private def toEnrichedObj (F : SimplicialPresheafDiagram B) : Enriched B :=
  EnrichedFunctorCategory.of F.presheaf

private def toEnrichedHom (F G : SimplicialPresheafDiagram B) :
    (F ⟶ G) ≃ (toEnrichedObj F ⟶ toEnrichedObj G) :=
  (EnrichedFunctorCategory.homEquivBraidedUnit _ _).symm

private theorem component_toEnrichedHom {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) (b : B) :
    EnrichedFunctorCategory.component (toEnrichedHom F G a) (op b) = component a b := rfl

private def toEnriched : SimplicialPresheafDiagram B ⥤ Enriched B where
  obj := toEnrichedObj
  map {F G} a := toEnrichedHom F G a
  map_id F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro b
    rw [EnrichedFunctorCategory.component_id]
    exact component_id F b.unop
  map_comp f g := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro b
    rw [EnrichedFunctorCategory.component_comp]
    exact component_comp f g b.unop

private instance : (toEnriched (B := B)).Faithful :=
  ⟨fun {F G} _ _ h ↦ (toEnrichedHom F G).injective h⟩

private instance : (toEnriched (B := B)).Full :=
  ⟨fun {F G} f ↦ (toEnrichedHom F G).surjective f⟩

private instance : (toEnriched (B := B)).EssSurj :=
  ⟨fun F ↦ ⟨⟨F.toEnrichedFunctor⟩, ⟨Iso.refl _⟩⟩⟩

private instance : (toEnriched (B := B)).IsEquivalence where

/-- The closed self-enrichment of simplicial sets has the Cartesian product as its tensor. -/
private def selfTensors : EnrichedTensors SSet.{u} SSet.{u} where
  tensor X K := X ⊗ K
  unit X K := (ihom.coev X).app K
  represents X Y K L := by
    let e : (L ⟶ (ihom (X ⊗ K)).obj Y) ≃ (K ⊗ L ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
        (((α_ X K L).homFromEquiv).trans ((ihom.adjunction X).homEquiv (K ⊗ L) Y))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (((ihom.coev X).app K ⊗ₘ f) ≫
      MonoidalClosed.comp X (X ⊗ K) Y) =
        MonoidalClosed.uncurry (MonoidalClosed.curry ((α_ X K L).inv ≫ MonoidalClosed.uncurry f))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
      MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, k, l⟩
    have h : ((ihom.ev X).app (X ⊗ K)).app n ⟨x, ((ihom.coev X).app K).app n k⟩ = ⟨x, k⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ihom.ev_coev X K) n) ⟨x, k⟩
    change ((ihom.ev (X ⊗ K)).app Y).app n
      ⟨((ihom.ev X).app (X ⊗ K)).app n ⟨x, ((ihom.coev X).app K).app n k⟩, f.app n l⟩ = _
    rw [h]
    rfl

private def selfCotensors : EnrichedCotensors SSet.{u} SSet.{u} where
  cotensor Y K := (ihom K).obj Y
  counit Y K := MonoidalClosed.curry ((β_ _ _).hom ≫ (ihom.ev K).app Y)
  represents Y X K L := by
    let s : X ⊗ (L ⊗ K) ≅ K ⊗ (X ⊗ L) := (α_ X L K).symm ≪≫ β_ (X ⊗ L) K
    let e : (L ⟶ (ihom X).obj ((ihom K).obj Y)) ≃ (L ⊗ K ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction X).homEquiv L _).symm.trans
        (((ihom.adjunction K).homEquiv (X ⊗ L) Y).symm.trans
          (s.symm.homFromEquiv.trans ((ihom.adjunction X).homEquiv (L ⊗ K) Y)))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry ((f ⊗ₘ MonoidalClosed.curry ((β_ _ _).hom ≫ (ihom.ev K).app Y)) ≫
      MonoidalClosed.comp X ((ihom K).obj Y) Y) =
        MonoidalClosed.uncurry (MonoidalClosed.curry (s.hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry f)))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
      MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, l, k⟩
    have h (g : ((ihom K).obj Y).obj n) :
        ((ihom.ev ((ihom K).obj Y)).app Y).app n
          ⟨g, (MonoidalClosed.curry ((β_ _ _).hom ≫ (ihom.ev K).app Y)).app n k⟩ =
        ((ihom.ev K).app Y).app n ⟨k, g⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (MonoidalClosed.whiskerLeft_curry_ihom_ev_app ((ihom K).obj Y) Y
          ((β_ _ _).hom ≫ (ihom.ev K).app Y)) n) ⟨g, k⟩
    exact h _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem inverseImage_llp_iff {D E : Type*} [Category* D] [Category* E]
    (e : D ≌ E) (P : MorphismProperty E) [P.RespectsIso] {X Y : D} (f : X ⟶ Y) :
    (P.inverseImage e.functor).llp f ↔ P.llp (e.functor.map f) := by
  refine ⟨fun hf S T g hg ↦ ?_, fun hf S T g hg ↦
    (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hf _ hg)⟩
  let i : Arrow.mk (e.functor.map (e.inverse.map g)) ≅ Arrow.mk g :=
    ((Functor.mapArrowFunctor _ _).mapIso e.counitIso).app (Arrow.mk g)
  exact (HasLiftingProperty.iff_of_arrow_iso_right (e.functor.map f) i).1
    ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2
      (hf _ ((arrow_mk_iso_iff P i).2 hg)))

private theorem selfTensors_coefficientMap {X Y : SSet.{u}} (f : X ⟶ Y) (K : SSet.{u}) :
    selfTensors.coefficientMap f K = MonoidalCategoryStruct.whiskerRight f K := by
  apply (EnrichedTensors.homEquiv selfTensors.{u} X K (Y ⊗ K)).injective
  refine (EnrichedTensors.homEquiv_apply selfTensors.{u} X _).trans
    ((EnrichedTensors.unit_coefficientMap selfTensors.{u} f K).trans
      (Eq.trans ?_ (EnrichedTensors.homEquiv_apply selfTensors.{u} X _).symm))
  exact (congrArg ((ihom.coev Y).app K ≫ ·)
    (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight (C := SSet.{u}) f (Y ⊗ K))).trans
      ((MonoidalClosed.coev_app_comp_pre_app (f := f) K).trans (congrArg ((ihom.coev X).app K ≫ ·)
        (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := SSet.{u})
          X (f ▷ K : X ⊗ K ⟶ Y ⊗ K)).symm))

private theorem whiskerRight_trivialCofibration {X Y : SSet.{u}} (f : X ⟶ Y) (K : SSet.{u})
    (hf : trivialCofibrations SSet.{u} f) : trivialCofibrations SSet.{u} (f ▷ K) := by
  obtain ⟨hc, hw⟩ := hf
  have : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 ((cofibration_iff f).2 hc)
  have : Mono (f ▷ K) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    have hn : Function.Injective (f.app n) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance n)
    refine (mono_iff_injective _).2 ?_
    rintro ⟨x, k⟩ ⟨y, l⟩ h
    have h' : (f.app n x, k) = (f.app n y, l) := h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact Prod.ext (hn h₁) h₂
  refine ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 this), ?_⟩
  change simplicialGeometricWeakEquivalences (f ▷ K)
  rw [← tensorHom_id]
  exact simplicialGeometricWeakEquivalences_tensor f (𝟙 K) hw
    (simplicialGeometricWeakEquivalences.id_mem K)

private theorem exists_enrichedModel (B : SmallSimplicialCategory.{u}) :
    ∃ M : ModelCategory (Enriched B), letI := M
      cofibrations (Enriched B) = EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (Enriched B) = EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (Enriched B) = EnrichedFunctorCategory.projectiveFibrations := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  obtain ⟨M, -, hc, hw, hf, -, -⟩ :=
    EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel_of_preservation (C := Bᵒᵖ)
      selfTensors.{u} selfCotensors.{u}
      SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
      trivialFibrations_eq_boundaryRlp.symm SSet.modelCategoryQuillen.fibrations_eq.symm (by
        intro x U W f hf y
        rw [EnrichedTensors.freeEvaluation_map_component]
        change trivialCofibrations SSet.{u} (selfTensors.coefficientMap f _)
        rw [selfTensors_coefficientMap]
        exact whiskerRight_trivialCofibration f _ hf)
  exact ⟨M, hc, hw, hf⟩

variable (B) in
/-- The projective model structure on simplicial presheaves over any small simplicial category.
HTT Proposition A.3.3.2 for the self-enriched Kan-Quillen model category. -/
theorem exists_pointwiseProjectiveModelCategory :
    ∃ M : ModelCategory (SimplicialPresheafDiagram B), letI := M
      cofibrations (SimplicialPresheafDiagram B) =
        EnrichedProductReflection.Diagram.projectiveCofibrations B ∧
      fibrations (SimplicialPresheafDiagram B) = pointwiseFibrations B ∧
      weakEquivalences (SimplicialPresheafDiagram B) = pointwiseWeakEquivalences B := by
  obtain ⟨M, hc, hw, hf⟩ := exists_enrichedModel B
  let : CategoryWithCofibrations (SimplicialPresheafDiagram B) :=
    ⟨EnrichedProductReflection.Diagram.projectiveCofibrations B⟩
  let : CategoryWithFibrations (SimplicialPresheafDiagram B) := ⟨pointwiseFibrations B⟩
  let : CategoryWithWeakEquivalences (SimplicialPresheafDiagram B) :=
    ⟨pointwiseWeakEquivalences B⟩
  have hfib : fibrations (SimplicialPresheafDiagram B) =
      (fibrations (Enriched B)).inverseImage toEnriched.asEquivalence.functor := by
    rw [hf]
    ext F G p
    exact ⟨fun h b ↦ h b.unop, fun h b ↦ h (op b)⟩
  have hweq : weakEquivalences (SimplicialPresheafDiagram B) =
      (weakEquivalences (Enriched B)).inverseImage toEnriched.asEquivalence.functor := by
    rw [hw]
    ext F G p
    exact ⟨fun h b ↦ h b.unop, fun h b ↦ h (op b)⟩
  have htriv : EnrichedProductReflection.Diagram.projectiveTrivialFibrations B =
      (trivialFibrations (Enriched B)).inverseImage toEnriched.asEquivalence.functor := by
    rw [trivialFibrations, hf, hw]
    ext F G p
    have key (b : B) : SSet.modelCategoryQuillen.I.rlp (component p b) ↔
        trivialFibrations SSet.{u} (component p b) := by rw [trivialFibrations_eq_boundaryRlp]
    exact ⟨fun h ↦ ⟨fun b ↦ ((key b.unop).1 (h b.unop)).1, fun b ↦ ((key b.unop).1 (h b.unop)).2⟩,
      fun h b ↦ (key b).2 ⟨h.1 (op b), h.2 (op b)⟩⟩
  have hcof : cofibrations (SimplicialPresheafDiagram B) =
      (cofibrations (Enriched B)).inverseImage toEnriched.asEquivalence.functor := by
    change (EnrichedProductReflection.Diagram.projectiveTrivialFibrations B).llp = _
    rw [htriv, ← trivialFibrations_llp]
    ext F G f
    exact inverseImage_llp_iff toEnriched.asEquivalence _ f
  exact ⟨ModelCategory.transport toEnriched.asEquivalence hcof hfib hweq, rfl, rfl, rfl⟩

end Transport

section Quillen

/-- Restriction along a simplicial functor evaluates components at the image object. -/
private theorem component_restrict_map (i : B ⟶ D) {F G : SimplicialPresheafDiagram D}
    (a : F ⟶ G) (x : B) : component ((restrict i).map a) x = component a (i.obj x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

/-- Enriched left Kan extension is left Quillen for the projective model structures.
HTT Proposition A.3.3.7(1) for the Book's coend model of the extension. -/
theorem extend_isQuillenAdjunction (i : B ⟶ D)
    [ModelCategory (SimplicialPresheafDiagram B)] [ModelCategory (SimplicialPresheafDiagram D)]
    (fB : fibrations (SimplicialPresheafDiagram B) = pointwiseFibrations B)
    (fD : fibrations (SimplicialPresheafDiagram D) = pointwiseFibrations D)
    (wB : weakEquivalences (SimplicialPresheafDiagram B) = pointwiseWeakEquivalences B)
    (wD : weakEquivalences (SimplicialPresheafDiagram D) = pointwiseWeakEquivalences D) :
    IsQuillenAdjunction (extendAdjunction i) where
  map_cofibration X Y j hj := by
    rw [← trivialFibrations_llp] at hj ⊢
    intro U V p hp
    apply ((extendAdjunction i).hasLiftingProperty_iff j p).2
    apply hj
    rw [trivialFibrations, fD, wD] at hp
    rw [trivialFibrations, fB, wB]
    exact ⟨fun x ↦ by simpa only [component_restrict_map] using hp.1 (i.obj x),
      fun x ↦ by simpa only [component_restrict_map] using hp.2 (i.obj x)⟩
  map_trivialCofibration X Y j hj := by
    rw [← fibrations_llp] at hj ⊢
    intro U V p hp
    apply ((extendAdjunction i).hasLiftingProperty_iff j p).2
    apply hj
    rw [fD] at hp
    rw [fB]
    exact fun x ↦ by simpa only [component_restrict_map] using hp (i.obj x)

/-- Enriched left Kan extension preserves projectively cofibrant diagrams. -/
theorem extend_projectivelyCofibrant (i : B ⟶ D) {I X : SimplicialPresheafDiagram B}
    {J : SimplicialPresheafDiagram D} (hI : IsInitial I) (hJ : IsInitial J)
    (hX : EnrichedProductReflection.Diagram.projectiveCofibrations B (hI.to X)) :
    EnrichedProductReflection.Diagram.projectiveCofibrations D (hJ.to ((extend i).obj X)) := by
  intro U V p hp
  have hp' : EnrichedProductReflection.Diagram.projectiveTrivialFibrations B
      ((restrict i).map p) :=
    fun x ↦ by simpa only [component_restrict_map] using hp (i.obj x)
  have h := ((extendAdjunction i).hasLiftingProperty_iff (hI.to X) p).2 (hX _ hp')
  refine ⟨fun {f g} sq ↦ ?_⟩
  have := (extendAdjunction i).leftAdjoint_preservesColimits
  let hI' : IsInitial ((extend i).obj I) := hI.isInitialObj (extend i) I
  let sq' : CommSq (hI'.to U) ((extend i).map (hI.to X)) p g := ⟨hI'.hom_ext _ _⟩
  exact ⟨⟨⟨sq'.lift, hJ.hom_ext _ _, sq'.fac_right⟩⟩⟩

/-- Enriched left Kan extension carries a pointwise weak equivalence between projectively
cofibrant simplicial presheaves to a pointwise weak equivalence. -/
theorem extend_map_weakEquivalence (i : B ⟶ D) {I X Y : SimplicialPresheafDiagram B}
    (hI : IsInitial I)
    (hX : EnrichedProductReflection.Diagram.projectiveCofibrations B (hI.to X))
    (hY : EnrichedProductReflection.Diagram.projectiveCofibrations B (hI.to Y)) (f : X ⟶ Y)
    (hf : pointwiseWeakEquivalences B f) :
    pointwiseWeakEquivalences D ((extend i).map f) := by
  obtain ⟨MB, cB, fB, wB⟩ := exists_pointwiseProjectiveModelCategory B
  obtain ⟨MD, -, fD, wD⟩ := exists_pointwiseProjectiveModelCategory D
  let := MB
  let := MD
  have cofibrant (Z : SimplicialPresheafDiagram B)
      (hZ : EnrichedProductReflection.Diagram.projectiveCofibrations B (hI.to Z)) :
      IsCofibrant Z := by
    rw [← cB] at hZ
    exact (isCofibrant_iff_of_isInitial (hI.to Z) hI).2 ((cofibration_iff _).2 hZ)
  have := cofibrant X hX
  have := cofibrant Y hY
  have : WeakEquivalence f := (weakEquivalence_iff f).2 (wB ▸ hf)
  have h := (extend_isQuillenAdjunction i fB fD wB wD).map_cofibrant_weakEquivalence f
  exact wD ▸ (weakEquivalence_iff _).1 h

end Quillen

end HigherToposTheory.SimplicialPresheafDiagram
