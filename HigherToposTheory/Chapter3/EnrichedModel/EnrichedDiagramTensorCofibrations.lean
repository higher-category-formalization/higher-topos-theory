module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter1.EnrichedRightKanHomTest
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentProjectiveUnit
public import HigherToposTheory.Chapter3.MarkedCofibrations
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Pointwise diagram tensor cofibrations and single-attachment units

Building blocks for [HTT Proposition A.3.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=891)
(April 2017, printed pp. 873–875):

1. Canonical self-enrichment tensors (`selfEnrichedTensors`) and cotensors
   (`selfEnrichedCotensors`) on a closed monoidal category `V` whose right tensor
   functors are left adjoints.
2. The parametrized adjunction `diagramTensorParametrizedAdjunction` between the
   pointwise tensor bifunctor `A ⥤ V^C ⥤ A^C` and the represented enriched Hom
   bifunctor `Aᵒᵖ ⥤ A^C ⥤ V^C`, and its projective pushout-product property.
3. The implication `(2) ⇒ (1)` for surjective-on-objects enriched functors.
4. Weak saturation of the pushout-corner property for a colimit-preserving
   endofunctor with a unit, and statement `(3) ⇒ (2)` for a single walking-arrow
   pushout via HTT Lemma A.3.3.10.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
  HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory
open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.EnrichedModel

section ProjectiveInstances

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

section ModelInstances
variable [ModelCategory A]

instance : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).RespectsIso := by
  unfold EnrichedFunctorCategory.projectiveCofibrations
  infer_instance

instance : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderComposition := by
  unfold EnrichedFunctorCategory.projectiveCofibrations
  infer_instance

instance : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderRetracts := by
  unfold EnrichedFunctorCategory.projectiveCofibrations
  infer_instance

instance : IsWeaklySaturated.{w}
    (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)) := by
  unfold EnrichedFunctorCategory.projectiveCofibrations
  infer_instance

end ModelInstances

/-- Build an isomorphism of enriched diagrams from componentwise isomorphisms satisfying
enriched naturality on the forward maps. -/
def isoOfOrdinaryComponents {F G : EnrichedFunctorCategory V C A}
    (e : ∀ x : C, F.toEnrichedFunctor.obj x ≅ G.toEnrichedFunctor.obj x)
    (hnat : ∀ x y : C,
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V (F.toEnrichedFunctor.obj x) (e y).hom =
        G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).hom (G.toEnrichedFunctor.obj y)) :
    F ≅ G where
  hom := homOfOrdinaryComponents (fun x ↦ (e x).hom) hnat
  inv := homOfOrdinaryComponents (fun x ↦ (e x).inv) (fun x y ↦ by
    calc
      G.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V (G.toEnrichedFunctor.obj x) (e y).inv
          = G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).hom (G.toEnrichedFunctor.obj y) ≫
              eHomWhiskerRight V (e x).inv (G.toEnrichedFunctor.obj y) ≫
              eHomWhiskerLeft V (G.toEnrichedFunctor.obj x) (e y).inv := by
            rw [← eHomWhiskerRight_comp_assoc, Iso.inv_hom_id, eHomWhiskerRight_id, Category.id_comp]
      _ = (F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V (F.toEnrichedFunctor.obj x) (e y).hom) ≫
            eHomWhiskerRight V (e x).inv (G.toEnrichedFunctor.obj y) ≫
            eHomWhiskerLeft V (G.toEnrichedFunctor.obj x) (e y).inv := by
            rw [← Category.assoc, hnat]
      _ = F.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).inv (F.toEnrichedFunctor.obj y) ≫
            eHomWhiskerLeft V (G.toEnrichedFunctor.obj x) (e y).hom ≫
            eHomWhiskerLeft V (G.toEnrichedFunctor.obj x) (e y).inv := by
            rw [Category.assoc, eHom_whisker_exchange_assoc]
      _ = F.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).inv (F.toEnrichedFunctor.obj y) := by
            rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id, Category.comp_id])
  hom_inv_id := ordinaryComponent_ext (fun x ↦ by
    simp only [component_comp, component_homOfOrdinaryComponents, component_id, Iso.hom_inv_id])
  inv_hom_id := ordinaryComponent_ext (fun x ↦ by
    simp only [component_comp, component_homOfOrdinaryComponents, component_id, Iso.inv_hom_id])

@[simp]
theorem component_isoOfOrdinaryComponents_hom {F G : EnrichedFunctorCategory V C A}
    (e : ∀ x : C, F.toEnrichedFunctor.obj x ≅ G.toEnrichedFunctor.obj x)
    (hnat : ∀ x y : C,
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V (F.toEnrichedFunctor.obj x) (e y).hom =
        G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).hom (G.toEnrichedFunctor.obj y))
    (x : C) :
    component (isoOfOrdinaryComponents e hnat).hom x = (e x).hom := by
  simp only [isoOfOrdinaryComponents, component_homOfOrdinaryComponents]

@[simp]
theorem component_isoOfOrdinaryComponents_inv {F G : EnrichedFunctorCategory V C A}
    (e : ∀ x : C, F.toEnrichedFunctor.obj x ≅ G.toEnrichedFunctor.obj x)
    (hnat : ∀ x y : C,
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V (F.toEnrichedFunctor.obj x) (e y).hom =
        G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (e x).hom (G.toEnrichedFunctor.obj y))
    (x : C) :
    component (isoOfOrdinaryComponents e hnat).inv x = (e x).inv := by
  simp only [isoOfOrdinaryComponents, component_homOfOrdinaryComponents]

end ProjectiveInstances

section SelfEnrichment

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

private theorem uncurry_self_comp' {X Y Z K L : V}
    (f : K ⟶ (ihom X).obj Y) (g : L ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ eComp V X Y Z) =
      (α_ X K L).inv ≫ (uncurry f ▷ L) ≫ uncurry g := by
  rw [uncurry_natural_left, enrichedCategorySelf_comp, comp_eq, uncurry_curry,
    compTranspose_eq, ← id_tensorHom, associator_inv_naturality_assoc]
  rw [tensorHom_def_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  simp only [id_tensorHom, uncurry_eq, Functor.id_obj]

/-- Canonical enriched tensors for the closed self-enrichment of `V`. -/
def selfEnrichedTensors : EnrichedTensors V V where
  tensor X K := X ⊗ K
  unit X K := curry (𝟙 (X ⊗ K))
  represents X Y K L := by
    let e : (L ⟶ (ihom (X ⊗ K)).obj Y) ≃ (K ⊗ L ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
        ((Iso.homCongr (α_ X K L) (Iso.refl Y)).trans
          ((ihom.adjunction X).homEquiv (K ⊗ L) Y))
    have h : (fun f : L ⟶ (ihom (X ⊗ K)).obj Y ↦
        (curry (𝟙 (X ⊗ K)) ⊗ₘ f) ≫ eComp V X (X ⊗ K) Y) = e := by
      funext f
      apply uncurry_injective
      rw [uncurry_self_comp', uncurry_curry, id_whiskerRight, Category.id_comp]
      dsimp only [e, Iso.homCongr, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.refl_hom]
      rw [Category.comp_id]
      exact (Equiv.symm_apply_apply ((ihom.adjunction X).homEquiv (K ⊗ L) Y) _).symm
    exact h ▸ e.bijective

@[simp]
theorem selfEnrichedTensors_tensor (X K : V) :
    (selfEnrichedTensors (V := V)).tensor X K = X ⊗ K := rfl

theorem selfEnrichedTensors_homEquiv (X K Y : V) (f : X ⊗ K ⟶ Y) :
    (selfEnrichedTensors (V := V)).homEquiv X K Y f = curry f := by
  apply uncurry_injective
  rw [uncurry_curry]
  change uncurry ((ρ_ K).inv ≫ ((curry (𝟙 (X ⊗ K)) ⊗ₘ eHomEquiv V f) ≫
    eComp V X (X ⊗ K) Y)) = f
  rw [uncurry_natural_left, uncurry_self_comp', uncurry_curry, id_whiskerRight, Category.id_comp,
    enrichedOrdinaryCategorySelf_homEquiv, curry', uncurry_curry]
  rw [← whiskerLeft_rightUnitor_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

@[simp]
theorem selfEnrichedTensors_tensorParameter_map (X : V) {K L : V} (k : K ⟶ L) :
    ((selfEnrichedTensors (V := V)).tensorParameter X).map k = X ◁ k := by
  apply ((selfEnrichedTensors (V := V)).homEquiv X K _).injective
  change (selfEnrichedTensors (V := V)).homEquiv X K (X ⊗ L)
      (((selfEnrichedTensors (V := V)).tensorParameter X).map k) =
    (selfEnrichedTensors (V := V)).homEquiv X K (X ⊗ L) (X ◁ k)
  rw [selfEnrichedTensors_homEquiv, selfEnrichedTensors_homEquiv]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_curry]
  have h := (selfEnrichedTensors (V := V)).unit_tensorParameter_map X k
  rw [← (selfEnrichedTensors (V := V)).homEquiv_apply, selfEnrichedTensors_homEquiv] at h
  have h' := congrArg uncurry h
  rw [uncurry_curry, uncurry_natural_left] at h'
  change ((selfEnrichedTensors (V := V)).tensorParameter X).map k =
    X ◁ k ≫ uncurry (curry (𝟙 (X ⊗ L))) at h'
  rw [uncurry_curry, Category.comp_id] at h'
  exact h'

@[simp]
theorem selfEnrichedTensors_coefficientMap {X Y : V} (f : X ⟶ Y) (K : V) :
    (selfEnrichedTensors (V := V)).coefficientMap f K = f ▷ K := by
  apply ((selfEnrichedTensors (V := V)).homEquiv X K _).injective
  change (selfEnrichedTensors (V := V)).homEquiv X K (Y ⊗ K)
      ((selfEnrichedTensors (V := V)).coefficientMap f K) =
    (selfEnrichedTensors (V := V)).homEquiv X K (Y ⊗ K) (f ▷ K)
  rw [selfEnrichedTensors_homEquiv, selfEnrichedTensors_homEquiv]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_curry]
  have h := (selfEnrichedTensors (V := V)).unit_coefficientMap f K
  rw [← (selfEnrichedTensors (V := V)).homEquiv_apply, selfEnrichedTensors_homEquiv] at h
  have h' := congrArg uncurry h
  rw [uncurry_curry, enrichedOrdinaryCategorySelf_eHomWhiskerRight] at h'
  change (selfEnrichedTensors (V := V)).coefficientMap f K =
    uncurry (curry (𝟙 (Y ⊗ K)) ≫ (pre f).app (Y ⊗ K)) at h'
  rw [uncurry_pre_app, uncurry_curry, Category.comp_id] at h'
  exact h'

/-- The tensor bifunctor of `selfEnrichedTensors` is canonically isomorphic to `curriedTensor V`. -/
def selfEnrichedTensors_tensorBifunctorIso :
    (selfEnrichedTensors (V := V)).tensorBifunctor ≅ curriedTensor V :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {K L} k ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact selfEnrichedTensors_tensorParameter_map X k))
    (fun {X Y} f ↦ NatTrans.ext (funext fun K ↦ by
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.refl_hom,
        Category.comp_id, Category.id_comp]
      exact selfEnrichedTensors_coefficientMap f K))

/-- Transport the monoidal cofibration pushout-product axiom from `curriedTensor V`
to `selfEnrichedTensors.tensorBifunctor`. -/
theorem selfEnrichedTensors_pushoutCofibration [ModelCategory V]
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    ⦃X Y K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L)
    (P : (selfEnrichedTensors (V := V)).tensorBifunctor.PushoutObjObj i j)
    (hi : cofibrations V i) (hj : cofibrations V j) :
    cofibrations V P.ι := by
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor V) i j
  have hleft : (((selfEnrichedTensors (V := V)).tensorBifunctor.map i).app K) =
      (((curriedTensor V).map i).app K) := selfEnrichedTensors_coefficientMap i K
  have hright : (((selfEnrichedTensors (V := V)).tensorBifunctor.obj X).map j) =
      (((curriedTensor V).obj X).map j) := selfEnrichedTensors_tensorParameter_map X j
  have hleftL : (((selfEnrichedTensors (V := V)).tensorBifunctor.map i).app L) =
      (((curriedTensor V).map i).app L) := selfEnrichedTensors_coefficientMap i L
  have hrightY : (((selfEnrichedTensors (V := V)).tensorBifunctor.obj Y).map j) =
      (((curriedTensor V).obj Y).map j) := selfEnrichedTensors_tensorParameter_map Y j
  let sq : IsPushout (((curriedTensor V).map i).app K) (((curriedTensor V).obj X).map j)
      P.inl P.inr := by
    rw [← hleft, ← hright]
    exact P.isPushout
  let e : P.pt ≅ Q.pt := sq.isoIsPushout _ _ Q.isPushout
  have he : e.hom ≫ Q.ι = P.ι := by
    apply sq.hom_ext
    · rw [IsPushout.inl_isoIsPushout_hom_assoc, Q.inl_ι, ← hrightY]
      exact P.inl_ι.symm
    · rw [IsPushout.inr_isoIsPushout_hom_assoc, Q.inr_ι, ← hleftL]
      exact P.inr_ι.symm
  let ea : Arrow.mk P.ι ≅ Arrow.mk Q.ι :=
    Arrow.isoMk e (Iso.refl _) (by
      change e.hom ≫ Q.ι = P.ι ≫ 𝟙 _
      rw [Category.comp_id]
      exact he)
  exact ((cofibrations V).arrow_mk_iso_iff ea).2
    ((cofibration_iff _).1 (productCof (Arrow.mk i) (Arrow.mk j)
      ((cofibration_iff i).2 hi) ((cofibration_iff j).2 hj)))

/-- Canonical enriched cotensors for the closed self-enrichment of `V`,
assuming every right tensor functor has a right adjoint (as in a symmetric monoidal
closed category). -/
def selfEnrichedCotensors (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) :
    EnrichedCotensors V V where
  cotensor Y K := letI := hR K; (tensorRight K).rightAdjoint.obj Y
  counit Y K := letI := hR K; curry ((Adjunction.ofIsLeftAdjoint (tensorRight K)).counit.app Y)
  represents Y X K L := by
    let := hR K
    let adj := Adjunction.ofIsLeftAdjoint (tensorRight K)
    let e : (L ⟶ (ihom X).obj ((tensorRight K).rightAdjoint.obj Y)) ≃ (L ⊗ K ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction X).homEquiv L _).symm.trans
        (((adj.homEquiv (X ⊗ L) Y).symm).trans
          ((Iso.homCongr (α_ X L K) (Iso.refl Y)).trans
            ((ihom.adjunction X).homEquiv (L ⊗ K) Y)))
    have h : (fun f : L ⟶ (ihom X).obj ((tensorRight K).rightAdjoint.obj Y) ↦
        (f ⊗ₘ curry (adj.counit.app Y)) ≫ eComp V X _ Y) = e := by
      funext f
      apply uncurry_injective
      rw [uncurry_self_comp', uncurry_curry]
      dsimp only [e, Iso.homCongr, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.refl_hom]
      rw [Category.comp_id, Adjunction.homEquiv_symm_apply]
      exact (Equiv.symm_apply_apply ((ihom.adjunction X).homEquiv (L ⊗ K) Y) _).symm
    exact h ▸ e.bijective

/-- In a braided monoidal closed category, right tensor functors are left adjoints. -/
theorem tensorRight_isLeftAdjoint_of_braided [BraidedCategory V] (K : V) :
    (tensorRight K).IsLeftAdjoint := by
  let e : tensorRight K ≅ tensorLeft K :=
    NatIso.ofComponents (fun X ↦ β_ X K) (fun f ↦ by simp)
  exact ⟨ihom K, ⟨(ihom.adjunction K).ofNatIsoLeft e.symm⟩⟩

end SelfEnrichment

section DiagramTensorAdjunction

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type w} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

private theorem pointwiseTensorAction_coefficientMap (T : EnrichedTensors V A)
    {X Y : A} (g : X ⟶ Y) (K L : V) :
    pointwiseTensorAction T X K L ≫ eHomWhiskerLeft V _ (T.coefficientMap g L) =
      pointwiseTensorAction T Y K L ≫ eHomWhiskerRight V (T.coefficientMap g K) _ := by
  apply (T.equiv X).injective
  rw [T.equiv_postcomp, T.equiv_precomp]
  have hX : T.equiv X (pointwiseTensorAction T X K L) = (ihom.ev K).app L ≫ T.unit X L :=
    (T.equiv X).apply_symm_apply _
  have hY : T.equiv Y (pointwiseTensorAction T Y K L) = (ihom.ev K).app L ≫ T.unit Y L :=
    (T.equiv Y).apply_symm_apply _
  rw [hX, Category.assoc]
  have huL := T.unit_coefficientMap g L
  rw [huL]
  have hK : T.homEquiv X K (T.tensor Y K) (T.coefficientMap g K) =
      T.unit Y K ≫ eHomWhiskerRight V g _ := by
    rw [T.homEquiv_apply, T.unit_coefficientMap]
  rw [hK, ← Category.comp_id (pointwiseTensorAction T Y K L), ← tensorHom_comp_tensorHom_assoc,
    tensorHom_id, ← eComp_eHomWhiskerRight]
  conv_lhs => rw [← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  change ((ihom.ev K).app L ≫ T.unit Y L) ≫ eHomWhiskerRight V g (T.tensor Y L) =
    T.equiv Y (pointwiseTensorAction T Y K L) ≫ eHomWhiskerRight V g (T.tensor Y L)
  rw [hY]

/-- The pointwise tensor bifunctor `A ⥤ V^C ⥤ A^C` extending `pointwiseTensor T`. -/
def diagramTensorBifunctor (T : EnrichedTensors V A) :
    A ⥤ EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V C A where
  obj a := pointwiseTensor T a
  map {a b} g :=
    { app P := homOfOrdinaryComponents (fun x ↦ T.coefficientMap g (P.toEnrichedFunctor.obj x))
        (fun x y ↦ by
          change (P.toEnrichedFunctor.map x y ≫ pointwiseTensorAction T a _ _) ≫
              eHomWhiskerLeft V _ (T.coefficientMap g _) =
            (P.toEnrichedFunctor.map x y ≫ pointwiseTensorAction T b _ _) ≫
              eHomWhiskerRight V (T.coefficientMap g _) _
          rw [Category.assoc, Category.assoc, pointwiseTensorAction_coefficientMap])
      naturality {P Q} f := ordinaryComponent_ext (fun x ↦ by
        simp only [component_comp, component_pointwiseTensor_map,
          component_homOfOrdinaryComponents]
        exact ((T.tensorBifunctor.map g).naturality (component f x))) }
  map_id a := NatTrans.ext (funext fun P ↦ ordinaryComponent_ext (fun x ↦ by
    simp only [NatTrans.id_app, component_id, component_homOfOrdinaryComponents]
    exact (T.tensorCoefficient (P.toEnrichedFunctor.obj x)).map_id a))
  map_comp {a b c} g h := NatTrans.ext (funext fun P ↦ ordinaryComponent_ext (fun x ↦ by
    simp only [NatTrans.comp_app, component_comp, component_homOfOrdinaryComponents]
    exact (T.tensorCoefficient (P.toEnrichedFunctor.obj x)).map_comp g h))

@[simp]
theorem component_diagramTensorBifunctor_map (T : EnrichedTensors V A)
    {a b : A} (g : a ⟶ b) (P : EnrichedFunctorCategory V C V) (x : C) :
    component (((diagramTensorBifunctor T).map g).app P) x =
      T.coefficientMap g (P.toEnrichedFunctor.obj x) := by
  simp only [diagramTensorBifunctor, component_homOfOrdinaryComponents]

/-- The represented enriched Hom bifunctor `Aᵒᵖ ⥤ A^C ⥤ V^C` extending `representedHom`. -/
def representedHomBifunctor :
    Aᵒᵖ ⥤ EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V C V where
  obj a := representedHom a.unop
  map {a b} g :=
    { app G := homOfOrdinaryComponents (fun x ↦ eHomWhiskerRight V g.unop (G.toEnrichedFunctor.obj x))
        (fun x y ↦ by
          rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
            enrichedOrdinaryCategorySelf_eHomWhiskerRight]
          apply uncurry_injective
          change uncurry ((G.toEnrichedFunctor.map x y ≫ curry (eComp V a.unop _ _)) ≫
              (ihom _).map (eHomWhiskerRight V g.unop _)) =
            uncurry ((G.toEnrichedFunctor.map x y ≫ curry (eComp V b.unop _ _)) ≫
              (pre (eHomWhiskerRight V g.unop _)).app _)
          rw [uncurry_natural_right, uncurry_pre_app, uncurry_natural_left,
            uncurry_natural_left, uncurry_curry, uncurry_curry]
          rw [Category.assoc, eComp_eHomWhiskerRight, ← whisker_exchange_assoc])
      naturality {G H} f := ordinaryComponent_ext (fun x ↦ by
        simp only [component_comp, component_representedHom_map, component_homOfOrdinaryComponents]
        exact eHom_whisker_exchange V g.unop (component f x)) }
  map_id a := NatTrans.ext (funext fun G ↦ ordinaryComponent_ext (fun x ↦ by
    simp only [NatTrans.id_app, component_id, component_homOfOrdinaryComponents, unop_id]
    exact eHomWhiskerRight_id V a.unop (G.toEnrichedFunctor.obj x)))
  map_comp {a b c} g h := NatTrans.ext (funext fun G ↦ ordinaryComponent_ext (fun x ↦ by
    simp only [NatTrans.comp_app, component_comp, component_homOfOrdinaryComponents, unop_comp]
    exact eHomWhiskerRight_comp V h.unop g.unop (G.toEnrichedFunctor.obj x)))

@[simp]
theorem component_representedHomBifunctor_map {a b : A} (g : a ⟶ b)
    (G : EnrichedFunctorCategory V C A) (x : C) :
    component ((representedHomBifunctor.map g.op).app G) x =
      eHomWhiskerRight V g (G.toEnrichedFunctor.obj x) := by
  simp only [representedHomBifunctor, component_homOfOrdinaryComponents]
  rfl

/-- Parametrized adjunction `T.tensorBifunctor ⊣₂ eHomFunctor V A`. -/
def tensorParametrizedAdjunction (T : EnrichedTensors V A) :
    T.tensorBifunctor ⊣₂ eHomFunctor V A :=
  ParametrizedAdjunction.mk' (fun a ↦ T.tensorParameterAdjunction a) (fun {X Y} f {K Z} g ↦ by
    have hEq (U : A) (m : T.tensor U K ⟶ Z) :
        ((T.tensorParameterAdjunction U).homEquiv K Z) m = T.homEquiv U K Z m := by
      unfold EnrichedTensors.tensorParameterAdjunction Adjunction.adjunctionOfEquivLeft
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    dsimp only [EnrichedTensors.tensorBifunctor, eHomFunctor]
    change ((T.tensorParameterAdjunction X).homEquiv K Z) (T.coefficientMap f K ≫ g) =
      ((T.tensorParameterAdjunction Y).homEquiv K Z) g ≫ eHomWhiskerRight V f Z
    rw [hEq, hEq, T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp,
      T.unit_coefficientMap_assoc, ← eHom_whisker_exchange]
    exact (Category.assoc _ _ _).symm)

/-- Parametrized adjunction `diagramTensorBifunctor T ⊣₂ representedHomBifunctor`. -/
def diagramTensorParametrizedAdjunction (T : EnrichedTensors V A) :
    diagramTensorBifunctor (C := C) T ⊣₂ representedHomBifunctor :=
  ParametrizedAdjunction.mk' (fun a ↦ pointwiseTensorHomAdjunction T a) (fun {a b} f {P G} g ↦ by
    apply ordinaryComponent_ext
    intro x
    change component ((pointwiseTensorHomAdjunction T a).homEquiv P G
        (((diagramTensorBifunctor T).map f).app P ≫ g)) x =
      component ((pointwiseTensorHomAdjunction T b).homEquiv P G g ≫
        (representedHomBifunctor.map f.op).app G) x
    simp only [component_pointwiseTensorHomAdjunction_homEquiv, component_comp,
      component_diagramTensorBifunctor_map, component_representedHomBifunctor_map]
    rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp,
      T.unit_coefficientMap_assoc, ← eHom_whisker_exchange]
    exact (Category.assoc _ _ _).symm)

/-- Pointwise evaluation turns a pullback-comparison square of `representedHomBifunctor`
into a pullback-comparison square of `eHomFunctor V A`. -/
def pullbackObjObj_eval [HasFiniteLimits V]
    {X Y : A} (i : X ⟶ Y) {M N : EnrichedFunctorCategory V C A} (p : M ⟶ N)
    (Q : (representedHomBifunctor (V := V) (C := C) (A := A)).PullbackObjObj i p) (x : C) :
    (eHomFunctor V A).PullbackObjObj i (component p x) where
  pt := Q.pt.toEnrichedFunctor.obj x
  fst := component Q.fst x
  snd := component Q.snd x
  isPullback := by
    let : ∀ K : V, (eCoyoneda V K).IsRightAdjoint := fun K ↦
      ((selfEnrichedTensors (V := V)).tensorParameterAdjunction K).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape WalkingCospan V V := ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
    let : PreservesLimitsOfShape WalkingCospan (evaluation (V := V) (C := C) (A := V) x) :=
      evaluation_preservesLimitsOfShape x
    have hp := Q.isPullback.map (evaluation x)
    exact hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)
      (by
        change component ((representedHom X).map p) x ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerLeft V X (component p x)
        rw [Category.comp_id, Category.id_comp, component_representedHom_map])
      (by
        change component ((representedHomBifunctor.map i.op).app N) x ≫ 𝟙 _ =
          𝟙 _ ≫ eHomWhiskerRight V i (N.toEnrichedFunctor.obj x)
        rw [Category.comp_id, Category.id_comp, component_representedHomBifunctor_map])

@[simp]
theorem pullbackObjObj_eval_π [HasFiniteLimits V]
    {X Y : A} (i : X ⟶ Y) {M N : EnrichedFunctorCategory V C A} (p : M ⟶ N)
    (Q : (representedHomBifunctor (V := V) (C := C) (A := A)).PullbackObjObj i p) (x : C) :
    (pullbackObjObj_eval i p Q x).π = component Q.π x := by
  apply (pullbackObjObj_eval i p Q x).isPullback.hom_ext
  · rw [Functor.PullbackObjObj.π_fst]
    change eHomWhiskerRight V i (M.toEnrichedFunctor.obj x) = component Q.π x ≫ component Q.fst x
    rw [← component_comp, Q.π_fst]
    exact (component_representedHomBifunctor_map i M x).symm
  · rw [Functor.PullbackObjObj.π_snd]
    change eHomWhiskerLeft V Y (component p x) = component Q.π x ≫ component Q.snd x
    rw [← component_comp, Q.π_snd]
    exact (component_representedHom_map Y p x).symm

private theorem hasFiniteLimits_selfDiagrams [HasFiniteLimits V] :
    HasFiniteLimits (EnrichedFunctorCategory V C V) where
  out J _ _ := by
    let (K : V) : (eCoyoneda V K).IsRightAdjoint :=
      ((selfEnrichedTensors (V := V)).tensorParameterAdjunction K).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape J V V := ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
    exact hasLimitsOfShape_of_hasConicalLimits

/-- Projective pushout-product property of `diagramTensorBifunctor T`:
tensoring a cofibration in `A` with a projective cofibration in `V^C` gives a
projective cofibration in `A^C`. -/
theorem projectiveCofibration_diagramTensor_pushoutObjObj [ModelCategory V] [ModelCategory A]
    (T : EnrichedTensors V A)
    (hT : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
      cofibrations A i → cofibrations V j → cofibrations A P.ι)
    {X Y : A} {i : X ⟶ Y} (hi : cofibrations A i)
    {P Q : EnrichedFunctorCategory V C V} {φ : P ⟶ Q}
    (hφ : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) φ)
    (R : (diagramTensorBifunctor (C := C) T).PushoutObjObj i φ) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) R.ι := by
  let : HasFiniteLimits (EnrichedFunctorCategory V C V) := hasFiniteLimits_selfDiagrams
  intro M N p hp
  let sq := Functor.PullbackObjObj.ofHasPullback
    (representedHomBifunctor (V := V) (C := C) (A := A)) i p
  apply ((diagramTensorParametrizedAdjunction (C := C) T).hasLiftingProperty_iff R sq).2
  apply hφ
  have hsq : ∀ x : C, trivialFibrations V (component sq.π x) := by
    intro x
    rw [← cofibrations_rlp]
    intro K L j hj
    rw [← pullbackObjObj_eval_π i p sq x]
    let P_push := Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j
    apply ((tensorParametrizedAdjunction T).hasLiftingProperty_iff P_push
      (pullbackObjObj_eval i p sq x)).1
    have htriv : trivialFibrations A (component p x) := ⟨hp.1 x, hp.2 x⟩
    rw [← cofibrations_rlp] at htriv
    exact htriv _ (hT i j P_push hi hj)
  exact ⟨fun x ↦ (hsq x).1, fun x ↦ (hsq x).2⟩

/-- A diagram is projectively cofibrant when the unique morphism from any initial
diagram is a projective cofibration. -/
def IsProjectivelyCofibrant [ModelCategory A] (F : EnrichedFunctorCategory V C A) : Prop :=
  ∀ ⦃I₀ : EnrichedFunctorCategory V C A⦄ (hI₀ : IsInitial I₀),
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) (hI₀.to F)

omit [MonoidalClosed V] in
theorem isProjectivelyCofibrant_iff_initial [ModelCategory A]
    [HasInitial (EnrichedFunctorCategory V C A)] (F : EnrichedFunctorCategory V C A) :
    IsProjectivelyCofibrant F ↔
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) (initial.to F) := by
  constructor
  · intro h
    exact h initialIsInitial
  · intro h I₀ hI₀
    let e : Arrow.mk (initial.to F) ≅ Arrow.mk (hI₀.to F) :=
      Arrow.isoMk (initialIsInitial.uniqueUpToIso hI₀) (Iso.refl F) (initialIsInitial.hom_ext _ _)
    exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).arrow_mk_iso_iff e).1 h

omit [MonoidalClosed V] in
theorem isProjectivelyCofibrant_iff_isCofibrant [ModelCategory A]
    [ModelCategory (EnrichedFunctorCategory V C A)]
    (hcof : cofibrations (EnrichedFunctorCategory V C A) =
      EnrichedFunctorCategory.projectiveCofibrations)
    (F : EnrichedFunctorCategory V C A) :
    IsProjectivelyCofibrant F ↔ IsCofibrant F := by
  rw [isProjectivelyCofibrant_iff_initial]
  change EnrichedFunctorCategory.projectiveCofibrations (initial.to F) ↔ Cofibration (initial.to F)
  rw [cofibration_iff, hcof]

omit [MonoidalClosed V] in
theorem IsProjectivelyCofibrant.of_iso [ModelCategory A]
    {F G : EnrichedFunctorCategory V C A} (e : F ≅ G) (hF : IsProjectivelyCofibrant F) :
    IsProjectivelyCofibrant G := by
  intro I₀ hI₀
  let e' : Arrow.mk (hI₀.to F) ≅ Arrow.mk (hI₀.to G) :=
    Arrow.isoMk (Iso.refl I₀) e (hI₀.hom_ext _ _)
  exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).arrow_mk_iso_iff e').1 (hF hI₀)

omit [MonoidalClosed V] in
theorem IsProjectivelyCofibrant.of_cofibration [ModelCategory A]
    {F G : EnrichedFunctorCategory V C A} {u : F ⟶ G}
    (hF : IsProjectivelyCofibrant F)
    (hu : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) u) :
    IsProjectivelyCofibrant G := by
  intro I₀ hI₀
  rw [show hI₀.to G = hI₀.to F ≫ u from hI₀.hom_ext _ _]
  exact (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).comp_mem _ _ (hF hI₀) hu

/-- Tensoring a cofibration in `A` with a projectively cofibrant diagram `F : V^C`
yields a projective cofibration in `A^C`. -/
theorem projectiveCofibration_diagramTensor_of_cofibrant [ModelCategory V] [ModelCategory A]
    [HasInitial (EnrichedFunctorCategory V C V)]
    (T : EnrichedTensors V A)
    (hT : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
      cofibrations A i → cofibrations V j → cofibrations A P.ι)
    {X Y : A} {i : X ⟶ Y} (hi : cofibrations A i)
    {F : EnrichedFunctorCategory V C V} (hF : IsProjectivelyCofibrant F) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)
      (((diagramTensorBifunctor (C := C) T).map i).app F) := by
  let (Z : A) : ((diagramTensorBifunctor (C := C) T).obj Z).IsLeftAdjoint :=
    (pointwiseTensorHomAdjunction T Z).isLeftAdjoint
  let R := Functor.PushoutObjObj.ofIsInitialRight
    (diagramTensorBifunctor (C := C) T) i (initial.to F) initialIsInitial
  exact projectiveCofibration_diagramTensor_pushoutObjObj T hT hi (hF initialIsInitial) R

end DiagramTensorAdjunction

section FreeAndRepresentable

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type w} [EnrichedCategory V C]

/-- The enriched covariant representable diagram `y ↦ (x ⟶[V] y)` in `V^C`. -/
def representableDiagram (x : C) : EnrichedFunctorCategory V C V :=
  WalkingRightModule.enrichedDiagram
    (WalkingRightModule.representable (inferInstance : EnrichedCategory V C) x)

/-- The free enriched diagram functor `T.freeEvaluation x` is naturally isomorphic to
tensoring with the enriched representable `representableDiagram x`. -/
def freeEvaluationIsoDiagramTensor {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (x : C) :
    T.freeEvaluation x ≅ (diagramTensorBifunctor (C := C) T).flip.obj (representableDiagram x) := by
  refine NatIso.ofComponents (fun X ↦ ?_) (fun {X Y} i ↦ ?_)
  · refine isoOfOrdinaryComponents (fun _ ↦ Iso.refl _) (fun y z ↦ ?_)
    change T.freeAction X x y z ≫ eHomWhiskerLeft V _ (𝟙 _) =
      (curry (eComp V x y z) ≫ pointwiseTensorAction T X _ _) ≫ eHomWhiskerRight V (𝟙 _) _
    rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
    apply (T.equiv X).injective
    rw [T.equiv_freeAction, T.equiv_natural_parameter]
    have hact : T.equiv X (pointwiseTensorAction T X (x ⟶[V] y) (x ⟶[V] z)) =
        (ihom.ev (x ⟶[V] y)).app (x ⟶[V] z) ≫ T.unit X (x ⟶[V] z) :=
      (T.equiv X).apply_symm_apply _
    rw [hact, ← Category.assoc, ← uncurry_eq, uncurry_curry]
  · apply ordinaryComponent_ext
    intro y
    simp only [component_comp, Functor.flip_obj_map, component_diagramTensorBifunctor_map,
      T.freeEvaluation_map_component, component_isoOfOrdinaryComponents_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
    rfl

@[simp]
theorem component_freeEvaluationIsoDiagramTensor_hom {A : Type a} [Category.{h} A]
    [EnrichedOrdinaryCategory V A] (T : EnrichedTensors V A) (x : C) (X : A) (y : C) :
    component ((freeEvaluationIsoDiagramTensor (C := C) T x).hom.app X) y = 𝟙 _ := by
  simp only [freeEvaluationIsoDiagramTensor, NatIso.ofComponents_hom_app,
    component_isoOfOrdinaryComponents_hom, Iso.refl_hom]

/-- The enriched representable `representableDiagram x` is isomorphic to the free
diagram on the monoidal unit `𝟙_ V`. -/
def representableDiagramIsoFreeUnit (x : C) :
    representableDiagram (V := V) x ≅ (selfEnrichedTensors.freeEvaluation x).obj (𝟙_ V) :=
  isoOfOrdinaryComponents (fun y ↦ (λ_ (x ⟶[V] y)).symm) (fun y z ↦ by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    apply uncurry_injective
    change uncurry (curry (eComp V x y z) ≫ (ihom _).map (λ_ (x ⟶[V] z)).inv) =
      uncurry ((selfEnrichedTensors (V := V)).freeAction (𝟙_ V) x y z ≫
        (pre (λ_ (x ⟶[V] y)).inv).app _)
    rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app]
    have hact' : uncurry ((selfEnrichedTensors (V := V)).freeAction (𝟙_ V) x y z) =
        (λ_ (x ⟶[V] y)).hom ▷ (y ⟶[V] z) ≫ eComp V x y z ≫ (λ_ (x ⟶[V] z)).inv := by
      have hu := congrArg uncurry ((selfEnrichedTensors (V := V)).equiv_freeAction (𝟙_ V) x y z)
      rw [EnrichedTensors.equiv_apply, uncurry_self_comp'] at hu
      change (α_ (𝟙_ V) (x ⟶[V] y) (y ⟶[V] z)).inv ≫
          (uncurry (curry (𝟙 (𝟙_ V ⊗ (x ⟶[V] y)))) ▷ (y ⟶[V] z)) ≫
            uncurry ((selfEnrichedTensors (V := V)).freeAction (𝟙_ V) x y z) =
          uncurry (eComp V x y z ≫ curry (𝟙 (𝟙_ V ⊗ (x ⟶[V] z)))) at hu
      rw [uncurry_curry, id_whiskerRight, Category.id_comp, uncurry_natural_left, uncurry_curry,
        Category.comp_id] at hu
      have h' : (λ_ (x ⟶[V] y)).inv ▷ (y ⟶[V] z) ≫
          uncurry ((selfEnrichedTensors (V := V)).freeAction (𝟙_ V) x y z) =
          eComp V x y z ≫ (λ_ (x ⟶[V] z)).inv := by
        calc
          _ = (λ_ ((x ⟶[V] y) ⊗ (y ⟶[V] z))).inv ≫
              (α_ (𝟙_ V) (x ⟶[V] y) (y ⟶[V] z)).inv ≫
                uncurry ((selfEnrichedTensors (V := V)).freeAction (𝟙_ V) x y z) := by
                rw [leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id_assoc]
          _ = (λ_ ((x ⟶[V] y) ⊗ (y ⟶[V] z))).inv ≫
              (𝟙_ V ◁ eComp V x y z) := by rw [hu]
          _ = eComp V x y z ≫ (λ_ (x ⟶[V] z)).inv := by
                rw [leftUnitor_inv_naturality]
      rw [← h', ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    rw [hact', ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp])

/-- When the monoidal unit `𝟙_ V` is cofibrant, every enriched representable diagram
is projectively cofibrant. -/
theorem isProjectivelyCofibrant_representableDiagram [ModelCategory V]
    [IsCofibrant (𝟙_ V)] (x : C) :
    IsProjectivelyCofibrant (representableDiagram (V := V) x) := by
  apply IsProjectivelyCofibrant.of_iso (representableDiagramIsoFreeUnit x).symm
  intro I₀ hI₀
  let F := (selfEnrichedTensors (V := V)).freeEvaluation x
  let : F.IsLeftAdjoint := ((selfEnrichedTensors (V := V)).freeEvaluationAdjunction x).isLeftAdjoint
  have hFI : IsInitial (F.obj (⊥_ V)) := initialIsInitial.isInitialObj F _
  let e : Arrow.mk (F.map (initial.to (𝟙_ V))) ≅ Arrow.mk (hI₀.to (F.obj (𝟙_ V))) :=
    Arrow.isoMk (hFI.uniqueUpToIso hI₀) (Iso.refl _) (hFI.hom_ext _ _)
  apply ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).arrow_mk_iso_iff e).1
  intro M N p hp
  apply ((selfEnrichedTensors.freeEvaluationAdjunction x).hasLiftingProperty_iff _ p).2
  have htriv : trivialFibrations V (component p x) := ⟨hp.1 x, hp.2 x⟩
  rw [← cofibrations_rlp] at htriv
  exact htriv _ (mem_cofibrations (initial.to (𝟙_ V)))

omit [MonoidalClosed V] in
/-- Any left adjoint to enriched restriction preserves projective cofibrations. -/
theorem leftAdjoint_preserves_projectiveCofibrations
    {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (f : EnrichedFunctor V C D)
    {L : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    (adj : L ⊣ restriction A f)
    {F G : EnrichedFunctorCategory V C A} {φ : F ⟶ G}
    (hφ : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A) φ) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := A) (L.map φ) := by
  intro M N p hp
  apply (adj.hasLiftingProperty_iff φ p).2
  apply hφ
  exact ⟨fun x ↦ by simpa only [restriction_map_component] using hp.1 (f.obj x),
    fun x ↦ by simpa only [restriction_map_component] using hp.2 (f.obj x)⟩

omit [MonoidalClosed V] in
/-- Any left adjoint to enriched restriction preserves projectively cofibrant objects. -/
theorem leftAdjoint_preserves_isProjectivelyCofibrant
    {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (f : EnrichedFunctor V C D)
    {L : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    (adj : L ⊣ restriction A f)
    {F : EnrichedFunctorCategory V C A} (hF : IsProjectivelyCofibrant F)
    [HasInitial (EnrichedFunctorCategory V C A)] :
    IsProjectivelyCofibrant (L.obj F) := by
  intro I₀ hI₀
  let : L.IsLeftAdjoint := adj.isLeftAdjoint
  have hLI : IsInitial (L.obj (⊥_ _)) := initialIsInitial.isInitialObj L _
  let e : Arrow.mk (L.map (initial.to F)) ≅ Arrow.mk (hI₀.to (L.obj F)) :=
    Arrow.isoMk (hLI.uniqueUpToIso hI₀) (Iso.refl _) (hLI.hom_ext _ _)
  exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := A)).arrow_mk_iso_iff e).1
    (leftAdjoint_preserves_projectiveCofibrations f adj (hF initialIsInitial))

/-- For any left adjoint `L ⊣ restriction V f`, `L` sends the representable at `x`
to the representable at `f.obj x`, and the adjunction unit matches `enrichedRepresentableUnit`. -/
def leftAdjoint_representableIso {D : Type w} [EnrichedCategory V D]
    (f : EnrichedFunctor V C D)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) (x : C) :
    L.obj (representableDiagram x) ≅ representableDiagram (f.obj x) := by
  let F : EnrichedReflexiveCoequalizers.Over
      (inferInstance : EnrichedCategory V C) (inferInstance : EnrichedCategory V D) f.obj :=
    ⟨f.map, f.map_id, f.map_comp⟩
  let u : representableDiagram x ⟶ (restriction V f).obj (representableDiagram (f.obj x)) :=
    WalkingRightModule.enrichedRepresentableUnit F x
  let a : L.obj (representableDiagram x) ⟶ representableDiagram (f.obj x) :=
    (adj.homEquiv _ _).symm u
  let b : representableDiagram (f.obj x) ⟶ L.obj (representableDiagram x) :=
    (WalkingRightModule.enrichedRepresentableUnitHomEquiv F x (L.obj (representableDiagram x))).symm
      (adj.unit.app (representableDiagram x))
  have ha : adj.unit.app (representableDiagram x) ≫ (restriction V f).map a = u :=
    (adj.homEquiv_unit _ _ a).symm.trans (Equiv.apply_symm_apply _ _)
  have hb : u ≫ (restriction V f).map b = adj.unit.app (representableDiagram x) := by
    change WalkingRightModule.enrichedRepresentableUnit F x ≫
      (WalkingRightModule.restrictEnrichedDiagram F).map b = _
    rw [← WalkingRightModule.enrichedRepresentableUnitHomEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  refine
    { hom := a
      inv := b
      hom_inv_id := (adj.homEquiv _ _).injective (by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, (restriction V f).map_comp,
          ← Category.assoc, ha, hb, (restriction V f).map_id]
        exact (Category.comp_id _).symm)
      inv_hom_id := (WalkingRightModule.enrichedRepresentableUnitHomEquiv F x _).injective (by
        rw [WalkingRightModule.enrichedRepresentableUnitHomEquiv_apply,
          WalkingRightModule.enrichedRepresentableUnitHomEquiv_apply]
        change u ≫ (restriction V f).map (b ≫ a) = u ≫ (restriction V f).map (𝟙 _)
        rw [(restriction V f).map_comp, ← Category.assoc, hb, ha,
          (restriction V f).map_id]
        exact (Category.comp_id _).symm) }

theorem unit_comp_leftAdjoint_representableIso {D : Type w} [EnrichedCategory V D]
    (f : EnrichedFunctor V C D)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) (x : C) :
    adj.unit.app (representableDiagram x) ≫
      (restriction V f).map (leftAdjoint_representableIso f adj x).hom =
      WalkingRightModule.enrichedRepresentableUnit
        (⟨f.map, f.map_id, f.map_comp⟩ : EnrichedReflexiveCoequalizers.Over
          (inferInstance : EnrichedCategory V C) (inferInstance : EnrichedCategory V D) f.obj) x :=
  (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The canonical isomorphism between `diagramTensorBifunctor T` and restriction along `f`,
with identity components at every index object. -/
def diagramTensorRestrictionIso {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (f : EnrichedFunctor V C D)
    (a : A) (P : EnrichedFunctorCategory V D V) :
    ((diagramTensorBifunctor (C := C) T).obj a).obj ((restriction V f).obj P) ≅
      (restriction A f).obj (((diagramTensorBifunctor (C := D) T).obj a).obj P) :=
  isoOfOrdinaryComponents (fun _ ↦ Iso.refl _) (fun x y ↦ by
    change ((f.map x y ≫ P.toEnrichedFunctor.map (f.obj x) (f.obj y)) ≫
        pointwiseTensorAction T a _ _) ≫ eHomWhiskerLeft V _ (𝟙 _) =
      (f.map x y ≫ P.toEnrichedFunctor.map (f.obj x) (f.obj y) ≫
        pointwiseTensorAction T a _ _) ≫ eHomWhiskerRight V (𝟙 _) _
    rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id, Category.assoc])

@[simp]
theorem component_diagramTensorRestrictionIso_inv {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (f : EnrichedFunctor V C D)
    (a : A) (P : EnrichedFunctorCategory V D V) (x : C) :
    component (diagramTensorRestrictionIso T f a P).inv x = 𝟙 _ := by
  simp only [diagramTensorRestrictionIso, component_isoOfOrdinaryComponents_inv, Iso.refl_inv]
  rfl

theorem diagramTensorRestrictionIso_naturality_left {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (f : EnrichedFunctor V C D)
    {a b : A} (i : a ⟶ b) (P : EnrichedFunctorCategory V D V) :
    (((diagramTensorBifunctor (C := C) T).map i).app ((restriction V f).obj P)) ≫
      (diagramTensorRestrictionIso T f b P).hom =
      (diagramTensorRestrictionIso T f a P).hom ≫
        (restriction A f).map (((diagramTensorBifunctor (C := D) T).map i).app P) := by
  apply ordinaryComponent_ext
  intro x
  rw [component_comp, component_comp, component_diagramTensorBifunctor_map,
    restriction_map_component, component_diagramTensorBifunctor_map,
    diagramTensorRestrictionIso, diagramTensorRestrictionIso,
    component_isoOfOrdinaryComponents_hom, component_isoOfOrdinaryComponents_hom]
  change T.coefficientMap i (P.toEnrichedFunctor.obj (f.obj x)) ≫ 𝟙 _ =
    𝟙 _ ≫ T.coefficientMap i (P.toEnrichedFunctor.obj (f.obj x))
  rw [Category.comp_id, Category.id_comp]

theorem diagramTensorRestrictionIso_naturality_right {D : Type w} [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    (T : EnrichedTensors V A) (f : EnrichedFunctor V C D)
    (a : A) {P Q : EnrichedFunctorCategory V D V} (u : P ⟶ Q) :
    ((diagramTensorBifunctor (C := C) T).obj a).map ((restriction V f).map u) ≫
      (diagramTensorRestrictionIso T f a Q).hom =
      (diagramTensorRestrictionIso T f a P).hom ≫
        (restriction A f).map (((diagramTensorBifunctor (C := D) T).obj a).map u) := by
  apply ordinaryComponent_ext
  intro x
  rw [component_comp, component_comp, restriction_map_component,
    diagramTensorRestrictionIso, diagramTensorRestrictionIso,
    component_isoOfOrdinaryComponents_hom, component_isoOfOrdinaryComponents_hom]
  dsimp only [diagramTensorBifunctor, Iso.refl_hom]
  rw [component_pointwiseTensor_map, component_pointwiseTensor_map, restriction_map_component,
    Category.comp_id, Category.id_comp]

/-- The inverse image of a weakly saturated morphism property along a small-colimit-preserving
functor is weakly saturated. -/
theorem isWeaklySaturated_inverseImage_of_preservesColimits
    {B E : Type*} [Category* B] [Category* E]
    (F : B ⥤ E) [PreservesColimitsOfSize.{w, w} F]
    (W : MorphismProperty E) [IsWeaklySaturated.{w} W] :
    IsWeaklySaturated.{w} (W.inverseImage F) where
  of_isPushout sq hf := by
    let : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
    exact W.of_isPushout (sq.map F) hf
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    rw [isStableUnderTransfiniteCompositionOfShape_iff]
    rintro X Y f ⟨hf⟩
    let : PreservesWellOrderContinuousOfShape J F := ⟨fun _ _ ↦ inferInstance⟩
    exact W.transfiniteCompositionsOfShape_le J _
      (transfiniteCompositionsOfShape_map_of_preserves J F f ⟨hf⟩)
  isStableUnderCoproductsOfShape J := by
    constructor
    intro X₁ X₂ c₁ c₂ h₁ h₂ f hf g hg
    exact IsStableUnderColimitsOfShape.condition (W := W) (X₁ ⋙ F) (X₂ ⋙ F)
      (F.mapCocone c₁) (F.mapCocone c₂) (isColimitOfPreserves F h₁)
      (isColimitOfPreserves F h₂) (Functor.whiskerRight f F) hf (F.map g) (fun j ↦ by
        simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← F.map_comp, hg])

/-- A criterion for statement `(1)` of HTT Proposition A.3.3.9: if the restriction along
`f : C ⟶ D` of every representable diagram of `D` is projectively cofibrant, then
`restriction A f` preserves projective cofibrations for every combinatorial `V`-enriched
model category `A`. -/
theorem restriction_preserves_projectiveCofibrations_of_representable
    [ModelCategory V] [HasInitial (EnrichedFunctorCategory V C V)]
    {D : Type w} [EnrichedCategory V D] (f : EnrichedFunctor V C D)
    (hRep : ∀ x : D, IsProjectivelyCofibrant ((restriction V f).obj (representableDiagram x)))
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hT : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
      cofibrations A i → cofibrations V j → cofibrations A P.ι)
    (I_A : MorphismProperty A) [IsSmall.{w} I_A] (hI : I_A.rlp = trivialFibrations A) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := A) ≤
      (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).inverseImage
        (restriction A f) := by
  let : PreservesColimitsOfSize.{w, w} (restriction A f) := restriction_preservesColimits S f
  let : IsWeaklySaturated.{w}
      ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).inverseImage
        (restriction A f)) :=
    isWeaklySaturated_inverseImage_of_preservesColimits (restriction A f) _
  rw [projectiveCofibrations_eq_weakSaturation_free (C := D) T S I_A hI]
  apply weakSaturation_le
  rintro _ _ _ ⟨⟨x, g⟩⟩
  have hRestrCof := hRep x
  have hTens := projectiveCofibration_diagramTensor_of_cofibrant T hT g.prop hRestrCof
  let e₁ : Arrow.mk ((T.freeEvaluation x).map g.val.hom) ≅
      Arrow.mk (((diagramTensorBifunctor (C := D) T).map g.val.hom).app
        (representableDiagram x)) :=
    Arrow.isoMk ((freeEvaluationIsoDiagramTensor T x).app g.val.left)
      ((freeEvaluationIsoDiagramTensor T x).app g.val.right)
      ((freeEvaluationIsoDiagramTensor T x).hom.naturality g.val.hom).symm
  let e₂ : Arrow.mk (((diagramTensorBifunctor (C := C) T).map g.val.hom).app
        ((restriction V f).obj (representableDiagram x))) ≅
      Arrow.mk ((restriction A f).map (((diagramTensorBifunctor (C := D) T).map g.val.hom).app
        (representableDiagram x))) :=
    Arrow.isoMk (diagramTensorRestrictionIso T f g.val.left _)
      (diagramTensorRestrictionIso T f g.val.right _)
      (diagramTensorRestrictionIso_naturality_left T f g.val.hom _).symm
  let e : Arrow.mk (((diagramTensorBifunctor (C := C) T).map g.val.hom).app
        ((restriction V f).obj (representableDiagram x))) ≅
      Arrow.mk ((restriction A f).map ((T.freeEvaluation x).map g.val.hom)) :=
    e₂ ≪≫ (restriction A f).mapArrow.mapIso e₁.symm
  exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).arrow_mk_iso_iff e).1 hTens


/-- The `(2) ⇒ (1)` step in the proof of HTT Proposition A.3.3.9:
if `f : C ⟶ D` is surjective on objects and the unit `F ⟶ f^* L F` is a projective
cofibration for every projectively cofibrant `F : V^C`, then `restriction A f`
preserves projective cofibrations for every combinatorial `V`-enriched model category `A`. -/
theorem restriction_preserves_projectiveCofibrations_of_unit
    [ModelCategory V] [IsCofibrant (𝟙_ V)] [HasInitial (EnrichedFunctorCategory V C V)]
    {D : Type w} [EnrichedCategory V D]
    (f : EnrichedFunctor V C D) (hf : Function.Surjective f.obj)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f)
    (h2 : ∀ F : EnrichedFunctorCategory V C V, IsProjectivelyCofibrant F →
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) (adj.unit.app F))
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hT : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
      cofibrations A i → cofibrations V j → cofibrations A P.ι)
    (I_A : MorphismProperty A) [IsSmall.{w} I_A] (hI : I_A.rlp = trivialFibrations A) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := A) ≤
      (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).inverseImage
        (restriction A f) := by
  refine restriction_preserves_projectiveCofibrations_of_representable f (fun x ↦ ?_) T S hT I_A hI
  obtain ⟨x₀, rfl⟩ := hf x
  have hR₀ : IsProjectivelyCofibrant (representableDiagram (V := V) x₀) :=
    isProjectivelyCofibrant_representableDiagram x₀
  have hUnit : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)
      (adj.unit.app (representableDiagram x₀)) := h2 _ hR₀
  exact (hR₀.of_cofibration hUnit).of_iso
    ((restriction V f).mapIso (leftAdjoint_representableIso f adj x₀))

end FreeAndRepresentable

section PushoutCornerSaturation

variable {E : Type*} [Category* E] [HasColimitsOfSize.{w, w} E]

private theorem hasPushouts_of_hasColimits : HasPushouts E :=
  hasColimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv.{w, w} WalkingSpan).symm

/-- Given an endofunctor `T` with a natural transformation `η : 𝟭 E ⟶ T`, the pushout-corner
property for `W` asks that for every pushout `P` of `φ : F' ⟶ F` along `η.app F'`, the induced
corner map `P ⟶ T.obj F` belongs to `W`. -/
def pushoutCornerProp (W : MorphismProperty E) {T : E ⥤ E} (η : 𝟭 E ⟶ T) :
    MorphismProperty E :=
  fun F' F φ ↦ ∀ ⦃P : E⦄ {inl : F ⟶ P} {inr : T.obj F' ⟶ P}
    (sq : IsPushout φ (η.app F') inl inr),
    W (sq.desc (η.app F) (T.map φ) (η.naturality φ))

omit [HasColimitsOfSize.{w, w} E] in
theorem pushoutCornerProp_iff_of_isPushout (W : MorphismProperty E) [W.RespectsIso]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T) {F' F P : E} {φ : F' ⟶ F} {inl : F ⟶ P} {inr : T.obj F' ⟶ P}
    (sq : IsPushout φ (η.app F') inl inr) :
    pushoutCornerProp W η φ ↔ W (sq.desc (η.app F) (T.map φ) (η.naturality φ)) := by
  constructor
  · intro h
    exact h sq
  · intro h P' inl' inr' sq'
    let e := sq.isoIsPushout _ _ sq'
    have hcomm : e.hom ≫ sq'.desc (η.app F) (T.map φ) (η.naturality φ) =
        sq.desc (η.app F) (T.map φ) (η.naturality φ) := by
      apply sq.hom_ext
      · rw [IsPushout.inl_isoIsPushout_hom_assoc, sq'.inl_desc, sq.inl_desc]
      · rw [IsPushout.inr_isoIsPushout_hom_assoc, sq'.inr_desc, sq.inr_desc]
    let ea : Arrow.mk (sq.desc (η.app F) (T.map φ) (η.naturality φ)) ≅
        Arrow.mk (sq'.desc (η.app F) (T.map φ) (η.naturality φ)) :=
      Arrow.isoMk e (Iso.refl _) (by
        change e.hom ≫ sq'.desc (η.app F) (T.map φ) (η.naturality φ) =
          sq.desc (η.app F) (T.map φ) (η.naturality φ) ≫ 𝟙 _
        rw [Category.comp_id]
        exact hcomm)
    exact (W.arrow_mk_iso_iff ea).1 h

private theorem pushoutCornerProp_retract (W : MorphismProperty E) [W.IsStableUnderRetracts]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T) : (pushoutCornerProp W η).IsStableUnderRetracts where
  of_retract {A B C D} {f g} r hg := by
    let : HasPushouts E := hasPushouts_of_hasColimits.{w}
    let sqf := IsPushout.of_hasPushout f (η.app A)
    let sqg := IsPushout.of_hasPushout g (η.app C)
    rw [pushoutCornerProp_iff_of_isPushout W η sqf]
    have hg' := (pushoutCornerProp_iff_of_isPushout W η sqg).1 hg
    let df := sqf.desc (η.app B) (T.map f) (η.naturality f)
    let dg := sqg.desc (η.app D) (T.map g) (η.naturality g)
    have hri : f ≫ r.i.right = r.i.left ≫ g := r.i.w.symm
    have hrr : g ≫ r.r.right = r.r.left ≫ f := r.r.w.symm
    let pi : pushout f (η.app A) ⟶ pushout g (η.app C) :=
      sqf.desc (r.i.right ≫ pushout.inl g (η.app C)) (T.map r.i.left ≫ pushout.inr g (η.app C)) (by
        rw [← Category.assoc, hri, Category.assoc, sqg.w, ← η.naturality_assoc]
        rfl)
    let pr : pushout g (η.app C) ⟶ pushout f (η.app A) :=
      sqg.desc (r.r.right ≫ pushout.inl f (η.app A)) (T.map r.r.left ≫ pushout.inr f (η.app A)) (by
        rw [← Category.assoc, hrr, Category.assoc, sqf.w, ← η.naturality_assoc]
        rfl)
    have hpir : pi ≫ pr = 𝟙 _ := by
      apply sqf.hom_ext
      · rw [sqf.inl_desc_assoc, Category.assoc, sqg.inl_desc, ← Category.assoc, r.retract_right,
          Category.id_comp, Category.comp_id]
      · rw [sqf.inr_desc_assoc, Category.assoc, sqg.inr_desc, ← Category.assoc, ← T.map_comp,
          r.retract_left, T.map_id, Category.id_comp, Category.comp_id]
    have hwi : pi ≫ dg = df ≫ T.map r.i.right := by
      apply sqf.hom_ext
      · rw [sqf.inl_desc_assoc, Category.assoc, sqg.inl_desc, sqf.inl_desc_assoc]
        exact η.naturality r.i.right
      · rw [sqf.inr_desc_assoc, Category.assoc, sqg.inr_desc, sqf.inr_desc_assoc,
          ← T.map_comp, ← T.map_comp, hri]
    have hwr : pr ≫ df = dg ≫ T.map r.r.right := by
      apply sqg.hom_ext
      · rw [sqg.inl_desc_assoc, Category.assoc, sqf.inl_desc, sqg.inl_desc_assoc]
        exact η.naturality r.r.right
      · rw [sqg.inr_desc_assoc, Category.assoc, sqf.inr_desc, sqg.inr_desc_assoc,
          ← T.map_comp, ← T.map_comp, hrr]
    let ret : RetractArrow df dg :=
      { i := Arrow.homMk pi (T.map r.i.right) hwi
        r := Arrow.homMk pr (T.map r.r.right) hwr
        retract := Arrow.hom_ext _ _ hpir (by
          change T.map r.i.right ≫ T.map r.r.right = 𝟙 _
          rw [← T.map_comp, r.retract_right]
          exact T.map_id B) }
    exact W.of_retract ret hg'

private theorem pushoutCornerProp_cobaseChange (W : MorphismProperty E) [W.IsStableUnderCobaseChange]
    {T : E ⥤ E} [PreservesColimitsOfSize.{w, w} T] (η : 𝟭 E ⟶ T) :
    (pushoutCornerProp W η).IsStableUnderCobaseChange where
  of_isPushout := by
    intro F' F G' G φ g' ψ g sq hφ
    let : HasPushouts E := hasPushouts_of_hasColimits.{w}
    let : PreservesColimitsOfSize.{0, 0} T :=
      preservesSmallestColimits_of_preservesColimits T
    let sqφ := IsPushout.of_hasPushout φ (η.app F')
    let sqψ := IsPushout.of_hasPushout ψ (η.app G')
    rw [pushoutCornerProp_iff_of_isPushout W η sqψ]
    have hφ' := (pushoutCornerProp_iff_of_isPushout W η sqφ).1 hφ
    let dφ := sqφ.desc (η.app F) (T.map φ) (η.naturality φ)
    let dψ := sqψ.desc (η.app G) (T.map ψ) (η.naturality ψ)
    let k : pushout φ (η.app F') ⟶ pushout ψ (η.app G') :=
      sqφ.desc (g ≫ pushout.inl ψ (η.app G')) (T.map g' ≫ pushout.inr ψ (η.app G')) (by
        rw [sq.flip.w_assoc, sqψ.w, ← η.naturality_assoc]
        rfl)
    have hk_outer : IsPushout φ (η.app F' ≫ T.map g') (pushout.inl φ (η.app F') ≫ k)
        (pushout.inr ψ (η.app G')) := by
      have hp := sq.flip.paste_vert sqψ
      have hnat : g' ≫ η.app G' = η.app F' ≫ T.map g' := η.naturality g'
      rw [hnat, ← sqφ.inl_desc (g ≫ pushout.inl ψ (η.app G'))
        (T.map g' ≫ pushout.inr ψ (η.app G'))] at hp
      exact hp
    have hk_left : IsPushout (pushout.inr φ (η.app F')) (T.map g') k (pushout.inr ψ (η.app G')) :=
      (hk_outer.flip.of_left (sqφ.inr_desc _ _ _).symm sqφ.flip).flip
    have hT_outer : IsPushout (pushout.inr φ (η.app F') ≫ dφ) (T.map g') (T.map g)
        (pushout.inr ψ (η.app G') ≫ dψ) := by
      rw [sqφ.inr_desc, sqψ.inr_desc]
      exact sq.flip.map T
    have hcomm : k ≫ dψ = dφ ≫ T.map g := by
      apply sqφ.hom_ext
      · rw [sqφ.inl_desc_assoc, Category.assoc, sqψ.inl_desc, sqφ.inl_desc_assoc]
        exact η.naturality g
      · rw [sqφ.inr_desc_assoc, Category.assoc, sqψ.inr_desc, sqφ.inr_desc_assoc,
          ← T.map_comp, ← T.map_comp, sq.flip.w]
    have hpush : IsPushout dφ k (T.map g) dψ :=
      hT_outer.of_left hcomm.symm hk_left
    exact W.of_isPushout hpush.flip hφ'

private def pushoutColimitDiagram [HasPushouts E]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K]
    {D : K ⥤ E} (S : Cocone D) {Y : E} (a : S.pt ⟶ Y) : K ⥤ E where
  obj k := pushout (S.ι.app k ≫ a) (η.app (D.obj k))
  map {j k} u := pushout.desc (pushout.inl _ _) (T.map (D.map u) ≫ pushout.inr _ _) (by
    have hw : S.ι.app j ≫ a = D.map u ≫ (S.ι.app k ≫ a) := by
      rw [← S.w_assoc u]
    rw [hw, Category.assoc, pushout.condition]
    exact η.naturality_assoc (D.map u) _)
  map_id k := by apply pushout.hom_ext <;> simp
  map_comp u v := by apply pushout.hom_ext <;> simp

private def pushoutColimitCocone [HasPushouts E]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K]
    {D : K ⥤ E} (S : Cocone D) {Y : E} (a : S.pt ⟶ Y) :
    Cocone (pushoutColimitDiagram η S a) where
  pt := pushout a (η.app S.pt)
  ι :=
    { app k := pushout.desc (pushout.inl a (η.app S.pt))
        (T.map (S.ι.app k) ≫ pushout.inr a (η.app S.pt)) (by
          rw [Category.assoc, pushout.condition]
          exact η.naturality_assoc (S.ι.app k) _)
      naturality j k u := by
        apply pushout.hom_ext
        · simp [pushoutColimitDiagram]
        · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
            pushoutColimitDiagram, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            ← T.map_comp_assoc, S.w] }

/-- Given a diagram `D : K ⥤ E` indexed by a preorder with bottom element `⊥`, a colimit cocone
`S` for `D`, and a morphism `a : S.pt ⟶ Y`, the pushout `pushout a (η.app S.pt)` is the colimit
of the pointwise pushouts `k ↦ pushout (S.ι.app k ≫ a) (η.app (D.obj k))`. -/
private def pushoutColimitOfCocone [HasPushouts E]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K] [OrderBot K]
    {D : K ⥤ E} (S : Cocone D) (hS : IsColimit S)
    [PreservesColimit D T]
    {Y : E} (a : S.pt ⟶ Y) :
    IsColimit (pushoutColimitCocone η S a) := by
  let hTS : IsColimit (T.mapCocone S) := isColimitOfPreserves T hS
  let tCocone (s : Cocone (pushoutColimitDiagram η S a)) : Cocone (D ⋙ T) :=
    { pt := s.pt
      ι :=
        { app k := pushout.inr _ _ ≫ s.ι.app k
          naturality j k u := by
            have hw := s.w u
            dsimp only [pushoutColimitDiagram] at hw
            rw [← hw, pushout.inr_desc_assoc]
            simp } }
  have hy (s : Cocone (pushoutColimitDiagram η S a)) (k : K) :
      pushout.inl (S.ι.app k ≫ a) (η.app (D.obj k)) ≫ s.ι.app k =
        pushout.inl (S.ι.app ⊥ ≫ a) (η.app (D.obj ⊥)) ≫ s.ι.app ⊥ := by
    have hw := s.w (homOfLE (bot_le : (⊥ : K) ≤ k))
    dsimp only [pushoutColimitDiagram] at hw
    rw [← hw, pushout.inl_desc_assoc]
  refine IsColimit.mk (fun s ↦ ?_) (fun s k ↦ ?_) (fun s m hm ↦ ?_)
  · refine pushout.desc (pushout.inl _ _ ≫ s.ι.app ⊥) (hTS.desc (tCocone s)) ?_
    apply hS.hom_ext
    intro k
    rw [← Category.assoc, ← hy s k, pushout.condition_assoc]
    have hfac : T.map (S.ι.app k) ≫ hTS.desc (tCocone s) =
        pushout.inr (S.ι.app k ≫ a) (η.app (D.obj k)) ≫ s.ι.app k := hTS.fac (tCocone s) k
    rw [← hfac]
    exact (η.naturality_assoc (S.ι.app k) _).symm
  · apply pushout.hom_ext
    · simp only [pushoutColimitCocone, pushout.inl_desc_assoc, pushout.inl_desc]
      exact (hy s k).symm
    · simp only [pushoutColimitCocone, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
      exact hTS.fac (tCocone s) k
  · apply pushout.hom_ext
    · rw [pushout.inl_desc]
      have h0 := congrArg (pushout.inl (S.ι.app ⊥ ≫ a) (η.app (D.obj ⊥)) ≫ ·) (hm ⊥)
      simpa only [pushoutColimitCocone, pushout.inl_desc_assoc] using h0
    · rw [pushout.inr_desc]
      apply hTS.hom_ext
      intro k
      rw [hTS.fac]
      have hk := congrArg (pushout.inr (S.ι.app k ≫ a) (η.app (D.obj k)) ≫ ·) (hm k)
      change T.map (S.ι.app k) ≫ pushout.inr a (η.app S.pt) ≫ m =
        pushout.inr (S.ι.app k ≫ a) (η.app (D.obj k)) ≫ s.ι.app k
      simpa only [pushoutColimitCocone, pushout.inr_desc_assoc, Category.assoc] using hk

private def transfinitePushoutDiagram [HasPushouts E]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K] {D : K ⥤ E} (S : Cocone D) : K ⥤ E where
  obj k := pushout (S.ι.app k) (η.app (D.obj k))
  map {j k} u := pushout.desc (pushout.inl _ _) (T.map (D.map u) ≫ pushout.inr _ _) (by
    rw [← S.w u, Category.assoc, pushout.condition]
    exact η.naturality_assoc (D.map u) _)
  map_id k := by apply pushout.hom_ext <;> simp
  map_comp u v := by apply pushout.hom_ext <;> simp

private def transfinitePushoutCocone [HasPushouts E]
    {T : E ⥤ E} (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K] {D : K ⥤ E} (S : Cocone D) :
    Cocone (transfinitePushoutDiagram η S) where
  pt := T.obj S.pt
  ι :=
    { app k := pushout.desc (η.app S.pt) (T.map (S.ι.app k)) (η.naturality (S.ι.app k))
      naturality j k u := by
        apply pushout.hom_ext
        · simp [transfinitePushoutDiagram]
        · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
            transfinitePushoutDiagram, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            ← T.map_comp, S.w] }

private def isColimit_transfinitePushoutCocone [HasPushouts E]
    {T : E ⥤ E} [PreservesColimitsOfSize.{w, w} T] (η : 𝟭 E ⟶ T)
    {K : Type w} [Preorder K] [OrderBot K] {D : K ⥤ E} (S : Cocone D) (hS : IsColimit S) :
    IsColimit (transfinitePushoutCocone η S) := by
  have hcol := pushoutColimitOfCocone η S hS (𝟙 S.pt)
  let eP : pushoutColimitDiagram η S (𝟙 S.pt) ≅ transfinitePushoutDiagram η S :=
    NatIso.ofComponents (fun j ↦
      { hom := pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
          calc (S.ι.app j ≫ 𝟙 S.pt) ≫ pushout.inl (S.ι.app j) (η.app (D.obj j))
              = S.ι.app j ≫ pushout.inl (S.ι.app j) (η.app (D.obj j)) :=
                congrArg (· ≫ _) (Category.comp_id _)
            _ = η.app (D.obj j) ≫ pushout.inr (S.ι.app j) (η.app (D.obj j)) := pushout.condition)
        inv := pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
          calc S.ι.app j ≫ pushout.inl (S.ι.app j ≫ 𝟙 S.pt) (η.app (D.obj j))
              = (S.ι.app j ≫ 𝟙 S.pt) ≫ pushout.inl (S.ι.app j ≫ 𝟙 S.pt) (η.app (D.obj j)) :=
                congrArg (· ≫ _) (Category.comp_id _).symm
            _ = η.app (D.obj j) ≫ pushout.inr (S.ι.app j ≫ 𝟙 S.pt) (η.app (D.obj j)) :=
                pushout.condition)
        hom_inv_id := by
          apply pushout.hom_ext
          · simp [pushoutColimitDiagram]
          · simp [pushoutColimitDiagram]
        inv_hom_id := by
          apply pushout.hom_ext
          · simp [transfinitePushoutDiagram]
          · simp [transfinitePushoutDiagram] })
      (fun {j k} u ↦ by
        apply pushout.hom_ext
        · simp [pushoutColimitDiagram, transfinitePushoutDiagram]
        · simp [pushoutColimitDiagram, transfinitePushoutDiagram])
  let ePt : pushout (𝟙 S.pt) (η.app S.pt) ≅ T.obj S.pt :=
    { hom := pushout.desc (η.app S.pt) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
      inv := pushout.inr _ _
      hom_inv_id := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, Category.comp_id]
          simpa only [Category.id_comp] using
            (pushout.condition (f := 𝟙 S.pt) (g := η.app S.pt)).symm
        · rw [pushout.inr_desc_assoc, Category.id_comp, Category.comp_id]
      inv_hom_id := pushout.inr_desc _ _ _ }
  refine (IsColimit.equivOfNatIsoOfIso eP (pushoutColimitCocone η S (𝟙 S.pt))
    (transfinitePushoutCocone η S) (Cocone.ext ePt (fun j ↦ ?_))).1 hcol
  change (eP.inv.app j ≫ (pushoutColimitCocone η S (𝟙 S.pt)).ι.app j) ≫ ePt.hom =
    (transfinitePushoutCocone η S).ι.app j
  rw [Category.assoc]
  apply pushout.hom_ext
  · dsimp only [eP, ePt, pushoutColimitCocone, transfinitePushoutCocone,
      NatIso.ofComponents_inv_app]
    rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, pushout.inl_desc, pushout.inl_desc]
  · dsimp only [eP, ePt, pushoutColimitCocone, transfinitePushoutCocone,
      NatIso.ofComponents_inv_app]
    rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
    simp only [Functor.const_obj_obj, Category.comp_id, pushout.inr_desc]

omit [HasColimitsOfSize.{w, w} E] in
private theorem isWellOrderContinuous_transfinitePushoutDiagram [HasPushouts E]
    {T : E ⥤ E} [PreservesColimitsOfSize.{w, w} T] (η : 𝟭 E ⟶ T)
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {D : J ⥤ E} [D.IsWellOrderContinuous] (S : Cocone D) :
    (transfinitePushoutDiagram η S).IsWellOrderContinuous := by
  constructor
  intro m hm
  let : OrderBot (Set.Iio m) := { bot := ⟨⊥, hm.bot_lt⟩, bot_le _ := bot_le }
  let Sm := (Set.principalSegIio m).cocone D
  have hSm : IsColimit Sm := D.isColimitOfIsWellOrderContinuous m hm
  have hcol := pushoutColimitOfCocone η Sm hSm (S.ι.app m)
  have hSm_w (k : Set.Iio m) : Sm.ι.app k ≫ S.ι.app m = S.ι.app k.1 :=
    S.w (homOfLE k.2.le)
  let eP : pushoutColimitDiagram η Sm (S.ι.app m) ≅
      (Set.principalSegIio m).monotone.functor ⋙ transfinitePushoutDiagram η S :=
    NatIso.ofComponents (fun k ↦
      { hom := pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
          calc (Sm.ι.app k ≫ S.ι.app m) ≫ pushout.inl (S.ι.app k.1) (η.app (D.obj k.1))
              = S.ι.app k.1 ≫ pushout.inl (S.ι.app k.1) (η.app (D.obj k.1)) :=
                congrArg (· ≫ _) (hSm_w k)
            _ = η.app (D.obj k.1) ≫ pushout.inr (S.ι.app k.1) (η.app (D.obj k.1)) :=
                pushout.condition)
        inv := pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
          calc S.ι.app k.1 ≫ pushout.inl (Sm.ι.app k ≫ S.ι.app m) (η.app (D.obj k.1))
              = (Sm.ι.app k ≫ S.ι.app m) ≫ pushout.inl (Sm.ι.app k ≫ S.ι.app m) (η.app (D.obj k.1)) :=
                congrArg (· ≫ _) (hSm_w k).symm
            _ = η.app (D.obj k.1) ≫ pushout.inr (Sm.ι.app k ≫ S.ι.app m) (η.app (D.obj k.1)) :=
                pushout.condition)
        hom_inv_id := by
          apply pushout.hom_ext
          · simp [pushoutColimitDiagram]
          · simp [pushoutColimitDiagram]
        inv_hom_id := by
          apply pushout.hom_ext
          · simp [transfinitePushoutDiagram]
          · simp [transfinitePushoutDiagram] })
      (fun {j k} u ↦ by
        apply pushout.hom_ext
        · simp [pushoutColimitDiagram, transfinitePushoutDiagram]
        · simp [pushoutColimitDiagram, transfinitePushoutDiagram])
  refine ⟨(IsColimit.equivOfNatIsoOfIso eP (pushoutColimitCocone η Sm (S.ι.app m))
    ((Set.principalSegIio m).cocone (transfinitePushoutDiagram η S))
    (Cocone.ext (Iso.refl _) (fun k ↦ ?_))).1 hcol⟩
  change (eP.inv.app k ≫ (pushoutColimitCocone η Sm (S.ι.app m)).ι.app k) ≫ 𝟙 _ =
    (transfinitePushoutDiagram η S).map (homOfLE k.2.le)
  rw [Category.comp_id]
  apply pushout.hom_ext
  · dsimp only [eP, pushoutColimitCocone, transfinitePushoutDiagram,
      NatIso.ofComponents_inv_app]
    rw [pushout.inl_desc_assoc, pushout.inl_desc, pushout.inl_desc]
    rfl
  · dsimp only [eP, pushoutColimitCocone, transfinitePushoutDiagram,
      NatIso.ofComponents_inv_app]
    rw [pushout.inr_desc_assoc, pushout.inr_desc, pushout.inr_desc]
    rfl

private theorem pushoutCornerProp_transfinite (W : MorphismProperty E)
    [W.IsStableUnderCobaseChange] [W.IsStableUnderTransfiniteComposition.{w}]
    {T : E ⥤ E} [PreservesColimitsOfSize.{w, w} T] (η : 𝟭 E ⟶ T) :
    (pushoutCornerProp W η).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    refine ⟨?_⟩
    rintro F₀ F_top φ ⟨t⟩
    let : HasPushouts E := hasPushouts_of_hasColimits.{w}
    let S : Cocone t.F := Cocone.mk F_top t.incl
    let H : J ⥤ E := transfinitePushoutDiagram η S
    let cH : Cocone H := transfinitePushoutCocone η S
    have hcH : IsColimit cH := isColimit_transfinitePushoutCocone η S t.isColimit
    have hHcont : H.IsWellOrderContinuous :=
      isWellOrderContinuous_transfinitePushoutDiagram η S
    have hstep (j : J) (hj : ¬ IsMax j) : W (H.map (homOfLE (Order.le_succ j))) := by
      let s := t.F.map (homOfLE (Order.le_succ j))
      let sq_s := IsPushout.of_hasPushout s (η.app (t.F.obj j))
      let sq_j := IsPushout.of_hasPushout (t.incl.app j) (η.app (t.F.obj j))
      let sq_succ := IsPushout.of_hasPushout (t.incl.app (Order.succ j))
        (η.app (t.F.obj (Order.succ j)))
      have hsW : W (sq_s.desc (η.app (t.F.obj (Order.succ j))) (T.map s) (η.naturality s)) :=
        (pushoutCornerProp_iff_of_isPushout W η sq_s).1 (t.map_mem j hj)
      let d_s := sq_s.desc (η.app (t.F.obj (Order.succ j))) (T.map s) (η.naturality s)
      have hsw : s ≫ t.incl.app (Order.succ j) = t.incl.app j := S.w (homOfLE (Order.le_succ j))
      let q : pushout s (η.app (t.F.obj j)) ⟶ H.obj j :=
        sq_s.desc (t.incl.app (Order.succ j) ≫ pushout.inl (t.incl.app j) (η.app (t.F.obj j)))
          (pushout.inr (t.incl.app j) (η.app (t.F.obj j))) (by
          rw [← Category.assoc, hsw, sq_j.w])
      have hq_sq : IsPushout (t.incl.app (Order.succ j)) (pushout.inl s (η.app (t.F.obj j)))
          (pushout.inl (t.incl.app j) (η.app (t.F.obj j))) q := by
        have houter : IsPushout (s ≫ t.incl.app (Order.succ j)) (η.app (t.F.obj j))
            (pushout.inl (t.incl.app j) (η.app (t.F.obj j)))
            (pushout.inr s (η.app (t.F.obj j)) ≫ q) := by
          rw [hsw, sq_s.inr_desc]
          exact sq_j
        exact houter.of_left (sq_s.inl_desc _ _ _).symm sq_s
      have hcomm : d_s ≫ pushout.inr (t.incl.app (Order.succ j)) (η.app (t.F.obj (Order.succ j))) =
          q ≫ H.map (homOfLE (Order.le_succ j)) := by
        apply sq_s.hom_ext
        · rw [sq_s.inl_desc_assoc, sq_s.inl_desc_assoc, Category.assoc]
          have hinl : pushout.inl (t.incl.app j) (η.app (t.F.obj j)) ≫
              H.map (homOfLE (Order.le_succ j)) =
              pushout.inl (t.incl.app (Order.succ j)) (η.app (t.F.obj (Order.succ j))) := by
            simp [H, S, transfinitePushoutDiagram]
          rw [hinl, sq_succ.w]
        · rw [sq_s.inr_desc_assoc, sq_s.inr_desc_assoc]
          simp [H, S, transfinitePushoutDiagram, s]
      have houter2 : IsPushout (t.incl.app (Order.succ j))
          (pushout.inl s (η.app (t.F.obj j)) ≫ d_s)
          (pushout.inl (t.incl.app j) (η.app (t.F.obj j)) ≫ H.map (homOfLE (Order.le_succ j)))
          (pushout.inr (t.incl.app (Order.succ j)) (η.app (t.F.obj (Order.succ j)))) := by
        rw [sq_s.inl_desc]
        have hinl : pushout.inl (t.incl.app j) (η.app (t.F.obj j)) ≫
            H.map (homOfLE (Order.le_succ j)) =
            pushout.inl (t.incl.app (Order.succ j)) (η.app (t.F.obj (Order.succ j))) := by
          simp [H, S, transfinitePushoutDiagram]
        rw [hinl]
        exact sq_succ
      have hpush : IsPushout d_s q
          (pushout.inr (t.incl.app (Order.succ j)) (η.app (t.F.obj (Order.succ j))))
          (H.map (homOfLE (Order.le_succ j))) :=
        houter2.flip.of_left hcomm hq_sq.flip
      exact W.of_isPushout hpush.flip hsW
    let sqφ := IsPushout.of_hasPushout φ (η.app F₀)
    rw [pushoutCornerProp_iff_of_isPushout W η sqφ]
    let eBot : H.obj ⊥ ≅ pushout φ (η.app F₀) :=
      { hom := pushout.desc (pushout.inl φ (η.app F₀)) (T.map t.isoBot.hom ≫ pushout.inr φ (η.app F₀))
          (by
            have h1 : t.incl.app ⊥ = t.isoBot.hom ≫ φ := ((Iso.eq_inv_comp t.isoBot).1 t.fac.symm).symm
            calc t.incl.app ⊥ ≫ pushout.inl φ (η.app F₀)
                = (t.isoBot.hom ≫ φ) ≫ pushout.inl φ (η.app F₀) := congrArg (· ≫ _) h1
              _ = t.isoBot.hom ≫ η.app F₀ ≫ pushout.inr φ (η.app F₀) := by
                  rw [Category.assoc, pushout.condition]
              _ = η.app (t.F.obj ⊥) ≫ T.map t.isoBot.hom ≫ pushout.inr φ (η.app F₀) :=
                  η.naturality_assoc t.isoBot.hom _)
        inv := pushout.desc (pushout.inl (t.incl.app ⊥) (η.app (t.F.obj ⊥)))
          (T.map t.isoBot.inv ≫ pushout.inr (t.incl.app ⊥) (η.app (t.F.obj ⊥)))
          (by
            calc φ ≫ pushout.inl (t.incl.app ⊥) (η.app (t.F.obj ⊥))
                = (t.isoBot.inv ≫ t.incl.app ⊥) ≫ pushout.inl (t.incl.app ⊥) (η.app (t.F.obj ⊥)) :=
                  congrArg (· ≫ _) t.fac.symm
              _ = t.isoBot.inv ≫ η.app (t.F.obj ⊥) ≫ pushout.inr (t.incl.app ⊥) (η.app (t.F.obj ⊥)) := by
                  rw [Category.assoc, pushout.condition]
              _ = η.app F₀ ≫ T.map t.isoBot.inv ≫ pushout.inr (t.incl.app ⊥) (η.app (t.F.obj ⊥)) :=
                  η.naturality_assoc t.isoBot.inv _)
        hom_inv_id := by
          apply pushout.hom_ext
          · simp [H, S, transfinitePushoutDiagram]
          · simp [H, S, transfinitePushoutDiagram, ← T.map_comp_assoc]
        inv_hom_id := by
          apply pushout.hom_ext
          · simp [S]
          · simp [S, ← T.map_comp_assoc] }
    have hfac : eBot.inv ≫ cH.ι.app ⊥ = sqφ.desc (η.app F_top) (T.map φ) (η.naturality φ) := by
      apply sqφ.hom_ext
      · simp [eBot, cH, S, transfinitePushoutCocone]
      · simp [eBot, cH, S, transfinitePushoutCocone, ← T.map_comp, t.fac]
    let tc : W.TransfiniteCompositionOfShape J (sqφ.desc (η.app F_top) (T.map φ) (η.naturality φ)) :=
      { F := H
        isoBot := eBot
        isWellOrderContinuous := hHcont
        incl := cH.ι
        isColimit := hcH
        fac := hfac
        map_mem := hstep }
    exact W.transfiniteCompositionsOfShape_le J _ tc.mem

/-- If `T : E ⥤ E` preserves `w`-small colimits and `W` is `w`-weakly saturated,
then `pushoutCornerProp W η` is `w`-weakly saturated. -/
theorem isWeaklySaturated_pushoutCornerProp (W : MorphismProperty E) [IsWeaklySaturated.{w} W]
    {T : E ⥤ E} [PreservesColimitsOfSize.{w, w} T] (η : 𝟭 E ⟶ T) :
    IsWeaklySaturated.{w} (pushoutCornerProp W η) := by
  let : (pushoutCornerProp W η).IsStableUnderRetracts := pushoutCornerProp_retract W η
  let : (pushoutCornerProp W η).IsStableUnderCobaseChange := pushoutCornerProp_cobaseChange W η
  let : (pushoutCornerProp W η).IsStableUnderTransfiniteComposition.{w} :=
    pushoutCornerProp_transfinite W η
  exact (isWeaklySaturated_iff_of_hasCoproducts (pushoutCornerProp W η)).2
    ⟨inferInstance, inferInstance, inferInstance⟩

end PushoutCornerSaturation

section SingleWalkingAttachment

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [IsLocallyPresentable.{w} V]

private theorem hasColimits_selfDiagrams (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (C : EnrichedCat.{w, u, w} V) :
    HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := by
  let S_V := selfEnrichedCotensors hR
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V C V) :=
    EnrichedFunctorCategory.isLocallyPresentable C selfEnrichedTensors S_V
  infer_instance

/-- Left Kan extension of the free diagram at `x` is the free diagram at `f.obj x`,
naturally in the coefficient `K : V`, and the adjunction unit matches tensoring `K`
with `enrichedRepresentableUnit`. -/
private def leftAdjoint_freeEvaluationIso
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) (x : C) :
    (selfEnrichedTensors.freeEvaluation x) ⋙ L ≅
      selfEnrichedTensors.freeEvaluation (f.obj x) := by
  let adj₁ : (selfEnrichedTensors.freeEvaluation x) ⋙ L ⊣
      restriction V f ⋙ evaluation x :=
    (selfEnrichedTensors.freeEvaluationAdjunction x).comp adj
  let adj₁' : (selfEnrichedTensors.freeEvaluation x) ⋙ L ⊣ evaluation (f.obj x) :=
    adj₁.ofNatIsoRight (restrictionEvaluation f x)
  exact adj₁'.leftAdjointUniq (selfEnrichedTensors.freeEvaluationAdjunction (f.obj x))

omit [IsLocallyPresentable.{w} V] in
private theorem leftAdjoint_freeEvaluationIso_unit
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) (x : C) (K : V) :
    let T_V := selfEnrichedTensors (V := V)
    let eL (X : V) : (T_V.freeEvaluation x).obj X ≅
        ((diagramTensorBifunctor (C := C) T_V).obj X).obj (representableDiagram x) :=
      (freeEvaluationIsoDiagramTensor T_V x).app X
    let eR (X : V) : (restriction V f).obj (L.obj ((T_V.freeEvaluation x).obj X)) ≅
        ((diagramTensorBifunctor (C := C) T_V).obj X).obj
          ((restriction V f).obj (representableDiagram (f.obj x))) :=
      (restriction V f).mapIso ((leftAdjoint_freeEvaluationIso f adj x).app X) ≪≫
        (restriction V f).mapIso ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app X) ≪≫
          (diagramTensorRestrictionIso T_V f X (representableDiagram (f.obj x))).symm
    adj.unit.app ((T_V.freeEvaluation x).obj K) ≫ (eR K).hom =
      (eL K).hom ≫ ((diagramTensorBifunctor (C := C) T_V).obj K).map
        (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x) := by
  intro T_V eL eR
  apply ((T_V.freeEvaluationAdjunction x).homEquiv K _).injective
  have hEq (M : EnrichedFunctorCategory V C V) (m : (T_V.freeEvaluation x).obj K ⟶ M) :
      ((T_V.freeEvaluationAdjunction x).homEquiv K M) m = T_V.generator x K ≫ component m x := by
    unfold EnrichedTensors.freeEvaluationAdjunction Adjunction.adjunctionOfEquivLeft
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [hEq, hEq]
  have hRHS : T_V.generator x K ≫ component ((eL K).hom ≫
      ((diagramTensorBifunctor (C := C) T_V).obj K).map
        (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x)) x =
      T_V.generator (f.obj x) K := by
    rw [component_comp]
    have heL : component (eL K).hom x = 𝟙 _ :=
      component_freeEvaluationIsoDiagramTensor_hom T_V x K x
    have hmap : component (((diagramTensorBifunctor (C := C) T_V).obj K).map
        (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x)) x =
        K ◁ f.map x x := by
      dsimp only [diagramTensorBifunctor]
      rw [component_pointwiseTensor_map, WalkingRightModule.enrichedRepresentableUnit_component]
      exact selfEnrichedTensors_tensorParameter_map K (f.map x x)
    rw [heL, Category.id_comp, hmap]
    apply (eHomEquiv V).injective
    change eHomEquiv V (T_V.generator x K ≫ K ◁ f.map x x) = eHomEquiv V (T_V.generator (f.obj x) K)
    rw [enrichedOrdinaryCategorySelf_homEquiv, enrichedOrdinaryCategorySelf_homEquiv]
    apply uncurry_injective
    rw [curry', curry', uncurry_curry, uncurry_curry]
    have hgen (Z : EnrichedCat.{w, u, w} V) (z : Z) :
        T_V.generator z K = (ρ_ K).inv ≫ K ◁ eId V z := by
      apply (eHomEquiv V).injective
      rw [EnrichedTensors.generator, Equiv.apply_symm_apply, enrichedOrdinaryCategorySelf_homEquiv]
      apply uncurry_injective
      change uncurry (eId V z ≫ curry (𝟙 (K ⊗ (z ⟶[V] z)))) =
        uncurry (curry' ((ρ_ K).inv ≫ K ◁ eId V z))
      rw [uncurry_natural_left, curry', uncurry_curry, uncurry_curry, Category.comp_id,
        Iso.hom_inv_id_assoc]
    rw [hgen C x, hgen D (f.obj x), Category.assoc, ← MonoidalCategory.whiskerLeft_comp, f.map_id]
  rw [hRHS]
  have hL : T_V.generator x K ≫
      component (adj.unit.app ((T_V.freeEvaluation x).obj K) ≫
        (restriction V f).map ((leftAdjoint_freeEvaluationIso f adj x).hom.app K)) x =
      T_V.generator (f.obj x) K := by
    let adj₁ := ((T_V.freeEvaluationAdjunction x).comp adj).ofNatIsoRight (restrictionEvaluation f x)
    have hu := Adjunction.unit_leftAdjointUniq_hom adj₁ (T_V.freeEvaluationAdjunction (f.obj x))
    have huK := congrArg (fun τ ↦ τ.app K) hu
    dsimp only [NatTrans.comp_app, Functor.comp_obj, Functor.id_obj] at huK
    have hu_unit (Z : EnrichedCat.{w, u, w} V) (z : Z) :
        (T_V.freeEvaluationAdjunction z).unit.app K = T_V.generator z K := by
      rw [← Adjunction.homEquiv_id]
      unfold EnrichedTensors.freeEvaluationAdjunction Adjunction.adjunctionOfEquivLeft
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      change T_V.generator z K ≫ component (𝟙 ((T_V.freeEvaluation z).obj K)) z = T_V.generator z K
      rw [component_id]
      exact Category.comp_id _
    have hcomp1 : adj₁.unit.app K = T_V.generator x K ≫
        component (adj.unit.app ((T_V.freeEvaluation x).obj K)) x := by
      dsimp only [adj₁, Adjunction.ofNatIsoRight, restrictionEvaluation]
      rw [NatTrans.comp_app, Adjunction.comp_unit_app, hu_unit]
      simp only [Functor.whiskerLeft_app, NatIso.ofComponents_hom_app, Iso.refl_hom]
      exact Category.comp_id _
    rw [hcomp1, hu_unit] at huK
    rw [component_comp, ← Category.assoc, restriction_map_component]
    exact huK
  have heR : component (eR K).hom x =
      component ((restriction V f).map ((leftAdjoint_freeEvaluationIso f adj x).hom.app K)) x := by
    dsimp only [eR, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [component_comp, component_comp, restriction_map_component, restriction_map_component]
    have h1 := component_freeEvaluationIsoDiagramTensor_hom T_V (f.obj x) K (f.obj x)
    have h2 := component_diagramTensorRestrictionIso_inv T_V f K (representableDiagram (f.obj x)) x
    change component ((leftAdjoint_freeEvaluationIso f adj x).hom.app K) (f.obj x) ≫
      component ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).hom.app K) (f.obj x) ≫
        component (diagramTensorRestrictionIso T_V f K (representableDiagram (f.obj x))).inv x = _
    rw [h1, h2]
    erw [Category.comp_id, Category.comp_id]
    exact (restriction_map_component f _ x).symm
  rw [component_comp, heR, ← component_comp]
  exact hL

variable [ModelCategory V]

/-- Statement `(3)` in the proof of HTT Proposition A.3.3.9 (p. 875) for any enriched functor
`f : C ⟶ D` whose units at representable diagrams are projective cofibrations: for every
projective cofibration `φ : F' ⟶ F` in `V^C`, the pushout-corner map
`F ⊔_{F'} f^* L F' ⟶ f^* L F` is a projective cofibration in `V^C`. -/
theorem unit_pushoutCorner_projectiveCofibration_of_representableUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D)
    (hu : ∀ x : C, EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)
      (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x))
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) ≤
      pushoutCornerProp
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)) adj.unit := by
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := hasColimits_selfDiagrams hR C
  let : HasPushouts (EnrichedFunctorCategory V C V) := hasPushouts_of_hasColimits.{w}
  let S_V := selfEnrichedCotensors hR
  let T_V := selfEnrichedTensors (V := V)
  let : L.IsLeftAdjoint := adj.isLeftAdjoint
  let : PreservesColimitsOfSize.{w, w} (restriction V f) := restriction_preservesColimits S_V f
  let : PreservesColimitsOfSize.{w, w} (L ⋙ restriction V f) := inferInstance
  let : IsWeaklySaturated.{w}
      (pushoutCornerProp
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)) adj.unit) :=
    isWeaklySaturated_pushoutCornerProp _ adj.unit
  conv_lhs => rw [projectiveCofibrations_eq_weakSaturation_free (C := C) T_V S_V I_V hI]
  apply weakSaturation_le
  rintro _ _ _ ⟨⟨x, k⟩⟩
  let φ := (T_V.freeEvaluation x).map k.val.hom
  let u : representableDiagram x ⟶ (restriction V f).obj (representableDiagram (f.obj x)) :=
    WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x
  let eL (X : V) : (T_V.freeEvaluation x).obj X ≅
      ((diagramTensorBifunctor (C := C) T_V).obj X).obj (representableDiagram x) :=
    (freeEvaluationIsoDiagramTensor T_V x).app X
  let eR (X : V) : (restriction V f).obj (L.obj ((T_V.freeEvaluation x).obj X)) ≅
      ((diagramTensorBifunctor (C := C) T_V).obj X).obj
        ((restriction V f).obj (representableDiagram (f.obj x))) :=
    (restriction V f).mapIso ((leftAdjoint_freeEvaluationIso f adj x).app X) ≪≫
      (restriction V f).mapIso ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app X) ≪≫
        (diagramTensorRestrictionIso T_V f X (representableDiagram (f.obj x))).symm
  have hnatL : φ ≫ (eL k.val.right).hom =
      (eL k.val.left).hom ≫ (((diagramTensorBifunctor (C := C) T_V).map k.val.hom).app
        (representableDiagram x)) :=
    (freeEvaluationIsoDiagramTensor T_V x).hom.naturality k.val.hom
  have hnatR : (restriction V f).map (L.map φ) ≫ (eR k.val.right).hom =
      (eR k.val.left).hom ≫ (((diagramTensorBifunctor (C := C) T_V).map k.val.hom).app
        ((restriction V f).obj (representableDiagram (f.obj x)))) := by
    dsimp only [eR, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    have hn1 : L.map φ ≫ ((leftAdjoint_freeEvaluationIso f adj x).app k.val.right).hom =
        ((leftAdjoint_freeEvaluationIso f adj x).app k.val.left).hom ≫
          (T_V.freeEvaluation (f.obj x)).map k.val.hom :=
      (leftAdjoint_freeEvaluationIso f adj x).hom.naturality k.val.hom
    have hn2 : (T_V.freeEvaluation (f.obj x)).map k.val.hom ≫
        ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.right).hom =
        ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.left).hom ≫
          (((diagramTensorBifunctor (C := D) T_V).map k.val.hom).app
            (representableDiagram (f.obj x))) :=
      (freeEvaluationIsoDiagramTensor T_V (f.obj x)).hom.naturality k.val.hom
    calc (restriction V f).map (L.map φ) ≫
            (restriction V f).map ((leftAdjoint_freeEvaluationIso f adj x).app k.val.right).hom ≫
            (restriction V f).map ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.right).hom ≫
            (diagramTensorRestrictionIso T_V f k.val.right (representableDiagram (f.obj x))).inv
        = (restriction V f).map (((leftAdjoint_freeEvaluationIso f adj x).app k.val.left).hom ≫
              (T_V.freeEvaluation (f.obj x)).map k.val.hom) ≫
            (restriction V f).map ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.right).hom ≫
            (diagramTensorRestrictionIso T_V f k.val.right (representableDiagram (f.obj x))).inv := by
          rw [← (restriction V f).map_comp_assoc, hn1]
      _ = (restriction V f).map ((leftAdjoint_freeEvaluationIso f adj x).app k.val.left).hom ≫
            (restriction V f).map (((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.left).hom ≫
              (((diagramTensorBifunctor (C := D) T_V).map k.val.hom).app
                (representableDiagram (f.obj x)))) ≫
            (diagramTensorRestrictionIso T_V f k.val.right (representableDiagram (f.obj x))).inv := by
          rw [(restriction V f).map_comp, Category.assoc]
          congr 1
          rw [← (restriction V f).map_comp_assoc, hn2]
      _ = ((restriction V f).map ((leftAdjoint_freeEvaluationIso f adj x).app k.val.left).hom ≫
            (restriction V f).map ((freeEvaluationIsoDiagramTensor T_V (f.obj x)).app k.val.left).hom ≫
            (diagramTensorRestrictionIso T_V f k.val.left (representableDiagram (f.obj x))).inv) ≫
            (((diagramTensorBifunctor (C := C) T_V).map k.val.hom).app
              ((restriction V f).obj (representableDiagram (f.obj x)))) := by
          rw [(restriction V f).map_comp]
          simp only [Category.assoc]
          congr 2
          rw [Iso.comp_inv_eq, Category.assoc, diagramTensorRestrictionIso_naturality_left,
            Iso.inv_hom_id_assoc]
  have hunitL := leftAdjoint_freeEvaluationIso_unit f adj x k.val.left
  have hunitR := leftAdjoint_freeEvaluationIso_unit f adj x k.val.right
  let sqφ := IsPushout.of_hasPushout φ (adj.unit.app ((T_V.freeEvaluation x).obj k.val.left))
  change pushoutCornerProp _ adj.unit φ
  rw [pushoutCornerProp_iff_of_isPushout _ adj.unit sqφ]
  let P_tens : (diagramTensorBifunctor (C := C) T_V).PushoutObjObj k.val.hom u :=
    { pt := pushout φ (adj.unit.app ((T_V.freeEvaluation x).obj k.val.left))
      inl := (eL k.val.right).inv ≫ pushout.inl φ _
      inr := (eR k.val.left).inv ≫ pushout.inr φ _
      isPushout := sqφ.of_iso (eL k.val.left) (eL k.val.right) (eR k.val.left) (Iso.refl _)
        hnatL hunitL (by simp) (by simp) }
  have hι : sqφ.desc (adj.unit.app ((T_V.freeEvaluation x).obj k.val.right))
      ((restriction V f).map (L.map φ)) (adj.unit.naturality φ) ≫ (eR k.val.right).hom =
      P_tens.ι := by
    apply P_tens.isPushout.hom_ext
    · rw [P_tens.inl_ι]
      change ((eL k.val.right).inv ≫ pushout.inl φ _) ≫ _ = _
      rw [Category.assoc, sqφ.inl_desc_assoc, hunitR, Iso.inv_hom_id_assoc]
    · rw [P_tens.inr_ι]
      change ((eR k.val.left).inv ≫ pushout.inr φ _) ≫ _ = _
      rw [Category.assoc, sqφ.inr_desc_assoc, hnatR, Iso.inv_hom_id_assoc]
  have hu_proj : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) u :=
    hu x
  have hP := projectiveCofibration_diagramTensor_pushoutObjObj T_V
    (selfEnrichedTensors_pushoutCofibration productCof) k.prop hu_proj P_tens
  let ea : Arrow.mk (sqφ.desc (adj.unit.app ((T_V.freeEvaluation x).obj k.val.right))
      ((restriction V f).map (L.map φ)) (adj.unit.naturality φ)) ≅ Arrow.mk P_tens.ι :=
    Arrow.isoMk (Iso.refl _) (eR k.val.right) (by
      change 𝟙 _ ≫ P_tens.ι = _ ≫ (eR k.val.right).hom
      rw [Category.id_comp]
      exact hι.symm)
  exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).arrow_mk_iso_iff ea).2 hP

/-- Statement `(2)` of HTT Proposition A.3.3.9 for any enriched functor `f : C ⟶ D` whose
units at representable diagrams are projective cofibrations: for every projectively cofibrant
`F : V^C`, the unit `F ⟶ f^* L F` is a projective cofibration. -/
theorem unit_projectiveCofibration_of_representableUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D)
    (hu : ∀ x : C, EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)
      (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x))
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f)
    {F : EnrichedFunctorCategory V C V} (hF : IsProjectivelyCofibrant F) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) (adj.unit.app F) := by
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := hasColimits_selfDiagrams hR C
  let S_V := selfEnrichedCotensors hR
  let : L.IsLeftAdjoint := adj.isLeftAdjoint
  let : PreservesColimitsOfSize.{w, w} (restriction V f) := restriction_preservesColimits S_V f
  have hI0 : IsInitial ((L ⋙ restriction V f).obj (⊥_ _)) :=
    initialIsInitial.isInitialObj (L ⋙ restriction V f) _
  have hpush : IsPushout (initial.to F) (adj.unit.app (⊥_ _)) (𝟙 F) (hI0.to F) := by
    refine IsPushout.of_isColimit' ⟨initialIsInitial.hom_ext _ _⟩ ?_
    refine PushoutCocone.IsColimit.mk _ (fun s ↦ s.inl) (fun _ ↦ Category.id_comp _)
      (fun s ↦ hI0.hom_ext _ _) (fun s m hm _ ↦ by simpa only [Category.id_comp] using hm)
  have hpc := unit_pushoutCorner_projectiveCofibration_of_representableUnit
    hR productCof I_V hI f hu adj (initial.to F) (hF initialIsInitial) hpush
  have hdesc : hpush.desc (adj.unit.app F) ((L ⋙ restriction V f).map (initial.to F))
      (adj.unit.naturality (initial.to F)) = adj.unit.app F := by
    simpa only [Category.id_comp] using hpush.inl_desc (adj.unit.app F)
      ((L ⋙ restriction V f).map (initial.to F)) (adj.unit.naturality (initial.to F))
  rwa [hdesc] at hpc

/-- Statement `(3)` in the proof of HTT Proposition A.3.3.9 (p. 875) for a single walking-arrow
pushout `f : C ⟶ D`: for every projective cofibration `φ : F' ⟶ F` in `V^C`, the pushout-corner
map `F ⊔_{F'} f^* L F' ⟶ f^* L F` is a projective cofibration in `V^C`. -/
theorem walkingAttachment_unit_pushoutCorner_projectiveCofibration
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {S T : V} (j : S ⟶ T) [Cofibration j]
    {C D : EnrichedCat.{w, u, w} V} (p : walkingArrow S ⟶ C) {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (sq : IsPushout (walkingArrowMap j) p g f)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) ≤
      pushoutCornerProp
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)) adj.unit := by
  refine unit_pushoutCorner_projectiveCofibration_of_representableUnit hR productCof I_V hI f
    (fun x ↦ ?_) adj
  let (K : V) : PreservesColimitsOfSize.{w, w} (tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits
  let (K : V) : PreservesColimitsOfSize.{w, w} (tensorRight K) :=
    letI := hR K; (Adjunction.ofIsLeftAdjoint (tensorRight K)).leftAdjoint_preservesColimits
  exact WalkingRightModule.enrichedProjectiveCofibration_walkingAttachmentUnit
    j allCofibrant productCof p sq x

/-- Statement `(2)` of HTT Proposition A.3.3.9 for a single walking-arrow pushout `f : C ⟶ D`:
for every projectively cofibrant `F : V^C`, the unit `F ⟶ f^* L F` is a projective cofibration. -/
theorem walkingAttachment_unit_projectiveCofibration
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {S T : V} (j : S ⟶ T) [Cofibration j]
    {C D : EnrichedCat.{w, u, w} V} (p : walkingArrow S ⟶ C) {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (sq : IsPushout (walkingArrowMap j) p g f)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restriction V f)
    {F : EnrichedFunctorCategory V C V} (hF : IsProjectivelyCofibrant F) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) (adj.unit.app F) := by
  refine unit_projectiveCofibration_of_representableUnit hR productCof I_V hI f
    (fun x ↦ ?_) adj hF
  let (K : V) : PreservesColimitsOfSize.{w, w} (tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits
  let (K : V) : PreservesColimitsOfSize.{w, w} (tensorRight K) :=
    letI := hR K; (Adjunction.ofIsLeftAdjoint (tensorRight K)).leftAdjoint_preservesColimits
  exact WalkingRightModule.enrichedProjectiveCofibration_walkingAttachmentUnit
    j allCofibrant productCof p sq x

end SingleWalkingAttachment

end HigherToposTheory.EnrichedModel
