module

public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
public import HigherToposTheory.Chapter1.SimplicialTensorMate

/-!
# Sharp simplicial model structure on marked simplicial sets over a base

Packages `SharpSliceEnrichment` and `SharpSimplicialCartesianModel` (HTT Corollary 3.1.4.4)
into the Book's `EnrichedOrdinaryCategory`, `SimplicialTensorCotensor`,
`SimplicialTensorCotensor.IsModelCompatible`, and `EnrichedModelTensors` interfaces for
`MarkedSSetOver S`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (S : SSet.{u})

/-- The sharp enriched ordinary category structure on `MarkedSSetOver S`,
extending `sharpSliceEnrichment S` via `sharpMapOverUnitEquiv`. -/
@[instance_reducible] def sharpSliceOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} (MarkedSSetOver S) where
  toEnrichedCategory := sharpSliceEnrichment S
  homEquiv := @sharpMapOverUnitEquiv S
  homEquiv_id := @sharpMapOverUnitEquiv_id S
  homEquiv_comp := @sharpMapOverUnitEquiv_comp S

attribute [local instance] sharpSliceOrdinaryEnrichment

private theorem sharpCotensorOverHomEquiv_natural_right {S : SSet.{u}} (K : SSet.{u})
    (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S} (f : Y ⟶ Z)
    (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpCotensorOverHomEquiv K X Z (g ≫ sharpMapOverPostcomp X f) =
      sharpCotensorOverHomEquiv K X Y g ≫ (sharpCotensorFunctor S K).map f := by
  rw [← sharpTensorCotensorAdjunction_homEquiv, ← sharpTensorCotensorAdjunction_homEquiv,
    ← (sharpTensorCotensorAdjunction S K).homEquiv_naturality_right]
  congr 1
  apply Over.OverMorphism.ext
  rw [sharpTensorHomEquiv_left, Over.comp_left, sharpTensorHomEquiv_left,
    sharpMapOverEquiv_comp_postcomp]

theorem sharpCotensorRestriction_naturality {S : SSet.{u}} {K L : SSet.{u}} (j : K ⟶ L)
    {Y Z : MarkedSSetOver S} (f : Y ⟶ Z) :
    sharpCotensorRestriction j Y ≫ (sharpCotensorFunctor S K).map f =
      (sharpCotensorFunctor S L).map f ≫ sharpCotensorRestriction j Z := by
  let g := (sharpCotensorOverHomEquiv L (sharpCotensorOver L Y) Y).symm (𝟙 _)
  have hg : sharpCotensorOverHomEquiv L (sharpCotensorOver L Y) Y g = 𝟙 _ :=
    Equiv.apply_symm_apply _ _
  have h1 : sharpCotensorRestriction j Y ≫ (sharpCotensorFunctor S K).map f =
      sharpCotensorOverHomEquiv K (sharpCotensorOver L Y) Z
        ((j ≫ g) ≫ sharpMapOverPostcomp (sharpCotensorOver L Y) f) := by
    rw [sharpCotensorOverHomEquiv_natural_right, sharpCotensorOverHomEquiv_comp_parameter, hg,
      Category.id_comp]
  have h2 : (sharpCotensorFunctor S L).map f ≫ sharpCotensorRestriction j Z =
      sharpCotensorOverHomEquiv K (sharpCotensorOver L Y) Z
        (j ≫ (g ≫ sharpMapOverPostcomp (sharpCotensorOver L Y) f)) := by
    rw [sharpCotensorOverHomEquiv_comp_parameter, sharpCotensorOverHomEquiv_natural_right, hg,
      Category.id_comp]
  rw [h1, h2, Category.assoc]

/-- The contravariant-in-parameter sharp cotensor bifunctor on `MarkedSSetOver S`. -/
@[expose] def sharpCotensorBifunctor :
    SSet.{u}ᵒᵖ ⥤ MarkedSSetOver S ⥤ MarkedSSetOver S where
  obj K := sharpCotensorFunctor S K.unop
  map {K L} f :=
    { app := fun Y ↦ sharpCotensorRestriction f.unop Y
      naturality := fun _ _ g ↦ (sharpCotensorRestriction_naturality f.unop g).symm }
  map_id K := by
    apply NatTrans.ext; funext Y
    let g := (sharpCotensorOverHomEquiv K.unop (sharpCotensorOver K.unop Y) Y).symm (𝟙 _)
    have hg : sharpCotensorOverHomEquiv K.unop (sharpCotensorOver K.unop Y) Y g = 𝟙 _ :=
      Equiv.apply_symm_apply _ _
    have h := sharpCotensorOverHomEquiv_comp_parameter (𝟙 K.unop) (sharpCotensorOver K.unop Y) Y g
    rw [Category.id_comp, hg, Category.id_comp] at h
    exact h.symm
  map_comp {K L M} f g := by
    apply NatTrans.ext; funext Y
    let u := (sharpCotensorOverHomEquiv K.unop (sharpCotensorOver K.unop Y) Y).symm (𝟙 _)
    have hu : sharpCotensorOverHomEquiv K.unop (sharpCotensorOver K.unop Y) Y u = 𝟙 _ :=
      Equiv.apply_symm_apply _ _
    have h1 := sharpCotensorOverHomEquiv_comp_parameter (g.unop ≫ f.unop)
      (sharpCotensorOver K.unop Y) Y u
    rw [hu, Category.id_comp] at h1
    have h2 : sharpCotensorOverHomEquiv M.unop (sharpCotensorOver K.unop Y) Y
        (g.unop ≫ f.unop ≫ u) =
        sharpCotensorRestriction f.unop Y ≫ sharpCotensorRestriction g.unop Y := by
      rw [sharpCotensorOverHomEquiv_comp_parameter, sharpCotensorOverHomEquiv_comp_parameter,
        hu, Category.id_comp]
    change sharpCotensorRestriction (g.unop ≫ f.unop) Y =
      sharpCotensorRestriction f.unop Y ≫ sharpCotensorRestriction g.unop Y
    rw [← h1, ← h2, Category.assoc]

private def sharpSliceTensorHomAdj (X : MarkedSSetOver S) :
    (sharpTensorBifunctor S).flip.obj X ⊣
      (eHomFunctor SSet.{u} (MarkedSSetOver S)).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K Y ↦ (sharpTensorHomEquiv K X Y).symm
      homEquiv_naturality_left_symm := fun {K L Y} j g ↦ by
        simp only [Equiv.symm_symm]
        exact sharpTensorHomEquiv_comp_parameter j X Y g
      homEquiv_naturality_right := fun {K Y Z} f g ↦ by
        change (sharpTensorHomEquiv K X Z).symm (f ≫ g) =
          (sharpTensorHomEquiv K X Y).symm f ≫ eHomWhiskerLeft SSet.{u} X g
        have hw : eHomWhiskerLeft SSet.{u} X g = sharpMapOverPostcomp X g :=
          sharpSliceEnrichment_whiskerLeft X g
        rw [hw]
        apply (sharpTensorHomEquiv K X Z).injective
        rw [Equiv.apply_symm_apply]
        apply Over.OverMorphism.ext
        rw [Over.comp_left, sharpTensorHomEquiv_left, sharpMapOverEquiv_comp_postcomp,
          ← sharpTensorHomEquiv_left]
        exact congrArg (fun h ↦ h.left ≫ g.left)
          (Equiv.apply_symm_apply (sharpTensorHomEquiv K X Y) f).symm }

private theorem sharpSliceTensorHomAdj_homEquiv (X Y : MarkedSSetOver S) (K : SSet.{u})
    (f : sharpTensor K X ⟶ Y) :
    ((sharpSliceTensorHomAdj S X).homEquiv K Y) f = (sharpTensorHomEquiv K X Y).symm f := by
  rw [sharpSliceTensorHomAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private def sharpSliceTensorHom :
    (sharpTensorBifunctor S).flip ⊣₂ eHomFunctor SSet.{u} (MarkedSSetOver S) :=
  ParametrizedAdjunction.mk' (sharpSliceTensorHomAdj S) fun {X Y} i {K Z} f ↦ by
    rw [sharpSliceTensorHomAdj_homEquiv, sharpSliceTensorHomAdj_homEquiv]
    apply (sharpTensorHomEquiv K X Z).injective
    rw [Equiv.apply_symm_apply]
    change ((sharpTensorBifunctor S).obj K).map i ≫ f =
      sharpTensorHomEquiv K X Z
        ((sharpTensorHomEquiv K Y Z).symm f ≫ eHomWhiskerRight SSet.{u} i Z)
    have hw : eHomWhiskerRight SSet.{u} i Z = sharpMapOverPrecomp i Z :=
      sharpSliceEnrichment_whiskerRight i Z
    rw [hw, sharpTensorHomEquiv_comp_precomp, Equiv.apply_symm_apply]

private def sharpSliceTensorCotensorAdj (K : SSet.{u}) :
    (sharpTensorBifunctor S).flip.flip.obj K ⊣ (sharpCotensorBifunctor S).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (sharpTensorCotensorAdjunction S K).homEquiv X Y
      homEquiv_naturality_left_symm := fun f g ↦
        (sharpTensorCotensorAdjunction S K).homEquiv_naturality_left_symm f g
      homEquiv_naturality_right := fun f g ↦
        (sharpTensorCotensorAdjunction S K).homEquiv_naturality_right f g }

private def sharpSliceTensorCotensorParam :
    (sharpTensorBifunctor S).flip.flip ⊣₂ sharpCotensorBifunctor S :=
  ParametrizedAdjunction.mk' (sharpSliceTensorCotensorAdj S) fun {K L} j {X Y} f ↦ by
    have heq (M : SSet.{u}) (h : sharpTensor M X ⟶ Y) :
        ((sharpSliceTensorCotensorAdj S M).homEquiv X Y) h =
          ((sharpTensorCotensorAdjunction S M).homEquiv X Y) h := by
      rw [sharpSliceTensorCotensorAdj, Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    let g := (sharpTensorHomEquiv L X Y).symm f
    have hg : sharpTensorHomEquiv L X Y g = f := Equiv.apply_symm_apply _ _
    change ((sharpSliceTensorCotensorAdj S K).homEquiv X Y)
        (((sharpTensorBifunctor S).map j).app X ≫ f) =
      ((sharpSliceTensorCotensorAdj S L).homEquiv X Y) f ≫ sharpCotensorRestriction j Y
    rw [heq K, heq L, ← hg, ← sharpTensorHomEquiv_comp_parameter,
      sharpTensorCotensorAdjunction_homEquiv, sharpTensorCotensorAdjunction_homEquiv,
      sharpCotensorOverHomEquiv_comp_parameter]

/-- The `SimplicialTensorCotensor` structure on `MarkedSSetOver S` induced by
sharp tensoring, sharp cotensoring, and `sharpSliceEnrichment S`. -/
def sharpSliceTensorCotensor :
    @SimplicialTensorCotensor.{u} (MarkedSSetOver S) _ (sharpSliceOrdinaryEnrichment S) where
  tensor := (sharpTensorBifunctor S).flip
  cotensor := sharpCotensorBifunctor S
  tensorHom := sharpSliceTensorHom S
  tensorCotensor := sharpSliceTensorCotensorParam S
  isIso_tensor X Y K := by
    have hunit : ((sharpSliceTensorHom S).adj X).unit.app K = sharpTensorUniversal K X := by
      change (sharpSliceTensorHomAdj S X).unit.app K = _
      rw [← Adjunction.homEquiv_id, sharpSliceTensorHomAdj_homEquiv]
      apply (sharpTensorHomEquiv K X (sharpTensor K X)).injective
      change sharpTensorHomEquiv K X (sharpTensor K X)
        ((sharpTensorHomEquiv K X (sharpTensor K X)).symm (𝟙 _)) = _
      rw [Equiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      rw [sharpTensorHomEquiv_left, sharpTensorUniversal_family]
      rfl
    have heq : curry ((((sharpSliceTensorHom S).adj X).unit.app K ⊗ₘ
          𝟙 (sharpMapOver (sharpTensor K X) Y : SSet.{u})) ≫
          eComp SSet.{u} X (sharpTensor K X) Y) =
        (sharpTensorMappingIso K X Y).hom := by
      apply uncurry_injective
      rw [uncurry_curry, hunit, sharpTensorMappingIso_uncurry K X Y]
      congr 1
    change IsIso (curry ((((sharpSliceTensorHom S).adj X).unit.app K ⊗ₘ
        𝟙 (sharpMapOver (sharpTensor K X) Y : SSet.{u})) ≫
        eComp SSet.{u} X (sharpTensor K X) Y))
    rw [heq]
    infer_instance
  isIso_cotensor X Y K := by
    let Z := sharpCotensorOver K Y
    let u : K ⟶ (sharpMapOver Z Y : SSet.{u}) :=
      (sharpSliceTensorHom S).homEquiv (((sharpSliceTensorCotensorParam S).adj K).counit.app Y)
    have hu_left : (sharpMapOverEquiv K Z Y u).1 = MonoidalClosed.uncurry (pullback.fst _ _) := by
      have hu1 : (sharpTensorHomEquiv K Z Y u) = (sharpTensorCotensorAdjunction S K).counit.app Y := by
        change sharpTensorHomEquiv K Z Y
          ((sharpSliceTensorHomAdj S Z).homEquiv K Y ((sharpSliceTensorCotensorAdj S K).counit.app Y)) = _
        rw [sharpSliceTensorHomAdj_homEquiv, Equiv.apply_symm_apply]
        rw [← Adjunction.homEquiv_symm_id, ← Adjunction.homEquiv_symm_id]
        rfl
      have h1 := sharpCotensorOverHomEquiv_uncurry K Z Y u
      rw [sharpTensorHomEquiv_left] at h1
      have h2 : sharpCotensorOverHomEquiv K Z Y u = 𝟙 Z := by
        rw [← sharpTensorCotensorAdjunction_homEquiv, hu1, ← Adjunction.homEquiv_symm_id]
        change ((sharpTensorCotensorAdjunction S K).homEquiv Z Y)
          (((sharpTensorCotensorAdjunction S K).homEquiv Z Y).symm (𝟙 Z)) = 𝟙 Z
        exact Equiv.apply_symm_apply _ _
      rw [h2, Over.id_left, Category.id_comp] at h1
      exact h1.symm
    let f : (sharpMapOver X Z : SSet.{u}) ⟶ (ihom K).obj (sharpMapOver X Y : SSet.{u}) :=
      curry ((β_ K (sharpMapOver X Z : SSet.{u})).hom ≫
        (sharpMapOver X Z : SSet.{u}) ◁ u ≫ eComp SSet.{u} X Z Y)
    have hf_uncurry : uncurry f = lift (snd K _) (fst K _ ≫ u) ≫ sharpMapOverComp X Z Y := by
      dsimp only [f]
      rw [uncurry_curry, ← Category.assoc]
      congr 1
    let hassoc : ∀ (T : SSet.{u}), sharpTensor (K ⊗ T) X ≅ sharpTensor K (sharpTensor T X) :=
      fun T ↦ Over.isoMk
        { hom := ⟨lift (fst (K ⊗ T) X.left.obj ≫ fst K T)
              (lift (fst (K ⊗ T) X.left.obj ≫ snd K T) (snd (K ⊗ T) X.left.obj)),
            fun ⟨_, h2⟩ ↦ ⟨trivial, ⟨trivial, h2⟩⟩⟩
          inv := ⟨lift (lift (fst K (T ⊗ X.left.obj)) (snd K (T ⊗ X.left.obj) ≫ fst T X.left.obj))
              (snd K (T ⊗ X.left.obj) ≫ snd T X.left.obj),
            fun ⟨_, ⟨_, h2⟩⟩ ↦ ⟨trivial, h2⟩⟩
          hom_inv_id := MarkedSSet.hom_ext (by
            change lift (fst (K ⊗ T) X.left.obj ≫ fst K T)
                (lift (fst (K ⊗ T) X.left.obj ≫ snd K T) (snd (K ⊗ T) X.left.obj)) ≫
              lift (lift (fst K (T ⊗ X.left.obj)) (snd K (T ⊗ X.left.obj) ≫ fst T X.left.obj))
                (snd K (T ⊗ X.left.obj) ≫ snd T X.left.obj) = 𝟙 ((K ⊗ T) ⊗ X.left.obj)
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext <;> simp
            · simp)
          inv_hom_id := MarkedSSet.hom_ext (by
            change lift (lift (fst K (T ⊗ X.left.obj)) (snd K (T ⊗ X.left.obj) ≫ fst T X.left.obj))
                (snd K (T ⊗ X.left.obj) ≫ snd T X.left.obj) ≫
              lift (fst (K ⊗ T) X.left.obj ≫ fst K T)
                (lift (fst (K ⊗ T) X.left.obj ≫ snd K T) (snd (K ⊗ T) X.left.obj)) =
              𝟙 (K ⊗ (T ⊗ X.left.obj))
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp) }
        (MarkedSSet.hom_ext (by
          rw [MarkedSSet.comp_hom, sharpTensor_obj_hom, sharpTensor_obj_hom, sharpTensor_obj_hom]
          change lift (fst (K ⊗ T) X.left.obj ≫ fst K T)
              (lift (fst (K ⊗ T) X.left.obj ≫ snd K T) (snd (K ⊗ T) X.left.obj)) ≫
            snd K (T ⊗ X.left.obj) ≫ snd T X.left.obj ≫ X.hom.hom =
            snd (K ⊗ T) X.left.obj ≫ X.hom.hom
          simp))
    have hpost (T : SSet.{u}) (a : T ⟶ (sharpMapOver X Z : SSet.{u})) :
        uncurry (a ≫ f) =
          (sharpTensorHomEquiv (K ⊗ T) X Y).symm
            ((hassoc T).hom ≫ ((sharpTensorCotensorAdjunction S K).homEquiv _ Y).symm
              (sharpTensorHomEquiv T X Z a)) := by
      apply (sharpTensorHomEquiv (K ⊗ T) X Y).injective
      rw [Equiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      rw [sharpTensorHomEquiv_left, MonoidalClosed.uncurry_natural_left, hf_uncurry,
        ← Category.assoc, comp_lift, whiskerLeft_snd, whiskerLeft_fst_assoc,
        sharpMapOverEquiv_comp_families]
      have hparam1 := sharpTensorHomEquiv_comp_parameter (snd K T) X Z a
      have hparam2 := sharpTensorHomEquiv_comp_parameter (fst K T) Z Y u
      have hp1 : (sharpMapOverEquiv (K ⊗ T) X Z (snd K T ≫ a)).1 =
          (sharp.map (snd K T) ▷ X.left) ≫ (sharpMapOverEquiv T X Z a).1 := by
        rw [← sharpTensorHomEquiv_left, hparam1, Over.comp_left, sharpTensorHomEquiv_left]
        rfl
      have hp2 : (sharpMapOverEquiv (K ⊗ T) Z Y (fst K T ≫ u)).1 =
          (sharp.map (fst K T) ▷ Z.left) ≫ (sharpMapOverEquiv K Z Y u).1 := by
        rw [← sharpTensorHomEquiv_left, hparam2, Over.comp_left, sharpTensorHomEquiv_left]
        rfl
      rw [hp1, hp2, hu_left]
      have htr : (((sharpTensorCotensorAdjunction S K).homEquiv (sharpTensor T X) Y).symm
            (sharpTensorHomEquiv T X Z a)).left =
          MonoidalClosed.uncurry ((sharpTensorHomEquiv T X Z a).left ≫ pullback.fst _ _) := by
        have h3 := sharpCotensorOverHomEquiv_uncurry K (sharpTensor T X) Y
          ((sharpCotensorOverHomEquiv K (sharpTensor T X) Y).symm (sharpTensorHomEquiv T X Z a))
        rw [Equiv.apply_symm_apply] at h3
        rw [h3]
        congr 1
        apply ((sharpTensorCotensorAdjunction S K).homEquiv (sharpTensor T X) Y).injective
        rw [Equiv.apply_symm_apply, sharpTensorCotensorAdjunction_homEquiv, Equiv.apply_symm_apply]
      rw [Over.comp_left, htr, MonoidalClosed.uncurry_natural_left, sharpTensorHomEquiv_left]
      apply MarkedSSet.hom_ext
      rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
        ← Category.assoc, ← Category.assoc]
      have hmid : (lift (fst (sharp.obj (K ⊗ T)) X.left)
            (sharp.map (snd K T) ▷ X.left ≫ (sharpMapOverEquiv T X Z a).1) ≫
            sharp.map (fst K T) ▷ Z.left).hom =
          ((hassoc T).hom.left ≫ sharp.obj K ◁ (sharpMapOverEquiv T X Z a).1).hom := by
        change lift (fst (K ⊗ T) X.left.obj)
              ((snd K T ▷ X.left.obj) ≫ (sharpMapOverEquiv T X Z a).1.hom) ≫
            (fst K T ▷ Z.left.obj) =
          (hassoc T).hom.left.hom ≫ (K ◁ (sharpMapOverEquiv T X Z a).1.hom)
        apply CartesianMonoidalCategory.hom_ext
        · simp [hassoc]
        · simp only [Category.assoc, whiskerRight_snd, lift_snd, whiskerLeft_snd, hassoc]
          rw [← Category.assoc]
          congr 1
      exact congrArg (· ≫ (MonoidalClosed.uncurry (pullback.fst ((ihom (sharp.obj K)).map Y.hom)
        (MonoidalClosed.curry (snd (sharp.obj K) (sharp.obj S))))).hom) hmid
    have hbij : ∀ T : SSet.{u}, Function.Bijective (fun a : T ⟶ (sharpMapOver X Z : SSet.{u}) ↦ a ≫ f) := by
      intro T
      let e : (T ⟶ (sharpMapOver X Z : SSet.{u})) ≃
          (T ⟶ (ihom K).obj (sharpMapOver X Y : SSet.{u})) :=
        (sharpTensorHomEquiv T X Z).trans
          (((sharpTensorCotensorAdjunction S K).homEquiv (sharpTensor T X) Y).symm.trans
            (((hassoc T).symm.homCongr (Iso.refl Y)).trans
              ((sharpTensorHomEquiv (K ⊗ T) X Y).symm.trans ((ihom.adjunction K).homEquiv T _))))
      have heq : (fun a : T ⟶ (sharpMapOver X Z : SSet.{u}) ↦ a ≫ f) = e := by
        funext a
        apply uncurry_injective
        rw [hpost T a]
        simp only [e, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
          Category.comp_id]
        exact (MonoidalClosed.uncurry_curry _).symm
      exact heq ▸ e.bijective
    obtain ⟨g, hg⟩ := (hbij ((ihom K).obj (sharpMapOver X Y : SSet.{u}))).2 (𝟙 _)
    have hgf : f ≫ g = 𝟙 _ := (hbij (sharpMapOver X Z : SSet.{u})).1
      (by
        dsimp only at hg ⊢
        rw [Category.assoc, hg, Category.comp_id, Category.id_comp])
    change IsIso f
    exact ⟨⟨g, hgf, hg⟩⟩

/-- Every object of `MarkedSSetOver S` is cofibrant in the Cartesian model structure. -/
theorem isCofibrant_markedSSetOver [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (X : MarkedSSetOver S) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  change cofibrations (initial.to X).left
  rw [cofibrations_iff]
  have hinit : IsInitial (⊥_ MarkedSSetOver S).left.obj := by
    let : MarkedSSet.forget.{u}.IsLeftAdjoint := MarkedSSet.sharpAdjunction.isLeftAdjoint
    exact (initialIsInitial.isInitialObj (Over.forget (sharp.obj S))).isInitialObj MarkedSSet.forget
  have he : (initial.to X).left.hom =
      (hinit.uniqueUpToIso initialIsInitial).hom ≫ initial.to X.left.obj :=
    hinit.hom_ext _ _
  rw [he]
  infer_instance

/-- The sharp tensor-cotensor structure on `MarkedSSetOver S` is compatible with
the Cartesian model structure (HTT Corollary 3.1.4.4). -/
theorem sharpSliceTensorCotensor_isModelCompatible [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) :
    (sharpSliceTensorCotensor S).IsModelCompatible := by
  have hiso {A B : MarkedSSetOver S} {K L : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) :
      Arrow.mk ((sharpSliceTensorCotensor S).pushoutProduct i j) ≅
        Arrow.mk (sharpTensorPushoutProduct j i).ι := by
    let Q := Functor.PushoutObjObj.ofHasPushout (sharpSliceTensorCotensor S).tensor i j
    let P := (sharpTensorPushoutProduct j i).flip
    let e := Q.isPushout.isoIsPushout _ _ P.isPushout
    have w : e.hom ≫ P.ι = Q.ι := by
      apply Q.hom_ext
      · simp [e]; rfl
      · simp [e]; rfl
    exact Arrow.isoMk e (Iso.refl _)
      (by
        change e.hom ≫ (sharpTensorPushoutProduct j i).ι = Q.ι ≫ 𝟙 _
        rw [Category.comp_id]
        exact w)
  constructor
  · intro A B K L i j hi hj
    rw [cofibration_iff] at hi ⊢
    rw [((HomotopicalAlgebra.cofibrations (MarkedSSetOver S)).arrow_mk_iso_iff (hiso i j))]
    rw [hC] at hi ⊢
    exact (cartesian_sharpTensorPushoutProduct j i hi hj).1
  · intro A B K L i j hi hj htriv
    rw [cofibration_iff, hC] at hi
    rw [((trivialCofibrations (MarkedSSetOver S)).arrow_mk_iso_iff (hiso i j))]
    rw [trivialCofibrations, hC, hW]
    obtain ⟨hc, hw⟩ := cartesian_sharpTensorPushoutProduct j i hi hj
    refine ⟨hc, hw ?_⟩
    rcases htriv with h | h
    · left
      change cartesianEquivalences S i
      rw [← hW]
      exact (weakEquivalence_iff i).1 h
    · exact Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 h).2

/-- The `EnrichedModelTensors` structure on `MarkedSSetOver S` for the Cartesian model
and the Kan–Quillen model on `SSet.{u}`. -/
def sharpSliceEnrichedModelTensors [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) :
    @EnrichedModelTensors SSet.{u} _ _ kanQuillenModelCategory
      (MarkedSSetOver S) _ _ (sharpSliceOrdinaryEnrichment S) :=
  (sharpSliceTensorCotensor S).enrichedModelTensors
    (sharpSliceTensorCotensor_isModelCompatible S hC hW)

end

end HigherToposTheory.MarkedSSet
