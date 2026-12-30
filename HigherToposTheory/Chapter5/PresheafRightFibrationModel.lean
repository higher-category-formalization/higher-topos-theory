module

public import HigherToposTheory.Chapter5.ProjectivePresheafSimplicialModel
public import HigherToposTheory.Chapter2.ContravariantSimplicialModel
public import HigherToposTheory.Chapter2.ContravariantFibrantObjects
public import HigherToposTheory.Chapter2.StraighteningQuillenEquivalence
public import HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import all HigherToposTheory.Chapter2.CovariantSimplicialModel

/-!
# The right fibration model `P'(S)` of presheaves

[HTT Proposition 5.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=334)
(April 9, 2017, printed p. 316) compares `P''(φ)`, the coherent nerve of the
fibrant-cofibrant simplicial presheaves, with `P'(S)`, the coherent nerve of the
right fibrations over `S`. This module supplies the map `g`.

* The contravariant model structure on `Over S` (HTT §2.1.4) is a simplicial
  model category for the actual slice enrichment, tensor and cotensor
  (`isSimplicialModelCategory_contravariant`).
* Its fibrant-cofibrant objects are exactly the right fibrations over `S`
  (`bifibrant_iff_isRightFibration`, HTT Corollary 2.2.3.12).
* The simplicial unstraightening functor `Un_φ` (HTT Remark 2.2.2.12) is the right
  adjoint of a Quillen equivalence when `φ` is an equivalence of simplicial
  categories (HTT Theorem 2.2.1.2), so HTT Corollary A.3.1.12 makes the induced map
  `g : P''(φ) ⟶ P'(S)` of coherent nerves a categorical equivalence
  (`presheafToRightFibrationNerveMap_isCategoricalEquivalence`).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial SimplicialUnstraightening

universe u

namespace HigherToposTheory.PresheafModels

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) kanModelSSetRF : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

/-! ### The slice as an enriched ordinary category -/

section SliceEnrichment

variable (S : SSet.{u})

private theorem sliceEnrichedUnitHomEquiv_app {A B : Over S} (f : A ⟶ B) (d : SimplexCategoryᵒᵖ) :
    (((sliceEnrichedUnitHomEquiv A B f).app d PUnit.unit).val) = fst _ _ ≫ f.left := rfl

/-- `EnrichedOrdinaryCategory` structure extending `sliceSimplicialEnrichment S`. -/
@[expose, instance_reducible]
def sliceEnrichedOrdinaryCategory : EnrichedOrdinaryCategory SSet.{u} (Over S) where
  toEnrichedCategory := sliceSimplicialEnrichment S
  homEquiv := @sliceEnrichedUnitHomEquiv S
  homEquiv_id A := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply Subtype.ext
    rw [sliceEnrichedUnitHomEquiv_app]
    rfl
  homEquiv_comp {A B C} a b := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply Subtype.ext
    rw [sliceEnrichedUnitHomEquiv_app]
    change fst _ _ ≫ (a ≫ b).left =
      lift ((((sliceEnrichedUnitHomEquiv A B a).app d PUnit.unit).val)) (snd _ _) ≫
        (((sliceEnrichedUnitHomEquiv B C b).app d PUnit.unit).val)
    rw [sliceEnrichedUnitHomEquiv_app, sliceEnrichedUnitHomEquiv_app, Over.comp_left]
    rw [CartesianMonoidalCategory.lift_fst_assoc, Category.assoc]

end SliceEnrichment

/-! ### Tensors and cotensors of the slice -/

section SliceTensor

variable (S : SSet.{u})

attribute [local instance] sliceEnrichedOrdinaryCategory

/-- The actual slice tensor `A ⊗ K`, as a functor of two variables. -/
@[expose] def sliceTensor : Over S ⥤ SSet.{u} ⥤ Over S where
  obj A :=
    { obj := fun K ↦ (sliceSimplicialTensor S K).obj A
      map := fun g ↦ sliceSimplicialTensorMap (𝟙 A) g
      map_id := fun K ↦ by
        apply Over.OverMorphism.ext
        exact id_tensorHom_id _ _
      map_comp := fun f g ↦ by
        rw [sliceSimplicialTensorMap_comp, Category.comp_id] }
  map f :=
    { app := fun K ↦ (sliceSimplicialTensor S K).map f
      naturality := fun K L g ↦ by
        apply Over.OverMorphism.ext
        change (𝟙 _ ⊗ₘ g) ≫ (f.left ▷ L) = (f.left ▷ K) ≫ (𝟙 _ ⊗ₘ g)
        rw [id_tensorHom, id_tensorHom, whisker_exchange] }
  map_id A := by
    ext K : 2
    exact (sliceSimplicialTensor S K).map_id A
  map_comp f g := by
    ext K : 2
    exact (sliceSimplicialTensor S K).map_comp f g

theorem sliceTensor_map_app {A B : Over S} (f : A ⟶ B) (K : SSet.{u}) :
    ((sliceTensor S).map f).app K = sliceSimplicialTensorMap f (𝟙 K) := by
  apply Over.OverMorphism.ext
  exact (tensorHom_id f.left K).symm

theorem sliceTensor_obj_map (A : Over S) {K L : SSet.{u}} (g : K ⟶ L) :
    ((sliceTensor S).obj A).map g = sliceSimplicialTensorMap (𝟙 A) g := rfl

/-- The tensor with a fixed simplicial set is left adjoint to the actual slice cotensor. -/
def sliceTensorCotensorAdj (K : SSet.{u}) :
    (sliceTensor S).flip.obj K ⊣ sliceSimplicialCotensor S K :=
  sliceSimplicialTensorCotensorAdjunction S K

/-- The actual slice cotensor `K ⋔ B`, functorial in `K` through the conjugate of
the tensor maps. -/
@[expose] def sliceCotensor : SSet.{u}ᵒᵖ ⥤ Over S ⥤ Over S where
  obj K := sliceSimplicialCotensor S K.unop
  map {K L} g := conjugateEquiv (sliceTensorCotensorAdj S K.unop) (sliceTensorCotensorAdj S L.unop)
    ((sliceTensor S).flip.map g.unop)
  map_id K := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    exact conjugateEquiv_id _
  map_comp {K L M} g h := by
    rw [conjugateEquiv_comp, ← CategoryTheory.Functor.map_comp]
    rfl

/-- Parametrized tensor–cotensor adjunction for `Over S`. -/
def sliceTensorCotensor : (sliceTensor S).flip ⊣₂ sliceCotensor S :=
  ParametrizedAdjunction.mk' (sliceTensorCotensorAdj S) fun {K₁ K₂} g {A B} m ↦ by
    let a₁ := sliceTensorCotensorAdj S K₁
    let a₂ := sliceTensorCotensorAdj S K₂
    let α := (sliceTensor S).flip.map g
    let c := conjugateEquiv a₂ a₁ α
    have hc : (sliceSimplicialCotensor S K₂).map m ≫ c.app B =
        c.app _ ≫ (sliceSimplicialCotensor S K₁).map m := c.naturality m
    have hu : a₂.unit.app A ≫ c.app _ =
        a₁.unit.app A ≫ (sliceSimplicialCotensor S K₁).map (α.app A) :=
      unit_conjugateEquiv a₂ a₁ α A
    show a₁.homEquiv A B (α.app A ≫ m) = a₂.homEquiv A B m ≫ c.app B
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc, hc, ← Category.assoc, hu,
      CategoryTheory.Functor.map_comp, Category.assoc]

/-- The tensor–hom adjunction at a fixed slice object. -/
def sliceTensorHomAdj (A : Over S) :
    (sliceTensor S).obj A ⊣ (eHomFunctor SSet.{u} (Over S)).obj (op A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K B ↦ (sliceSimplicialMappingHomEquiv A B K).symm
      homEquiv_naturality_left_symm := fun {K₁ K₂} B g m ↦
        sliceSimplicialMappingHomEquiv_comp_parameter A B g m
      homEquiv_naturality_right := fun {K B₁ B₂} m h ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        apply Subtype.ext
        erw [sliceSimplicialMappingHomEquiv_symm_app]
        change _ = lift (((sliceSimplicialMappingHomEquiv A B₁ K).symm m).app d z).val (snd _ _) ≫
          (((sliceEnrichedUnitHomEquiv B₁ B₂ h).app d PUnit.unit).val)
        erw [sliceSimplicialMappingHomEquiv_symm_app, sliceEnrichedUnitHomEquiv_app,
          CartesianMonoidalCategory.lift_fst_assoc, Over.comp_left, Category.assoc] }

theorem sliceTensorHomAdj_homEquiv (A B : Over S) (K : SSet.{u}) :
    (sliceTensorHomAdj S A).homEquiv K B = (sliceSimplicialMappingHomEquiv A B K).symm := by
  unfold sliceTensorHomAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- Parametrized tensor–hom adjunction for `Over S`. -/
def sliceTensorHom : sliceTensor S ⊣₂ eHomFunctor SSet.{u} (Over S) :=
  ParametrizedAdjunction.mk' (sliceTensorHomAdj S) fun {A₁ A₂} f {K B} m ↦ by
    rw [sliceTensorHomAdj_homEquiv, sliceTensorHomAdj_homEquiv]
    show (sliceSimplicialMappingHomEquiv A₁ B K).symm (((sliceTensor S).map f).app K ≫ m) =
      (sliceSimplicialMappingHomEquiv A₂ B K).symm m ≫ eHomWhiskerRight SSet.{u} f B
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    apply Subtype.ext
    refine (sliceSimplicialMappingHomEquiv_symm_app A₁ B _ z).trans ?_
    refine Eq.trans ?_ (congrArg (fun t ↦ lift (fst _ _ ≫ f.left) (snd _ _) ≫ t)
      (sliceSimplicialMappingHomEquiv_symm_app A₂ B m z).symm)
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; rintro ⟨a, σ⟩
    rfl

private theorem sliceTensorHom_unit (A : Over S) (K : SSet.{u}) :
    ((sliceTensorHom S).adj A).unit.app K = sliceSimplicialTensorEnrichedUnit A K := by
  change (sliceTensorHomAdj S A).unit.app K = _
  rw [← Adjunction.homEquiv_id, sliceTensorHomAdj_homEquiv]
  rfl

private theorem sliceTensorHom_homEquiv_counit (B : Over S) (K : SSet.{u}) :
    (sliceTensorHom S).homEquiv (((sliceTensorCotensor S).adj K).counit.app B) =
      sliceSimplicialCotensorEnrichedCounit B K := by
  change (sliceTensorHomAdj S _).homEquiv K B
    ((sliceSimplicialTensorCotensorAdjunction S K).counit.app B) = _
  rw [sliceTensorHomAdj_homEquiv]
  rfl

private theorem sliceProductAdjunction_homEquiv {L X : SSet.{u}} (K : SSet.{u}) (g : L ⊗ K ⟶ X) :
    (sliceSimplicialProductAdjunction K).homEquiv L X g =
      MonoidalClosed.curry ((β_ K L).hom ≫ g) := by
  rw [Adjunction.homEquiv_unit]
  change ((ihom.adjunction K).unit.app L ≫ (ihom K).map ((β_ K L).hom)) ≫ (ihom K).map g = _
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact ((ihom.adjunction K).homEquiv_unit L X ((β_ K L).hom ≫ g)).symm

/-- The actual simplicial tensors and cotensors of `Over S`. -/
def sliceTensorCotensorData : SimplicialTensorCotensor.{u} (C := Over S) where
  tensor := sliceTensor S
  cotensor := sliceCotensor S
  tensorHom := sliceTensorHom S
  tensorCotensor := sliceTensorCotensor S
  isIso_tensor A B K := by
    have h : MonoidalClosed.curry ((((sliceTensorHom S).adj A).unit.app K ⊗ₘ
        𝟙 (((sliceTensor S).obj A).obj K ⟶[SSet.{u}] B)) ≫
          eComp SSet.{u} A (((sliceTensor S).obj A).obj K) B) =
        (sliceSimplicialTensorEnrichedHomIso A B K).hom := by
      rw [sliceSimplicialTensorEnrichedHomIso_hom_eq, sliceTensorHom_unit]
      rfl
    rw [h]
    infer_instance
  isIso_cotensor A B K := by
    have h : MonoidalClosed.curry ((β_ K (A ⟶[SSet.{u}] ((sliceCotensor S).obj (op K)).obj B)).hom ≫
        (A ⟶[SSet.{u}] ((sliceCotensor S).obj (op K)).obj B) ◁
          (sliceTensorHom S).homEquiv (((sliceTensorCotensor S).adj K).counit.app B) ≫
        eComp SSet.{u} A (((sliceCotensor S).obj (op K)).obj B) B) =
        (sliceSimplicialCotensorEnrichedHomIso A B K).hom := by
      rw [sliceSimplicialCotensorEnrichedHomIso_hom_eq, sliceTensorHom_homEquiv_counit,
        sliceProductAdjunction_homEquiv, id_tensorHom]
      rfl
    rw [h]
    infer_instance

end SliceTensor

/-! ### The contravariant model structure is simplicial -/

section ContravariantSimplicial

variable (S : SSet.{u})

attribute [local instance] sliceEnrichedOrdinaryCategory

/-- The contravariant model structure on `Over S` (HTT §2.1.4), chosen together
with its simplicial structure (the dual of HTT Proposition 2.1.4.8). -/
@[instance_reducible]
def contravariantModelCategory : ModelCategory (Over S) :=
  (exists_contravariantSimplicialModelCategory S).choose

theorem contravariantModelCategory_cofibrations :
    letI := contravariantModelCategory S
    cofibrations (Over S) = contravariantCofibrations S :=
  (exists_contravariantSimplicialModelCategory S).choose_spec.1

theorem contravariantModelCategory_weakEquivalences :
    letI := contravariantModelCategory S
    weakEquivalences (Over S) = contravariantHEquivalences S :=
  (exists_contravariantSimplicialModelCategory S).choose_spec.2.1

theorem contravariantModelCategory_fibrations :
    letI := contravariantModelCategory S
    fibrations (Over S) = contravariantHFibrations S :=
  (exists_contravariantSimplicialModelCategory S).choose_spec.2.2.1

private theorem contravariantModelCategory_pushoutProduct :
    letI := contravariantModelCategory S
    ∀ ⦃A B : Over S⦄ ⦃K L : SSet.{u}⦄ (f : A ⟶ B) (g : K ⟶ L),
      cofibrations (Over S) f → Mono g →
        cofibrations (Over S) (sliceSimplicialPushoutProduct f g) ∧
        ((trivialCofibrations (Over S) f ∨ SSet.anodyneExtensions g) →
          trivialCofibrations (Over S) (sliceSimplicialPushoutProduct f g)) :=
  (exists_contravariantSimplicialModelCategory S).choose_spec.2.2.2.2.2.2.2

/-- The literal slice pushout-product as a pushout of the tensor bifunctor. -/
def slicePushoutObjObj {A B : Over S} {K L : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) :
    (sliceTensor S).PushoutObjObj i j where
  pt := sliceSimplicialPushoutProductSource i j
  inl := sliceSimplicialPushoutProductInl i j
  inr := sliceSimplicialPushoutProductInr i j
  isPushout := by
    rw [sliceTensor_map_app]
    exact isPushout_sliceSimplicialPushoutProduct i j
  ι := sliceSimplicialPushoutProduct i j
  inl_ι := by
    apply Over.OverMorphism.ext
    change (sliceTensorPushoutSquare i j).inl ≫ (sliceTensorPushoutSquare i j).ι = 𝟙 B.left ⊗ₘ j
    rw [Functor.PushoutObjObj.inl_ι, id_tensorHom]
    rfl
  inr_ι := by
    apply Over.OverMorphism.ext
    change (sliceTensorPushoutSquare i j).inr ≫ (sliceTensorPushoutSquare i j).ι = i.left ▷ L
    rw [Functor.PushoutObjObj.inr_ι]
    rfl

private theorem pushoutProduct_arrowIso {A B : Over S} {K L : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) :
    Nonempty (Arrow.mk (Functor.PushoutObjObj.ofHasPushout (sliceTensor S) i j).ι ≅
      Arrow.mk (sliceSimplicialPushoutProduct i j)) := by
  let P := slicePushoutObjObj S i j
  let Q := Functor.PushoutObjObj.ofHasPushout (sliceTensor S) i j
  let e := Q.isPushout.isoIsPushout _ _ P.isPushout
  have w : e.hom ≫ P.ι = Q.ι := by
    apply Q.hom_ext <;> simp [e]
  exact ⟨Arrow.isoMk e (Iso.refl _)
    (by change e.hom ≫ P.ι = Q.ι ≫ 𝟙 _; rw [Category.comp_id]; exact w)⟩

/-- The contravariant model structure is compatible with the actual slice tensors
and cotensors. -/
theorem sliceTensorCotensor_isModelCompatible :
    letI := contravariantModelCategory S
    (sliceTensorCotensorData S).IsModelCompatible := by
  let := contravariantModelCategory S
  have hpp := contravariantModelCategory_pushoutProduct S
  refine ⟨fun A B K L i j hi hj ↦ ?_, fun A B K L i j hi hj ht ↦ ?_⟩
  · obtain ⟨e⟩ := pushoutProduct_arrowIso S i j
    exact (cofibration_iff _).2 (((cofibrations (Over S)).arrow_mk_iso_iff e).2
      (hpp i j ((cofibration_iff i).1 hi) hj).1)
  · obtain ⟨e⟩ := pushoutProduct_arrowIso S i j
    refine ((trivialCofibrations (Over S)).arrow_mk_iso_iff e).2
      ((hpp i j ((cofibration_iff i).1 hi) hj).2 ?_)
    rcases ht with hw | ha
    · exact Or.inl ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hw⟩
    · exact Or.inr ha

/-- **Dual of HTT Proposition 2.1.4.8.** The contravariant model structure on
`Over S` is a simplicial model category for the actual slice enrichment. -/
theorem isSimplicialModelCategory_contravariant :
    letI := contravariantModelCategory S
    IsSimplicialModelCategory.{u} (Over S) :=
  letI := contravariantModelCategory S
  ⟨sliceTensorCotensorData S, sliceTensorCotensor_isModelCompatible S⟩

end ContravariantSimplicial

/-! ### Fibrant-cofibrant objects are the right fibrations -/

section BifibrantRightFibrations

variable (S : SSet.{u})

/-- Every object of the contravariant model structure is cofibrant. -/
theorem contravariant_isCofibrant (X : Over S) :
    letI := contravariantModelCategory S
    IsCofibrant X := by
  let := contravariantModelCategory S
  rw [isCofibrant_iff, cofibration_iff, contravariantModelCategory_cofibrations,
    contravariantCofibrations_iff]
  exact (initialIsInitial.isInitialObj (Over.forget S)).mono_from _

/-- **HTT Corollary 2.2.3.12, bifibrant form.** An object of `Over S` is
fibrant-cofibrant for the contravariant model structure exactly when its
structure map is a right fibration. -/
theorem bifibrant_iff_isRightFibration (X : Over S) :
    letI := contravariantModelCategory S
    bifibrantObjects (Over S) X ↔ IsRightFibration X.hom := by
  let := contravariantModelCategory S
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨contravariant_isCofibrant S X, ?_⟩⟩
  · exact (isFibrant_iff_isRightFibration (contravariantModelCategory_fibrations S) X).1 h.2
  · exact (isFibrant_iff_isRightFibration (contravariantModelCategory_fibrations S) X).2 h

/-- The fibrant-cofibrant objects of `Over S` are literally the objects of
`RightFibrationSlice S`, the full subcategory of right fibrations over `S`
underlying `P'_Δ(S)` in HTT §5.1.1. -/
theorem bifibrantObjects_eq_rightFibrations :
    letI := contravariantModelCategory S
    bifibrantObjects (Over S) = fun X : Over S ↦ LeanFormalizations.Quasicategories.rightFibrations X.hom := by
  funext X
  apply propext
  exact (bifibrant_iff_isRightFibration S X).trans
    (isRightFibration_iff_rightFibrations X.hom)

end BifibrantRightFibrations

/-! ### The simplicial unstraightening functor and the map `g` -/

section Unstraightening

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

attribute [local instance] sliceEnrichedOrdinaryCategory simplicialPresheafEnrichedOrdinaryCategory

/-- The ordinary functor underlying the simplicial unstraightening functor
(HTT Remark 2.2.2.12) is the unstraightening functor `Un_φ`. -/
def unstraighteningEnrichedUnderlyingIso :
    enrichedUnderlying (coherentUnstraighteningEnrichedFunctor φ) ≅ coherentUnstraighteningFunctor φ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {F G} a ↦ by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (sliceEnrichedUnitHomEquiv _ _).symm
      (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G a ≫
        (coherentUnstraighteningEnrichedFunctor φ).map F G) = _
    rw [coherentUnstraighteningEnrichedFunctor_unitHom]
    exact Equiv.symm_apply_apply _ _)

/-- Straightening is left adjoint to the ordinary functor underlying the simplicial
unstraightening functor. -/
def straighteningEnrichedAdjunction :
    coherentStraighteningFunctor φ ⊣
      enrichedUnderlying (coherentUnstraighteningEnrichedFunctor φ) :=
  (coherentStraighteningAdjunction φ).ofNatIsoRight (unstraighteningEnrichedUnderlyingIso φ).symm

/-- **HTT Theorem 2.2.1.2 for the simplicial right adjoint.** Straightening and the
simplicial unstraightening functor form a Quillen adjunction between the
contravariant and projective model structures. -/
theorem isQuillenAdjunction_straighteningEnriched :
    letI := contravariantModelCategory S
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    IsQuillenAdjunction (straighteningEnrichedAdjunction φ) := by
  let := contravariantModelCategory S
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  have hCB : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B :=
    projectiveModelCategory_cofibrations B
  have hWB : weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B :=
    projectiveModelCategory_weakEquivalences B
  have hFB : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B :=
    projectiveModelCategory_fibrations B
  let q := isQuillenAdjunction_coherentStraightening φ (contravariantModelCategory_cofibrations S)
    (contravariantModelCategory_weakEquivalences S) hCB hWB hFB
  exact ⟨q.map_cofibration, q.map_trivialCofibration⟩

/-- If `φ` is an equivalence of simplicial categories, the simplicial straightening
adjunction satisfies the Quillen equivalence criterion (HTT Theorem 2.2.1.2). -/
theorem straighteningEnriched_weakEquivalenceCriterion
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    letI := contravariantModelCategory S
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    (isQuillenAdjunction_straighteningEnriched φ).WeakEquivalenceCriterion := by
  let := contravariantModelCategory S
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  have hCB : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B :=
    projectiveModelCategory_cofibrations B
  have hWB : weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B :=
    projectiveModelCategory_weakEquivalences B
  have hFB : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B :=
    projectiveModelCategory_fibrations B
  let q := isQuillenAdjunction_coherentStraightening φ (contravariantModelCategory_cofibrations S)
    (contravariantModelCategory_weakEquivalences S) hCB hWB hFB
  exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight q
    (isQuillenAdjunction_straighteningEnriched φ) (unstraighteningEnrichedUnderlyingIso φ).symm).1
    (coherentStraightening_weakEquivalenceCriterion φ hφ (contravariantModelCategory_cofibrations S)
      (contravariantModelCategory_weakEquivalences S) hCB hWB hFB)

/-- The map `g : P''(φ) ⟶ P'(S)` of HTT Proposition 5.1.1.1: the coherent nerve of
the simplicial unstraightening functor restricted to fibrant-cofibrant objects. Its
target is the coherent nerve of the fibrant-cofibrant objects of `Over S`, which are
exactly the right fibrations over `S` (`bifibrantObjects_eq_rightFibrations`), with
the actual slice mapping simplicial sets. -/
def presheafToRightFibrationNerveMap :
    letI := contravariantModelCategory S
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    simplicialNerveFunctor.obj
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram B)) ⟶
      simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (Over S)) :=
  letI := contravariantModelCategory S
  letI := SimplicialPresheafDiagram.projectiveModelCategory B
  bifibrantRightNerveMap (isQuillenAdjunction_straighteningEnriched φ) (contravariant_isCofibrant S)

/-- **HTT Proposition 5.1.1.1, the map `g`.** If `φ : C[S] ⟶ B` is an equivalence of
simplicial categories, then `g : P''(φ) ⟶ P'(S)` is a categorical equivalence. -/
theorem presheafToRightFibrationNerveMap_isCategoricalEquivalence
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) := by
  let := contravariantModelCategory S
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  exact bifibrantRightNerveMap_isCategoricalEquivalence _ _ (isSimplicialModelCategory_contravariant S)
    (isSimplicialModelCategory_simplicialPresheafDiagram B)
    (straighteningEnriched_weakEquivalenceCriterion φ hφ)

end Unstraightening

end

end HigherToposTheory.PresheafModels
