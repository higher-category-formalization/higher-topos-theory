module

public import HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.MonoidalModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

import all HigherToposTheory.Chapter1.EnrichedDiagramModels

/-!
# Enriched model categories

[HTT Definition A.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869)
(April 9, 2017, printed p. 851).

An `S`-enriched category with a model structure is an `S`-enriched model category if it is
tensored and cotensored over the monoidal model category `S` and its tensor product is a left
Quillen bifunctor. Tensors are unique up to a canonical isomorphism of bifunctors, so the last
condition does not depend on their choice. With cotensors present it is the pushout-product
condition `EnrichedTensors.IsModelCompatible`.

For simplicial sets with the Kan–Quillen model structure, this is the notion of simplicial
model category `IsSimplicialModelCategory` of the Book. The comparison passes between the
tensors represented by a unit map `K ⟶ Map (X, X ⊗ K)` and the bifunctors in
`SimplicialTensorCotensor`, and between Kan–Quillen trivial cofibrations and anodyne maps.

A monoidal model category is enriched over itself by its internal hom.

Mathlib composes enriched homs as `Map (X, Y) ⊗ Map (Y, Z) ⟶ Map (X, Z)`, the reverse of the
source order. The definition of a monoidal model category is symmetric under this reversal,
see `isMonoidalModelCategory_iff_reversed`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed HomotopicalAlgebra MorphismProperty Opposite

universe s v h u a

namespace HigherToposTheory

section ParametrizedAdjunctions

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {F F' : C₁ ⥤ C₂ ⥤ C₃}

/-- Right adjoints of the functors `F.obj X`, assembled to a bifunctor by taking mates in `X`. -/
def rightAdjointBifunctor (R : C₁ → C₃ ⥤ C₂) (adj : ∀ X, F.obj X ⊣ R X) : C₁ᵒᵖ ⥤ C₃ ⥤ C₂ where
  obj X := R X.unop
  map {X Y} f := conjugateEquiv (adj X.unop) (adj Y.unop) (F.map f.unop)
  map_id X := by simp
  map_comp f g := by simp

/-- The bifunctor of right adjoints is a right adjoint with a parameter. -/
def rightAdjointBifunctorAdjunction (R : C₁ → C₃ ⥤ C₂) (adj : ∀ X, F.obj X ⊣ R X) :
    F ⊣₂ rightAdjointBifunctor R adj where
  adj := adj
  unit_whiskerRight_map {X Y} f := by
    ext Z
    exact (unit_conjugateEquiv (adj Y) (adj X) (F.map f) Z).symm

/-- Two bifunctors with the same right adjoint with a parameter are canonically isomorphic. -/
def parametrizedLeftAdjointUniq {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (b : F ⊣₂ G) (b' : F' ⊣₂ G) : F ≅ F' :=
  NatIso.ofComponents (fun X ↦ (b.adj X).leftAdjointUniq (b'.adj X)) (by
    intro X Y f
    ext Z
    apply (b.adj X).homEquiv _ _ |>.injective
    have h₁ := b.homEquiv_naturality_one f (((b.adj Y).leftAdjointUniq (b'.adj Y)).hom.app Z)
    have h₂ := (b.adj X).homEquiv_naturality_right
      (((b.adj X).leftAdjointUniq (b'.adj X)).hom.app Z) ((F'.map f).app Z)
    have h₃ := NatTrans.congr_app (b'.unit_whiskerRight_map f) Z
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [ParametrizedAdjunction.homEquiv_eq, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact h₃.symm)

end ParametrizedAdjunctions

section Tensors

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

namespace EnrichedTensors

variable (T T' : EnrichedTensors V A)

theorem tensorParameterAdjunction_homEquiv (X : A) (K : V) (Y : A) :
    (T.tensorParameterAdjunction X).homEquiv K Y = T.homEquiv X K Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) K) Y

/-- The representing bijection of the tensor is natural in the object. -/
theorem homEquiv_coefficientMap_comp {X Y Z : A} {K : V} (f : X ⟶ Y) (g : T.tensor Y K ⟶ Z) :
    T.homEquiv X K Z (T.coefficientMap f K ≫ g) =
      T.homEquiv Y K Z g ≫ eHomWhiskerRight V f Z := by
  rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp,
    T.unit_coefficientMap_assoc, ← eHom_whisker_exchange, Category.assoc]

/-- The tensor bifunctor is left adjoint to the enriched hom, with the object as parameter. -/
def tensorHomAdjunction : T.tensorBifunctor ⊣₂ eHomFunctor V A :=
  .mk' T.tensorParameterAdjunction (by
    intro X Y f K Z g
    refine (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X K Z) _).trans
      (Eq.trans ?_ (congrArg (· ≫ eHomWhiskerRight V f Z)
        (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv Y K Z) g).symm))
    exact T.homEquiv_coefficientMap_comp f g)

/-- Any two choices of enriched tensors give isomorphic tensor bifunctors. -/
def tensorBifunctorUniq : T.tensorBifunctor ≅ T'.tensorBifunctor :=
  parametrizedLeftAdjointUniq T.tensorHomAdjunction T'.tensorHomAdjunction

end EnrichedTensors

namespace EnrichedCotensors

variable (R : EnrichedCotensors V A) (T : EnrichedTensors V A)

theorem tensorCotensorAdjunction_homEquiv (K : V) (X Y : A) :
    (R.tensorCotensorAdjunction T K).homEquiv X Y = R.tensorCotensorHomEquiv T K X Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- The cotensor as a bifunctor, with its action on parameters mate to that of the tensor. -/
def cotensorBifunctor : Vᵒᵖ ⥤ A ⥤ A :=
  rightAdjointBifunctor (F := T.tensorBifunctor.flip) (R.cotensorCoefficient T)
    (R.tensorCotensorAdjunction T)

/-- The flipped tensor bifunctor is left adjoint to the cotensor bifunctor. -/
def tensorCotensorBifunctorAdjunction : T.tensorBifunctor.flip ⊣₂ R.cotensorBifunctor T :=
  rightAdjointBifunctorAdjunction (F := T.tensorBifunctor.flip) _ _

end EnrichedCotensors

variable [ModelCategory V] [ModelCategory A]

theorem EnrichedTensors.isModelCompatible_iff (T : EnrichedTensors V A) :
    T.IsModelCompatible ↔ PushoutProductModelAxiom T.tensorBifunctor := by
  constructor
  · intro hT X Y K L i j P hi hj
    obtain ⟨hc, hw⟩ := hT i j P ((cofibration_iff i).1 hi) ((cofibration_iff j).1 hj)
    exact ⟨(cofibration_iff _).2 hc,
      fun h ↦ ⟨hc, hw (h.imp (weakEquivalence_iff i).1 (weakEquivalence_iff j).1)⟩⟩
  · intro hT X Y K L i j P hi hj
    obtain ⟨hc, hw⟩ := hT i j P ((cofibration_iff i).2 hi) ((cofibration_iff j).2 hj)
    exact ⟨(cofibration_iff _).1 hc,
      fun h ↦ (hw (h.imp (weakEquivalence_iff i).2 (weakEquivalence_iff j).2)).2⟩

/-- In a tensored and cotensored category the tensor preserves colimits in each variable, so it
is a left Quillen bifunctor exactly when it satisfies the pushout-product axiom. -/
theorem EnrichedTensors.isLeftQuillenBifunctor_iff (T : EnrichedTensors V A)
    (R : EnrichedCotensors V A) :
    IsLeftQuillenBifunctor T.tensorBifunctor ↔ T.IsModelCompatible := by
  rw [T.isModelCompatible_iff]
  exact ⟨fun q ↦ q.2.2, fun q ↦
    ⟨fun X ↦ (T.tensorHomAdjunction.adj X).leftAdjoint_preservesColimits,
      fun K ↦ ((R.tensorCotensorBifunctorAdjunction T).adj K).leftAdjoint_preservesColimits, q⟩⟩

end Tensors

section EnrichedModelCategories

/-- **HTT Definition A.3.1.5.** Let `S` be a monoidal model category. An `S`-enriched category with
a model structure is an `S`-enriched model category if it is tensored and cotensored over `S` and
the tensor product `A × S ⥤ A` is a left Quillen bifunctor. -/
structure IsEnrichedModelCategory (S : Type u) [Category.{v} S] [MonoidalCategory S]
    [ModelCategory S] [IsMonoidalModelCategory S] (A : Type a) [Category.{h} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] : Prop where
  /-- (1) The category is tensored over `S`. -/
  tensored : Nonempty (EnrichedTensors S A)
  /-- (1) The category is cotensored over `S`. -/
  cotensored : Nonempty (EnrichedCotensors S A)
  /-- (2) The tensor product is a left Quillen bifunctor. -/
  tensor (T : EnrichedTensors S A) : IsLeftQuillenBifunctor T.tensorBifunctor

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- The model condition can be tested on one choice of tensors, by the pushout-product axiom. -/
theorem isEnrichedModelCategory_iff_exists :
    IsEnrichedModelCategory S A ↔
      Nonempty (EnrichedCotensors S A) ∧ ∃ T : EnrichedTensors S A, T.IsModelCompatible := by
  constructor
  · rintro ⟨⟨T⟩, ⟨R⟩, hT⟩
    exact ⟨⟨R⟩, T, (T.isLeftQuillenBifunctor_iff R).1 (hT T)⟩
  · rintro ⟨⟨R⟩, T, hT⟩
    exact ⟨⟨T⟩, ⟨R⟩, fun T' ↦
      ((T.isLeftQuillenBifunctor_iff R).2 hT).of_iso (T.tensorBifunctorUniq T')⟩

/-- By the criterion of HTT A.3.1.6, the model condition can be tested on enriched homs, without
choosing tensors. -/
theorem isEnrichedModelCategory_iff_pullbackComparison :
    IsEnrichedModelCategory S A ↔
      Nonempty (EnrichedTensors S A) ∧ Nonempty (EnrichedCotensors S A) ∧
        PullbackComparisonModelAxiom (eHomFunctor S A) := by
  constructor
  · rintro ⟨⟨T⟩, ⟨R⟩, hT⟩
    exact ⟨⟨T⟩, ⟨R⟩, (enrichedModelLiftingCriteria T.tensorHomAdjunction
      (R.tensorCotensorBifunctorAdjunction T)).1.1 (hT T)⟩
  · rintro ⟨⟨T⟩, ⟨R⟩, hT⟩
    exact ⟨⟨T⟩, ⟨R⟩, fun T' ↦ (enrichedModelLiftingCriteria T'.tensorHomAdjunction
      (R.tensorCotensorBifunctorAdjunction T')).1.2 hT⟩

end EnrichedModelCategories

section Simplicial

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C]

/-- A curried morphism is invertible exactly when the maps it represents are bijective. -/
private theorem isIso_curry_iff {V : Type*} [Category* V] [MonoidalCategory V] [MonoidalClosed V]
    {K Z W : V} (g : K ⊗ Z ⟶ W) :
    IsIso (MonoidalClosed.curry g) ↔ ∀ L : V, Function.Bijective (fun f : L ⟶ Z ↦ K ◁ f ≫ g) := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun L ↦ ?_
  rw [← ((ihom.adjunction K).homEquiv L W).comp_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))
  exact (MonoidalClosed.curry_natural_left f g).symm

private theorem isIso_tensor_iff {X Y T : C} {K : SSet.{s}} (c : K ⟶ (X ⟶[SSet.{s}] T)) :
    IsIso (MonoidalClosed.curry ((c ⊗ₘ 𝟙 (T ⟶[SSet.{s}] Y)) ≫ eComp SSet.{s} X T Y)) ↔
      ∀ L : SSet.{s}, Function.Bijective (fun f : L ⟶ (T ⟶[SSet.{s}] Y) ↦
        (c ⊗ₘ f) ≫ eComp SSet.{s} X T Y) := by
  rw [isIso_curry_iff]
  refine forall_congr' fun L ↦ iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

private theorem isIso_cotensor_iff {X Y T : C} {K : SSet.{s}} (c : K ⟶ (T ⟶[SSet.{s}] Y)) :
    IsIso (MonoidalClosed.curry ((β_ K (X ⟶[SSet.{s}] T)).hom ≫
        (X ⟶[SSet.{s}] T) ◁ c ≫ eComp SSet.{s} X T Y)) ↔
      ∀ L : SSet.{s}, Function.Bijective (fun f : L ⟶ (X ⟶[SSet.{s}] T) ↦
        (f ⊗ₘ c) ≫ eComp SSet.{s} X T Y) := by
  rw [isIso_curry_iff]
  refine forall_congr' fun L ↦ ?_
  rw [← ((β_ K L).homCongr (Iso.refl (X ⟶[SSet.{s}] Y))).comp_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))
  change (β_ K L).inv ≫ (K ◁ f ≫ _) ≫ 𝟙 _ = _
  rw [Category.comp_id, BraidedCategory.braiding_naturality_right_assoc,
    Iso.inv_hom_id_assoc, tensorHom_def_assoc]

namespace SimplicialTensorCotensor

/-- Enriched tensors and cotensors over simplicial sets give the tensor and cotensor bifunctors
of a simplicially enriched category. -/
def ofEnriched (T : EnrichedTensors SSet.{s} C) (R : EnrichedCotensors SSet.{s} C) :
    SimplicialTensorCotensor (C := C) where
  tensor := T.tensorBifunctor
  cotensor := R.cotensorBifunctor T
  tensorHom := T.tensorHomAdjunction
  tensorCotensor := R.tensorCotensorBifunctorAdjunction T
  isIso_tensor X Y K := by
    have hu : (T.tensorHomAdjunction.adj X).unit.app K = T.unit X K :=
      (((T.tensorParameterAdjunction X).homEquiv_id K).symm.trans
        (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X K _) _)).trans
          ((T.homEquiv_apply X (𝟙 _)).trans
            ((congrArg (T.unit X K ≫ ·) (eHomWhiskerLeft_id SSet.{s} X _)).trans
              (Category.comp_id _)))
    rw [hu]
    exact (isIso_tensor_iff (T.unit X K)).2 (T.represents X Y K)
  isIso_cotensor X Y K := by
    have hc : T.tensorHomAdjunction.homEquiv
        (((R.tensorCotensorBifunctorAdjunction T).adj K).counit.app Y) = R.counit Y K := by
      let e := R.homEquiv Y K (op (R.cotensor Y K))
      have hε : (R.tensorCotensorAdjunction T K).counit.app Y =
          (T.homEquiv _ K Y).symm (e (𝟙 _)) :=
        ((R.tensorCotensorAdjunction T K).homEquiv_symm_id Y).symm.trans
          (DFunLike.congr_fun (congrArg Equiv.symm
            (R.tensorCotensorAdjunction_homEquiv T K _ Y)) _)
      refine (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv _ K Y) _).trans
        ((congrArg (T.homEquiv _ K Y) hε).trans (((T.homEquiv _ K Y).apply_symm_apply _).trans
          ((R.homEquiv_apply Y K (𝟙 _)).trans ?_)))
      exact (congrArg (R.counit Y K ≫ ·) (eHomWhiskerRight_id SSet.{s} _ Y)).trans
        (Category.comp_id _)
    rw [hc]
    exact (isIso_cotensor_iff (R.counit Y K)).2 (R.represents Y X K)

variable (T : SimplicialTensorCotensor (C := C))

/-- The unit maps of the tensor–hom adjunction exhibit the enriched tensors. -/
def enrichedTensors : EnrichedTensors SSet.{s} C where
  tensor X K := (T.tensor.obj X).obj K
  unit X K := (T.tensorHom.adj X).unit.app K
  represents X Y K := by exact (isIso_tensor_iff _).1 (T.isIso_tensor X Y K)

/-- The adjoints of the counit maps of the cotensor exhibit the enriched cotensors. -/
def enrichedCotensors : EnrichedCotensors SSet.{s} C where
  cotensor Y K := (T.cotensor.obj (op K)).obj Y
  counit Y K := T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Y)
  represents Y X K := by exact (isIso_cotensor_iff _).1 (T.isIso_cotensor X Y K)

/-- The enriched tensors recover the original tensor bifunctor. -/
def tensorBifunctorIso : T.enrichedTensors.tensorBifunctor ≅ T.tensor :=
  parametrizedLeftAdjointUniq T.enrichedTensors.tensorHomAdjunction T.tensorHom

/-- The model condition on simplicial tensors is the pushout-product axiom for the
Kan–Quillen model structure. -/
theorem isModelCompatible_iff_pushoutProductModelAxiom [ModelCategory C] :
    letI := kanQuillenModelCategory.{s}
    T.IsModelCompatible ↔ PushoutProductModelAxiom T.tensor := by
  let := kanQuillenModelCategory.{s}
  have hm {K L : SSet.{s}} (j : K ⟶ L) : Cofibration j ↔ Mono j :=
    SSet.modelCategoryQuillen.cofibration_iff j
  have ha {K L : SSet.{s}} (j : K ⟶ L) (hj : Mono j) :
      SSet.anodyneExtensions j ↔ WeakEquivalence j :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).trans
      ((and_iff_right hj).trans (weakEquivalence_iff j).symm)
  constructor
  · rintro ⟨hc, ht⟩
    refine .of_exists fun X Y K L i j hi hj ↦
      ⟨.ofHasPushout T.tensor i j, hc i j hi ((hm j).1 hj), fun hw ↦ ?_⟩
    exact ht i j hi ((hm j).1 hj) (hw.imp_right (ha j ((hm j).1 hj)).2)
  · intro h
    refine ⟨fun X Y K L i j hi hj ↦ (h i j _ hi ((hm j).2 hj)).1, fun X Y K L i j hi hj hw ↦ ?_⟩
    exact (h i j _ hi ((hm j).2 hj)).2 (hw.imp_right (ha j hj).1)

end SimplicialTensorCotensor

/-- **HTT Definition A.3.1.5** for simplicial sets. The enriched model categories over the
Kan–Quillen model category are the simplicial model categories. -/
theorem isEnrichedModelCategory_iff_isSimplicialModelCategory [ModelCategory C] :
    letI := kanQuillenModelCategory.{s}
    haveI := kanQuillen_isMonoidalModelCategory.{s}
    IsEnrichedModelCategory SSet.{s} C ↔ IsSimplicialModelCategory.{s} C := by
  let := kanQuillenModelCategory.{s}
  have := kanQuillen_isMonoidalModelCategory.{s}
  rw [isEnrichedModelCategory_iff_exists]
  constructor
  · rintro ⟨⟨R⟩, T, hT⟩
    exact ⟨.ofEnriched T R, (SimplicialTensorCotensor.ofEnriched T
      R).isModelCompatible_iff_pushoutProductModelAxiom.2 (T.isModelCompatible_iff.1 hT)⟩
  · rintro ⟨T, hT⟩
    exact ⟨⟨T.enrichedCotensors⟩, T.enrichedTensors, T.enrichedTensors.isModelCompatible_iff.2
      ((T.isModelCompatible_iff_pushoutProductModelAxiom.1 hT).of_iso T.tensorBifunctorIso.symm)⟩

end Simplicial

section SelfEnrichment

open scoped MonoidalClosed

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [MonoidalClosed S]

private theorem uncurry_tensorHom_comp {X Y Z K L : S} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    comp_whiskerRight, whisker_exchange_assoc]
  rfl

variable (S) in
/-- In the self-enrichment by internal homs, the tensor of `X` by `K` is `X ⊗ K`. -/
def selfEnrichedTensors : EnrichedTensors S S where
  tensor X K := X ⊗ K
  unit X K := MonoidalClosed.curry (𝟙 (X ⊗ K))
  represents X Y K L := by
    let e : (L ⟶ (ihom (X ⊗ K)).obj Y) ≃ (K ⊗ L ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
        (((α_ X K L).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv _ Y))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    refine (uncurry_tensorHom_comp _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry, id_whiskerRight, Category.id_comp]
    exact ((MonoidalClosed.uncurry_curry _).trans
      (congrArg ((α_ X K L).inv ≫ ·) (Category.comp_id _))).symm

/-- Right adjoints to the functors `- ⊗ K` give the cotensors of the self-enrichment. -/
def selfEnrichedCotensors (h : ∀ K : S, (tensorRight K).IsLeftAdjoint) : EnrichedCotensors S S where
  cotensor Y K := (tensorRight K).rightAdjoint.obj Y
  counit Y K := MonoidalClosed.curry ((Adjunction.ofIsLeftAdjoint (tensorRight K)).counit.app Y)
  represents Y X K L := by
    let r := Adjunction.ofIsLeftAdjoint (tensorRight K)
    let e : (L ⟶ (ihom X).obj ((tensorRight K).rightAdjoint.obj Y)) ≃
        (L ⊗ K ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction X).homEquiv L _).symm.trans ((r.homEquiv _ Y).symm.trans
        (((α_ X L K).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv _ Y)))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    refine (uncurry_tensorHom_comp _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry]
    refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _).symm
    refine congrArg ((α_ X L K).inv ≫ ·) ?_
    exact ((Category.comp_id _).trans (r.homEquiv_counit ..)).symm

variable (S) in
/-- The tensor bifunctor of the self-enrichment is the tensor product. -/
def selfEnrichedTensorsIso : (selfEnrichedTensors S).tensorBifunctor ≅ curriedTensor S :=
  parametrizedLeftAdjointUniq (selfEnrichedTensors S).tensorHomAdjunction
    (.mk' (fun X ↦ (ihom.adjunction X).ofNatIsoRight
      (NatIso.ofComponents (fun Y ↦ Iso.refl _) (by
        intro Y Z f
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (enrichedOrdinaryCategorySelf_eHomWhiskerLeft S X f).symm))) (by
      intro X Y f K Z g
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoRight_apply]
      refine (Category.comp_id _).trans (Eq.trans ?_
        (congrArg (· ≫ eHomWhiskerRight S f Z) (Category.comp_id _).symm))
      rw [enrichedOrdinaryCategorySelf_eHomWhiskerRight]
      exact (MonoidalClosed.curry_pre_app f g).symm))

/-- A monoidal model category, enriched over itself by its internal hom, is an enriched
model category. -/
theorem isEnrichedModelCategory_self [ModelCategory S] [hS : IsMonoidalModelCategory S] :
    IsEnrichedModelCategory S S where
  tensored := ⟨selfEnrichedTensors S⟩
  cotensored := ⟨selfEnrichedCotensors hS.tensorRight_isLeftAdjoint⟩
  tensor T := hS.tensor.of_iso
    ((selfEnrichedTensorsIso S).symm ≪≫ (selfEnrichedTensors S).tensorBifunctorUniq T)

end SelfEnrichment

end HigherToposTheory
