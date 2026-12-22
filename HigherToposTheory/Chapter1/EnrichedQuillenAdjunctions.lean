module

public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
public import HigherToposTheory.Chapter1.SimplicialTensorMate

/-!
# Tensors, cotensors and Quillen adjunctions of enriched model categories

[HTT Remark A.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869),
[Remark A.3.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=872) and
[Remark A.3.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873), printed pp. 851–855,
for the enriched model categories of Definition A.3.1.5.

* The cotensor form (2'') of the model condition. The action of the cotensor on parameters is
  determined by the evaluation maps `K ⟶ Map (Y ^ K, Y)`, so the condition does not refer to
  tensors.
* For a simplicial model category, the bijection between the components of `Map (X, Y)` and
  the morphisms in the homotopy category. It is described by the vertices of the enriched
  category and is natural in both variables, without a choice of tensors.
* For a right adjoint `G` which is an enriched functor, the comparison map
  `F (S ⊗ X) ⟶ S ⊗ F X`. This is the direction recorded in
  [Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty Opposite

universe s v h u a v' u'

namespace HigherToposTheory

section Units

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def, Category.assoc,
    unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]

theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc]

namespace EnrichedTensors

variable (T : EnrichedTensors V A)

theorem homEquiv_id (X : A) (K : V) : T.homEquiv X K _ (𝟙 _) = T.unit X K := by
  rw [T.homEquiv_apply, eHomWhiskerLeft_id, Category.comp_id]

/-- The tensor with the unit object is the original object. -/
def tensorUnitObjIso (X : A) : T.tensor X (𝟙_ V) ≅ X where
  hom := (T.homEquiv X (𝟙_ V) X).symm (eId V X)
  inv := (eHomEquiv V).symm (T.unit X (𝟙_ V))
  hom_inv_id := by
    apply (T.homEquiv X (𝟙_ V) _).injective
    refine (T.homEquiv_naturality X (𝟙_ V) _ _ _ _).trans ?_
    rw [Equiv.apply_symm_apply, homEquiv_id, ← eHomEquiv_id]
    refine (eHomEquiv_comp_eHomWhiskerLeft (V := V) (𝟙 X) _).symm.trans ?_
    rw [Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply, ← T.homEquiv_apply,
      Equiv.apply_symm_apply, eHomEquiv_id]

theorem homEquiv_tensorUnitObjIso {X Y : A} (f : X ⟶ Y) :
    T.homEquiv X (𝟙_ V) Y ((T.tensorUnitObjIso X).hom ≫ f) = eHomEquiv V f := by
  refine (T.homEquiv_naturality X (𝟙_ V) _ _ _ _).trans ?_
  change T.homEquiv X (𝟙_ V) X ((T.homEquiv X (𝟙_ V) X).symm (eId V X)) ≫
    eHomWhiskerLeft V X f = _
  rw [Equiv.apply_symm_apply, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp]

/-- The tensor with the unit object is the identity functor. -/
def tensorUnitIso : T.tensorBifunctor.flip.obj (𝟙_ V) ≅ 𝟭 A :=
  NatIso.ofComponents (fun X ↦ T.tensorUnitObjIso X) (by
    intro X Y f
    apply (T.homEquiv X (𝟙_ V) _).injective
    refine (T.homEquiv_coefficientMap_comp f _).trans ?_
    refine Eq.trans ?_ (T.homEquiv_tensorUnitObjIso f).symm
    have h := T.homEquiv_tensorUnitObjIso (𝟙 Y)
    rw [Category.comp_id] at h
    refine (congrArg (· ≫ eHomWhiskerRight V f Y) h).trans ?_
    rw [← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id])

end EnrichedTensors

namespace EnrichedCotensors

variable (R : EnrichedCotensors V A) (T : EnrichedTensors V A)

theorem homEquiv_id (Y : A) (K : V) : R.homEquiv Y K _ (𝟙 _) = R.counit Y K := by
  rw [R.homEquiv_apply, unop_id, eHomWhiskerRight_id, Category.comp_id]

/-- The action of `K ⟶ L` on cotensors, `Y ^ L ⟶ Y ^ K`, is compatible with the evaluation maps.
By the universal property of `Y ^ K` this determines it, so it does not depend on tensors. -/
theorem counit_cotensorBifunctor_map {K L : V} (k : K ⟶ L) (Y : A) :
    R.counit Y K ≫ eHomWhiskerRight V (((R.cotensorBifunctor T).map k.op).app Y) Y =
      k ≫ R.counit Y L := by
  let g : T.tensor (R.cotensor Y L) L ⟶ Y := (R.tensorCotensorHomEquiv T L _ Y).symm (𝟙 _)
  have hg : T.homEquiv _ L Y g = R.counit Y L :=
    ((T.homEquiv _ L Y).apply_symm_apply _).trans (R.homEquiv_id Y L)
  have hk : R.tensorCotensorHomEquiv T K _ Y ((T.tensorParameter (R.cotensor Y L)).map k ≫ g) =
      ((R.cotensorBifunctor T).map k.op).app Y := by
    have hn := (R.tensorCotensorBifunctorAdjunction T).homEquiv_naturality_one k g
    have e (K : V) (X : A) (f : T.tensor X K ⟶ Y) :
        ((R.tensorCotensorBifunctorAdjunction T).adj K).homEquiv X Y f =
          R.tensorCotensorHomEquiv T K X Y f :=
      DFunLike.congr_fun (R.tensorCotensorAdjunction_homEquiv T K X Y) f
    refine (e K _ _).symm.trans (hn.trans ?_)
    refine (congrArg (· ≫ _) (e L _ g)).trans ?_
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans (Category.id_comp _)
  rw [← hk]
  refine (R.homEquiv_apply Y K (X := op (R.cotensor Y L))
    (R.tensorCotensorHomEquiv T K _ Y ((T.tensorParameter _).map k ≫ g)).op).symm.trans ?_
  refine ((R.homEquiv Y K _).apply_symm_apply _).trans ?_
  refine (T.homEquiv_apply _ _).trans ?_
  refine (congrArg (T.unit _ K ≫ ·) (eHomWhiskerLeft_comp V _ _ _)).trans ?_
  refine (T.unit_tensorParameter_map_assoc _ k _).trans ?_
  exact congrArg (k ≫ ·) ((T.homEquiv_apply _ g).symm.trans hg)

/-- Two choices of tensors give the same action of the cotensors on parameters. -/
theorem cotensorBifunctor_map_app_eq (T' : EnrichedTensors V A) {K L : V} (k : K ⟶ L) (Y : A) :
    ((R.cotensorBifunctor T).map k.op).app Y = ((R.cotensorBifunctor T').map k.op).app Y := by
  apply Quiver.Hom.op_inj
  apply (R.homEquiv Y K _).injective
  exact (R.homEquiv_apply Y K _).trans ((R.counit_cotensorBifunctor_map T k Y).trans
    ((R.counit_cotensorBifunctor_map T' k Y).symm.trans (R.homEquiv_apply Y K _).symm))

end EnrichedCotensors

end Units

section ModelConditions

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- Condition (2'') of **HTT Remark A.3.1.6**, in the form most convenient to use: in an enriched
model category every choice of cotensors satisfies the pullback axiom. -/
theorem IsEnrichedModelCategory.cotensor_pullbackComparison (hA : IsEnrichedModelCategory S A)
    (T : EnrichedTensors S A) (R : EnrichedCotensors S A) :
    PullbackComparisonModelAxiom (R.cotensorBifunctor T) :=
  (enrichedModelLiftingCriteria T.tensorHomAdjunction
    (R.tensorCotensorBifunctorAdjunction T)).2.1 (hA.tensor T)

/-- **HTT Remark A.3.1.6**, condition (2''). A tensored and cotensored category with a model
structure is an enriched model category if and only if for a cofibration `K ⟶ L` in `S` and a
fibration `X ⟶ Y` in `A` the map `X ^ L ⟶ X ^ K ×_(Y ^ K) Y ^ L` is a fibration, which is
trivial if one of the two maps is. One choice of tensors and cotensors is enough. -/
theorem isEnrichedModelCategory_iff_cotensorPullbackComparison :
    IsEnrichedModelCategory S A ↔
      ∃ (T : EnrichedTensors S A) (R : EnrichedCotensors S A),
        PullbackComparisonModelAxiom (R.cotensorBifunctor T) := by
  constructor
  · intro hA
    obtain ⟨T⟩ := hA.tensored
    obtain ⟨R⟩ := hA.cotensored
    exact ⟨T, R, hA.cotensor_pullbackComparison T R⟩
  · rintro ⟨T, R, h⟩
    exact isEnrichedModelCategory_iff_exists.2 ⟨⟨R⟩, T, (T.isLeftQuillenBifunctor_iff R).1
      ((enrichedModelLiftingCriteria T.tensorHomAdjunction
        (R.tensorCotensorBifunctorAdjunction T)).2.2 h)⟩

namespace EnrichedTensors

variable (T : EnrichedTensors S A)

omit [IsMonoidalModelCategory S] in
/-- Tensoring a cofibrant object with a map of parameters preserves cofibrations and trivial
cofibrations. -/
theorem tensorParameter_model (R : EnrichedCotensors S A) (hT : T.IsModelCompatible) (X : A)
    [IsCofibrant X] {K L : S} (j : K ⟶ L) (hj : cofibrations S j) :
    cofibrations A ((T.tensorParameter X).map j) ∧
      (weakEquivalences S j → weakEquivalences A ((T.tensorParameter X).map j)) := by
  let (K : S) : (T.tensorBifunctor.flip.obj K).IsLeftAdjoint :=
    (R.tensorCotensorAdjunction T K).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j
    initialIsInitial
  have h := T.isModelCompatible_iff.1 hT (initial.to X) j P inferInstance ((cofibration_iff j).2 hj)
  exact ⟨(cofibration_iff _).1 h.1, fun hw ↦ (h.2 (Or.inr ((weakEquivalence_iff j).2 hw))).2⟩

/-- Tensors of an enriched model category, with the enriching variable first and with their
one-variable Quillen adjunctions. -/
def enrichedModelTensors (R : EnrichedCotensors S A) (hT : T.IsModelCompatible) :
    EnrichedModelTensors S A where
  tensor := T.tensorBifunctor.flip
  tensorHom X := T.tensorParameterAdjunction X
  tensorHomQuillen X := {
    map_cofibration := fun {K L} j hj ↦ (T.tensorParameter_model R hT X j hj).1
    map_trivialCofibration := fun {K L} j hj ↦
      ⟨(T.tensorParameter_model R hT X j hj.1).1, (T.tensorParameter_model R hT X j hj.1).2 hj.2⟩ }
  hom_naturality {X X' Y K} f g := by
    refine (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X K Y) _).trans
      ((T.homEquiv_coefficientMap_comp f g).trans ?_)
    exact (congrArg (· ≫ eHomWhiskerRight S f Y)
      (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X' K Y) g)).symm
  cotensorQuillen K := ⟨R.cotensorCoefficient T K, R.tensorCotensorAdjunction T K, {
    map_cofibration := fun {X Y} i hi ↦ (T.tensorCoefficient_model hT K i hi).1
    map_trivialCofibration := fun {X Y} i hi ↦
      ⟨(T.tensorCoefficient_model hT K i hi.1).1,
        (T.tensorCoefficient_model hT K i hi.1).2 hi.2⟩ }⟩
  unitIso := T.tensorUnitIso
  unit_homEquiv {X Y} f :=
    (DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X (𝟙_ S) Y) _).trans
      (T.homEquiv_tensorUnitObjIso f)

end EnrichedTensors

/-- Any choice of tensors in an enriched model category has the one-variable Quillen
adjunctions used in the Book for enriched right adjoints. -/
def IsEnrichedModelCategory.modelTensors (hA : IsEnrichedModelCategory S A)
    (T : EnrichedTensors S A) : EnrichedModelTensors S A :=
  T.enrichedModelTensors hA.cotensored.some
    ((T.isLeftQuillenBifunctor_iff hA.cotensored.some).1 (hA.tensor T))

end ModelConditions

section TensorMate

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]
  {D : Type u'} [Category.{v'} D] [EnrichedOrdinaryCategory V D]
  (T : EnrichedTensors V C) (T' : EnrichedTensors V D)
  {F : C ⥤ D} {G : EnrichedFunctor V D C} (adj : F ⊣ enrichedUnderlying G)

/-- For an adjunction `F ⊣ G` whose right adjoint is an enriched functor, the comparison map
`F (S ⊗ X) ⟶ S ⊗ F X` of **HTT §A.3.1**, printed p. 854, in the direction of Hub #2938. It
corresponds to the map `S ⟶ Map (F X, S ⊗ F X) ⟶ Map (X, G (S ⊗ F X))`. -/
def EnrichedTensors.tensorMate (X : C) (K : V) : F.obj (T.tensor X K) ⟶ T'.tensor (F.obj X) K :=
  (adj.homEquiv _ _).symm ((T.homEquiv X K _).symm
    (T'.unit (F.obj X) K ≫ enrichedAdjunctionHom adj X _))

end TensorMate

section QuillenTensorMate

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory S C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [EnrichedOrdinaryCategory S D] [ModelCategory D]
  {F : C ⥤ D} {G : EnrichedFunctor S D C} {adj : F ⊣ enrichedUnderlying G}

/-- The comparison map does not change when the tensors carry their Quillen adjunctions. -/
theorem EnrichedTensors.enrichedTensorMate_modelTensors (hC : IsEnrichedModelCategory S C)
    (hD : IsEnrichedModelCategory S D) (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (X : C) (K : S) :
    enrichedTensorMate (hC.modelTensors T) adj (hD.modelTensors T') X K =
      T.tensorMate T' adj X K := by
  have h := enrichedTensorMate_comp_homEquiv (hC.modelTensors T) adj (hD.modelTensors T') X
    (T'.tensor (F.obj X) K) K (𝟙 _)
  refine (Category.comp_id _).symm.trans ?_
  refine ((adj.homEquiv _ _).symm_apply_apply _).symm.trans ?_
  refine congrArg (adj.homEquiv _ _).symm ((T.homEquiv X K _).injective ?_)
  refine ((DFunLike.congr_fun (T.tensorParameterAdjunction_homEquiv X K _) _).symm.trans h).trans ?_
  refine Eq.trans ?_ ((T.homEquiv X K _).apply_symm_apply _).symm
  refine congrArg (· ≫ enrichedAdjunctionHom adj X _) ?_
  exact (DFunLike.congr_fun (T'.tensorParameterAdjunction_homEquiv _ K _) _).trans
    (T'.homEquiv_id _ K)

end QuillenTensorMate

section Simplicial

open SSet
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C]

/-- The morphisms of a simplicial category are the vertices of its mapping simplicial sets. -/
def eHomVertexEquiv (X Y : C) : (X ⟶ Y) ≃ (X ⟶[SSet.{s}] Y) _⦋0⦌ :=
  (eHomEquiv SSet.{s}).trans (SSet.unitHomEquiv _)

theorem SimplicialTensorCotensor.mappingVertexEquiv_symm
    (T : SimplicialTensorCotensor.{s} (C := C)) [ModelCategory C] (X Y : C) :
    (T.mappingVertexEquiv X Y).symm = eHomVertexEquiv X Y := by
  ext f
  apply (T.mappingVertexEquiv X Y).injective
  rw [Equiv.apply_symm_apply]
  apply (eHomEquiv SSet.{s}).injective
  let c := (stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{s}))).inv
  let x := SSet.yonedaEquiv.symm (eHomVertexEquiv X Y f)
  let g := ((T.tensorHom.adj X).homEquiv Δ[0] Y).symm x
  have hi : eHomEquiv SSet.{s} (T.tensorPointIso X).inv =
      c ≫ (T.tensorHom.adj X).homEquiv Δ[0] _ (𝟙 _) := by
    change eHomEquiv SSet.{s} ((eHomEquiv SSet.{s}).symm _) = _
    rw [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    rfl
  have hg : eHomEquiv SSet.{s} ((T.tensorPointIso X).inv ≫ g) = c ≫ x := by
    rw [eHomEquiv_comp_eHomWhiskerLeft, hi]
    refine (Category.assoc _ _ _).trans (congrArg (c ≫ ·) ?_)
    refine ((T.tensorHom.adj X).homEquiv_naturality_right (𝟙 _) g).symm.trans ?_
    rw [Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have hf : T.mappingVertexEquiv X Y (eHomVertexEquiv X Y f) = (T.tensorPointIso X).inv ≫ g :=
    congrArg ((T.tensorPointIso X).inv ≫ ·) (Category.comp_id g)
  rw [hf, hg]
  apply (SSet.unitHomEquiv _).injective
  refine (SSet.yonedaEquiv.apply_symm_apply (eHomVertexEquiv X Y f)).symm.trans ?_
  exact congrArg (x.app (op ⦋0⦌)) (SSet.yonedaEquiv.symm.injective
    (stdSimplex.isTerminalObj₀.hom_ext _ _))

variable [ModelCategory C]

/-- **HTT Remark A.3.1.8**, first part. The mapping object from a cofibrant object to a fibrant
object of a simplicial model category is a Kan complex. -/
theorem IsSimplicialModelCategory.kanComplex_eHom (hC : IsSimplicialModelCategory.{s} C) (X Y : C)
    [IsCofibrant X] [IsFibrant Y] : KanComplex (X ⟶[SSet.{s}] Y) := by
  obtain ⟨T, hT⟩ := hC
  exact T.mappingKanComplex hT X Y

/-- **HTT Remark A.3.1.8**, second part. In a simplicial model category the components of
`Map (X, Y)`, for `X` cofibrant and `Y` fibrant, are the morphisms from `X` to `Y` in the
homotopy category. -/
def IsSimplicialModelCategory.componentsEquivHom (hC : IsSimplicialModelCategory.{s} C)
    {H : Type*} [Category* H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] (X Y : C)
    [IsCofibrant X] [IsFibrant Y] : π₀ (X ⟶[SSet.{s}] Y) ≃ (L.obj X ⟶ L.obj Y) :=
  hC.choose.mappingComponentsEquivHom hC.choose_spec X Y L

section

variable (hC : IsSimplicialModelCategory.{s} C) {H : Type*} [Category* H] (L : C ⥤ H)
  [L.IsLocalization (weakEquivalences C)]

/-- The component of a morphism is sent to its class. This determines the bijection. -/
@[simp]
theorem IsSimplicialModelCategory.componentsEquivHom_vertex {X Y : C} [IsCofibrant X]
    [IsFibrant Y] (f : X ⟶ Y) :
    hC.componentsEquivHom L X Y (π₀.mk (eHomVertexEquiv X Y f)) = L.map f := by
  refine (hC.choose.mappingComponentsEquivHom_mk hC.choose_spec X Y L _).trans ?_
  rw [← hC.choose.mappingVertexEquiv_symm, Equiv.apply_symm_apply]

/-- The bijection is natural in the fibrant variable. -/
theorem IsSimplicialModelCategory.componentsEquivHom_postcomp {X Y Z : C} [IsCofibrant X]
    [IsFibrant Y] [IsFibrant Z] (g : Y ⟶ Z) (c : π₀ (X ⟶[SSet.{s}] Y)) :
    hC.componentsEquivHom L X Z (mapπ₀ (eHomWhiskerLeft SSet.{s} X g) c) =
      hC.componentsEquivHom L X Y c ≫ L.map g := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨f, rfl⟩ := (eHomVertexEquiv X Y).surjective x
  have h : (eHomWhiskerLeft SSet.{s} X g).app _ (eHomVertexEquiv X Y f) =
      eHomVertexEquiv X Z (f ≫ g) := by
    simp only [eHomVertexEquiv, Equiv.trans_apply, eHomEquiv_comp_eHomWhiskerLeft]
    rfl
  rw [mapπ₀_mk, h, hC.componentsEquivHom_vertex, hC.componentsEquivHom_vertex, L.map_comp]

/-- The bijection is natural in the cofibrant variable. -/
theorem IsSimplicialModelCategory.componentsEquivHom_precomp {X Y Z : C} [IsCofibrant X]
    [IsCofibrant Y] [IsFibrant Z] (f : X ⟶ Y) (c : π₀ (Y ⟶[SSet.{s}] Z)) :
    hC.componentsEquivHom L X Z (mapπ₀ (eHomWhiskerRight SSet.{s} f Z) c) =
      L.map f ≫ hC.componentsEquivHom L Y Z c := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := (eHomVertexEquiv Y Z).surjective x
  have h : (eHomWhiskerRight SSet.{s} f Z).app _ (eHomVertexEquiv Y Z g) =
      eHomVertexEquiv X Z (f ≫ g) := by
    simp only [eHomVertexEquiv, Equiv.trans_apply, eHomEquiv_comp_eHomWhiskerRight]
    rfl
  rw [mapπ₀_mk, h, hC.componentsEquivHom_vertex, hC.componentsEquivHom_vertex, L.map_comp]

end

/-- **HTT Remark A.3.1.9.** For a Quillen adjunction between simplicial model categories whose
right adjoint is a simplicial functor, the comparison map `F (K ⊗ X) ⟶ K ⊗ F X` is a weak
equivalence for each cofibrant object `X` and each simplicial set `K`. -/
theorem EnrichedTensors.tensorMate_weakEquivalence
    {D : Type u'} [Category.{v'} D] [EnrichedOrdinaryCategory SSet.{s} D] [ModelCategory D]
    {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C} {adj : F ⊣ enrichedUnderlying G}
    (hC : IsSimplicialModelCategory.{s} C) (hD : IsSimplicialModelCategory.{s} D)
    (q : IsQuillenAdjunction adj) (T : EnrichedTensors SSet.{s} C)
    (T' : EnrichedTensors SSet.{s} D) (X : C) [IsCofibrant X] (K : SSet.{s}) :
    WeakEquivalence (T.tensorMate T' adj X K) := by
  let := kanQuillenModelCategory.{s}
  have := kanQuillen_isMonoidalModelCategory.{s}
  have hC' := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hC
  have hD' := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hD
  rw [← T.enrichedTensorMate_modelTensors hC' hD' T']
  exact enrichedTensorMate_weakEquivalence (hC'.modelTensors T) (hD'.modelTensors T') q X K

end Simplicial

end HigherToposTheory
