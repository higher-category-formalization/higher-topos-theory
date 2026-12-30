module

public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The free enriched diagram at an object

The free diagram is the tensor of the enriched covariant representable with its
coefficient object. Enriched composition gives its action.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category MonoidalCategory

universe u v c a h

namespace HigherToposTheory

section Units

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- The map `1 ⟶ Map (X, Z)` of `f ≫ g` is that of `f` followed by postcomposition with `g`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def_assoc, unitors_inv_equal,
    rightUnitor_inv_naturality_assoc]

/-- The map `1 ⟶ Map (X, Z)` of `f ≫ g` is that of `g` followed by precomposition with `f`. -/
theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]

end Units

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- Chosen tensors with the enriched universal property of their unit. -/
structure EnrichedTensors where
  tensor : A → V → A
  unit (X : A) (K : V) : K ⟶ (X ⟶[V] tensor X K)
  represents (X Y : A) (K L : V) :
    Function.Bijective (fun f : L ⟶ (tensor X K ⟶[V] Y) ↦
      (unit X K ⊗ₘ f) ≫ eComp V X (tensor X K) Y)

namespace EnrichedTensors

open EnrichedFunctorCategory

variable {V A} (T : EnrichedTensors V A) (X : A) {Y Z : A} {K L M : V}

/-- Transposition with respect to the given enriched tensor. -/
def equiv : (L ⟶ (T.tensor X K ⟶[V] Y)) ≃ (K ⊗ L ⟶ (X ⟶[V] Y)) :=
  Equiv.ofBijective _ (T.represents X Y K L)

theorem equiv_apply (f : L ⟶ (T.tensor X K ⟶[V] Y)) :
    T.equiv X f = (T.unit X K ⊗ₘ f) ≫ eComp V X (T.tensor X K) Y := rfl

theorem equiv_natural_parameter (f : M ⟶ (T.tensor X K ⟶[V] Y)) (k : L ⟶ M) :
    T.equiv X (k ≫ f) = (K ◁ k) ≫ T.equiv X f := by
  rw [equiv_apply, equiv_apply, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp]

theorem equiv_comp (f : L ⟶ (T.tensor X K ⟶[V] Y)) (g : M ⟶ (Y ⟶[V] Z)) :
    T.equiv X ((f ⊗ₘ g) ≫ eComp V (T.tensor X K) Y Z) =
      (α_ K L M).inv ≫ (T.equiv X f ⊗ₘ g) ≫ eComp V X Y Z := by
  rw [equiv_apply, equiv_apply]
  conv_lhs =>
    rw [← comp_id (T.unit X K), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      ← e_assoc, associator_inv_naturality_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, comp_id]

/-- The ordinary adjunction bijection for the same tensor. -/
def homEquiv (K : V) (Y : A) : (T.tensor X K ⟶ Y) ≃ (K ⟶ (X ⟶[V] Y)) :=
  (eHomEquiv V).trans ((T.equiv X).trans {
    toFun := fun f ↦ (ρ_ K).inv ≫ f
    invFun := fun f ↦ (ρ_ K).hom ≫ f
    left_inv := fun f ↦ Iso.hom_inv_id_assoc _ f
    right_inv := fun f ↦ Iso.inv_hom_id_assoc _ f })

@[reassoc]
theorem homEquiv_apply (f : T.tensor X K ⟶ Y) :
    T.homEquiv X K Y f = T.unit X K ≫ eHomWhiskerLeft V X f := by
  change (ρ_ K).inv ≫ ((T.unit X K ⊗ₘ (eHomEquiv V) f) ≫ eComp V X (T.tensor X K) Y) = _
  rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc]
  rfl

theorem equiv_postcomp (f : L ⟶ (T.tensor X K ⟶[V] Y)) (g : Y ⟶ Z) :
    T.equiv X (f ≫ eHomWhiskerLeft V _ g) = T.equiv X f ≫ eHomWhiskerLeft V X g := by
  rw [equiv_apply, equiv_apply, assoc, eComp_eHomWhiskerLeft, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, comp_id]

theorem equiv_precomp (f : L ⟶ (Y ⟶[V] Z)) (g : T.tensor X K ⟶ Y) :
    T.equiv X (f ≫ eHomWhiskerRight V g Z) =
      (T.homEquiv X K Y g ⊗ₘ f) ≫ eComp V X Y Z := by
  rw [equiv_apply, homEquiv_apply]
  conv_lhs =>
    rw [← comp_id (T.unit X K), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      ← EnrichedFunctorCategory.eComp_middle, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id]

theorem homEquiv_naturality (K : V) (Y Z : A) (g : Y ⟶ Z) (f : T.tensor X K ⟶ Y) :
    T.homEquiv X K Z (f ≫ g) = T.homEquiv X K Y f ≫ (eCoyoneda V X).map g := by
  change _ = _ ≫ eHomWhiskerLeft V X g
  simp only [homEquiv_apply, eHomWhiskerLeft_comp, assoc]

/-- Tensoring a fixed object by varying parameters. -/
def tensorParameter : V ⥤ A :=
  Adjunction.leftAdjointOfEquiv (G := eCoyoneda V X) (F_obj := T.tensor X) (T.homEquiv X) (T.homEquiv_naturality X)

/-- The covariant enriched representables are right adjoints in a tensored category. -/
def tensorParameterAdjunction : T.tensorParameter X ⊣ eCoyoneda V X :=
  Adjunction.adjunctionOfEquivLeft (G := eCoyoneda V X) (F_obj := T.tensor X) (T.homEquiv X) (T.homEquiv_naturality X)

/-- The map of tensors induced by a map of coefficient objects. -/
def coefficientMap {X Y : A} (f : X ⟶ Y) (K : V) : T.tensor X K ⟶ T.tensor Y K :=
  (T.homEquiv X K _).symm (T.unit Y K ≫ eHomWhiskerRight V f _)

@[reassoc]
theorem unit_coefficientMap {X Y : A} (f : X ⟶ Y) (K : V) :
    T.unit X K ≫ eHomWhiskerLeft V X (T.coefficientMap f K) =
      T.unit Y K ≫ eHomWhiskerRight V f _ := by
  rw [← homEquiv_apply, coefficientMap, Equiv.apply_symm_apply]

/-- Tensoring in the coefficient variable by a fixed parameter. -/
def tensorCoefficient (K : V) : A ⥤ A where
  obj X := T.tensor X K
  map f := T.coefficientMap f K
  map_id X := by
    apply (T.homEquiv X K _).injective
    rw [homEquiv_apply, unit_coefficientMap, eHomWhiskerRight_id, comp_id,
      homEquiv_apply, eHomWhiskerLeft_id, comp_id]
  map_comp {X Y Z} f g := by
    apply (T.homEquiv X K _).injective
    simp only [homEquiv_apply, unit_coefficientMap, eHomWhiskerRight_comp, eHomWhiskerLeft_comp]
    rw [unit_coefficientMap_assoc, ← eHom_whisker_exchange, unit_coefficientMap_assoc]

@[reassoc]
theorem unit_tensorParameter_map {K L : V} (k : K ⟶ L) :
    T.unit X K ≫ eHomWhiskerLeft V X ((T.tensorParameter X).map k) = k ≫ T.unit X L := by
  rw [← homEquiv_apply]
  change T.homEquiv X K _ ((T.homEquiv X K _).symm (k ≫ T.homEquiv X L _ (𝟙 _))) =
    k ≫ T.unit X L
  rw [Equiv.apply_symm_apply, homEquiv_apply, eHomWhiskerLeft_id, comp_id]

/-- The tensor bifunctor induced by the enriched universal property. -/
def tensorBifunctor : A ⥤ V ⥤ A where
  obj := T.tensorParameter
  map {X Y} f :=
    { app K := T.coefficientMap f K
      naturality K L k := by
        apply (T.homEquiv X K _).injective
        change T.homEquiv X K _ ((T.tensorParameter X).map k ≫ T.coefficientMap f L) =
          T.homEquiv X K _ (T.coefficientMap f K ≫ (T.tensorParameter Y).map k)
        rw [homEquiv_apply, homEquiv_apply, eHomWhiskerLeft_comp, unit_tensorParameter_map_assoc,
          unit_coefficientMap, eHomWhiskerLeft_comp, unit_coefficientMap_assoc,
          ← eHom_whisker_exchange, unit_tensorParameter_map_assoc]
        rfl }
  map_id X := NatTrans.ext (funext fun K ↦ (T.tensorCoefficient K).map_id X)
  map_comp f g := NatTrans.ext (funext fun K ↦ (T.tensorCoefficient K).map_comp f g)

section DiagramActions

variable {C : Type c} [EnrichedCategory V C] {F G : EnrichedFunctorCategory V C A}

/-- The action of an enriched diagram written as a morphism out of a tensor. -/
def diagramAction (F : EnrichedFunctorCategory V C A) (x y : C) :
    T.tensor (F.toEnrichedFunctor.obj x) (x ⟶[V] y) ⟶ F.toEnrichedFunctor.obj y :=
  (T.homEquiv _ _ _).symm (F.toEnrichedFunctor.map x y)

/-- In tensor form, enriched naturality is an equality of maps whose source is the
tensor of a diagram value with an index hom object. -/
theorem diagramAction_naturality_iff (f : ∀ x, F.toEnrichedFunctor.obj x ⟶ G.toEnrichedFunctor.obj x)
    (x y : C) :
    T.diagramAction F x y ≫ f y = T.coefficientMap (f x) (x ⟶[V] y) ≫ T.diagramAction G x y ↔
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (f y) =
        G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (f x) _ := by
  rw [← (T.homEquiv (F.toEnrichedFunctor.obj x) (x ⟶[V] y) _).injective.eq_iff]
  simp only [homEquiv_apply, eHomWhiskerLeft_comp, unit_coefficientMap_assoc,
    ← eHom_whisker_exchange]
  simp only [← assoc, ← homEquiv_apply, diagramAction, Equiv.apply_symm_apply]

theorem diagramAction_naturality (f : F ⟶ G) (x y : C) :
    T.diagramAction F x y ≫ component f y =
      T.coefficientMap (component f x) (x ⟶[V] y) ≫ T.diagramAction G x y :=
  (T.diagramAction_naturality_iff (component f) x y).2 (component_naturality f x y)

end DiagramActions

section FreeDiagram

variable {C : Type c} [EnrichedCategory V C] (b : C)

/-- The action on the free diagram is the transpose of enriched composition. -/
def freeAction (y z : C) :
    (y ⟶[V] z) ⟶ (T.tensor X (b ⟶[V] y) ⟶[V] T.tensor X (b ⟶[V] z)) :=
  (T.equiv X).symm (eComp V b y z ≫ T.unit X (b ⟶[V] z))

@[simp]
theorem equiv_freeAction (y z : C) :
    T.equiv X (T.freeAction X b y z) = eComp V b y z ≫ T.unit X (b ⟶[V] z) :=
  (T.equiv X).apply_symm_apply _

/-- The free enriched diagram at the given object with coefficient X. -/
def freeDiagram : EnrichedFunctorCategory V C A :=
  of {
    obj y := T.tensor X (b ⟶[V] y)
    map := T.freeAction X b
    map_id y := by
      apply (T.equiv X).injective
      rw [equiv_natural_parameter, equiv_freeAction, equiv_apply, tensorHom_def_assoc]
      apply (cancel_epi (ρ_ (b ⟶[V] y)).inv).1
      rw [e_comp_id_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id]
    map_comp y z w := by
      apply (T.equiv X).injective
      rw [equiv_natural_parameter, equiv_freeAction, equiv_comp, equiv_freeAction]
      conv_rhs =>
        rw [← id_comp (T.freeAction X b z w), ← tensorHom_comp_tensorHom_assoc,
          tensorHom_id, ← equiv_apply, equiv_freeAction, e_assoc_assoc] }

variable {X} {F : EnrichedFunctorCategory V C A}

/-- The transformation determined by a map from the coefficient object into the
value of an enriched diagram at the generating object. -/
def fromFree (f : X ⟶ F.toEnrichedFunctor.obj b) : T.freeDiagram X b ⟶ F :=
  homOfOrdinaryComponents (fun y ↦ (T.homEquiv X _ _).symm
    (F.toEnrichedFunctor.map b y ≫ eHomWhiskerRight V f _)) (by
    intro y z
    change T.freeAction X b y z ≫ eHomWhiskerLeft V _ _ =
      F.toEnrichedFunctor.map y z ≫ eHomWhiskerRight V _ _
    apply (T.equiv X).injective
    rw [equiv_postcomp, equiv_freeAction, assoc, ← homEquiv_apply, Equiv.apply_symm_apply,
      equiv_precomp, Equiv.apply_symm_apply]
    conv_rhs =>
      rw [← comp_id (F.toEnrichedFunctor.map y z), ← tensorHom_comp_tensorHom_assoc,
        tensorHom_id, ← eComp_eHomWhiskerRight, ← EnrichedFunctor.map_comp_assoc])

/-- The generating map into the value of the free diagram. -/
def generator (X : A) : X ⟶ T.tensor X (b ⟶[V] b) :=
  (eHomEquiv V).symm (eId V b ≫ T.unit X (b ⟶[V] b))

/-- `eHomEquiv_comp_eHomWhiskerLeft` under the name that modules with `import all` use. -/
private theorem element_postcomp {B D E : A} (f : B ⟶ D) (g : D ⟶ E) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V B g :=
  eHomEquiv_comp_eHomWhiskerLeft f g

/-- `eHomEquiv_comp_eHomWhiskerRight` under the name that modules with `import all` use. -/
private theorem element_precomp {B D E : A} (f : B ⟶ D) (g : D ⟶ E) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f E :=
  eHomEquiv_comp_eHomWhiskerRight f g

@[simp]
theorem generator_fromFree (f : X ⟶ F.toEnrichedFunctor.obj b) :
    T.generator b X ≫ component (T.fromFree b f) b = f := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp_eHomWhiskerLeft, generator, Equiv.apply_symm_apply, fromFree,
    component_homOfOrdinaryComponents, assoc, ← homEquiv_apply, Equiv.apply_symm_apply,
    EnrichedFunctor.map_id_assoc, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, comp_id]

@[reassoc]
theorem freeAction_generator (y : C) :
    T.freeAction X b b y ≫ eHomWhiskerRight V (T.generator b X) _ = T.unit X (b ⟶[V] y) := by
  rw [generator, eHomWhiskerRight, Equiv.apply_symm_apply,
    comp_whiskerRight_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← tensorHom_def'_assoc, ← equiv_apply, equiv_freeAction, e_id_comp_assoc]

theorem fromFree_unique (g : T.freeDiagram X b ⟶ F) :
    T.fromFree b (T.generator b X ≫ component g b) = g := by
  apply ordinaryComponent_ext
  intro y
  simp only [fromFree, component_homOfOrdinaryComponents]
  apply (T.homEquiv X (b ⟶[V] y) (F.toEnrichedFunctor.obj y)).symm_apply_eq.mpr
  have h := component_naturality g b y
  change T.freeAction X b b y ≫ eHomWhiskerLeft V _ (component g y) =
    F.toEnrichedFunctor.map b y ≫ eHomWhiskerRight V (component g b) _ at h
  erw [homEquiv_apply, eHomWhiskerRight_comp, ← assoc, ← h, assoc,
    eHom_whisker_exchange, freeAction_generator_assoc]

/-- The free diagram represents evaluation at its generating object. -/
def freeHomEquiv (X : A) (F : EnrichedFunctorCategory V C A) :
    (T.freeDiagram X b ⟶ F) ≃ (X ⟶ (evaluation b).obj F) where
  toFun g := T.generator b X ≫ component g b
  invFun f := T.fromFree b f
  left_inv := T.fromFree_unique b
  right_inv := T.generator_fromFree b

theorem freeHomEquiv_naturality (X : A) (F G : EnrichedFunctorCategory V C A)
    (g : F ⟶ G) (f : T.freeDiagram X b ⟶ F) :
    T.freeHomEquiv b X G (f ≫ g) = T.freeHomEquiv b X F f ≫ (evaluation b).map g := by
  change T.generator b X ≫ component (f ≫ g) b =
    (T.generator b X ≫ component f b) ≫ component g b
  rw [component_comp, assoc]

/-- The left adjoint to evaluation, with its action on maps induced by the
universal property of the free diagram. -/
def freeEvaluation : A ⥤ EnrichedFunctorCategory V C A :=
  Adjunction.leftAdjointOfEquiv (T.freeHomEquiv b) (T.freeHomEquiv_naturality b)

/-- The free enriched diagram adjunction. -/
def freeEvaluationAdjunction : T.freeEvaluation b ⊣ evaluation b :=
  Adjunction.adjunctionOfEquivLeft (T.freeHomEquiv b) (T.freeHomEquiv_naturality b)

/-- The free map is exactly the tensor of the coefficient map at each object. -/
@[simp]
theorem freeEvaluation_map_component {X Y : A} (f : X ⟶ Y) (y : C) :
    component ((T.freeEvaluation b).map f) y = (T.tensorCoefficient (b ⟶[V] y)).map f := by
  change component (T.fromFree b (f ≫ T.generator b Y ≫ component (𝟙 (T.freeDiagram Y b)) b)) y =
    T.coefficientMap f (b ⟶[V] y)
  erw [component_id, comp_id, fromFree, component_homOfOrdinaryComponents, coefficientMap]
  congr 1
  change (T.freeAction Y b b y ≫ eHomWhiskerRight V (f ≫ T.generator b Y) _) =
    T.unit Y (b ⟶[V] y) ≫ eHomWhiskerRight V f _
  rw [eHomWhiskerRight_comp, ← assoc, freeAction_generator]

end FreeDiagram

end EnrichedTensors


/-- Chosen cotensors with the enriched universal property of their evaluation map. -/
structure EnrichedCotensors where
  cotensor : A → V → A
  counit (Y : A) (K : V) : K ⟶ (cotensor Y K ⟶[V] Y)
  represents (Y X : A) (K L : V) :
    Function.Bijective (fun f : L ⟶ (X ⟶[V] cotensor Y K) ↦
      (f ⊗ₘ counit Y K) ≫ eComp V X (cotensor Y K) Y)

namespace EnrichedCotensors

open Opposite

variable {V A} (T : EnrichedCotensors V A) (Y : A)

/-- The ordinary representing bijection for the cotensor, written in the opposite
category of the target. -/
def homEquiv (K : V) (X : Aᵒᵖ) :
    (op (T.cotensor Y K) ⟶ X) ≃ (K ⟶ ((eHomFunctor V A).flip.obj Y).obj X) :=
  Quiver.Hom.opEquiv.symm.trans ((eHomEquiv V).trans
    ((Equiv.ofBijective _ (T.represents Y X.unop K (𝟙_ V))).trans {
      toFun := fun f ↦ (λ_ K).inv ≫ f
      invFun := fun f ↦ (λ_ K).hom ≫ f
      left_inv := fun f ↦ Iso.hom_inv_id_assoc _ f
      right_inv := fun f ↦ Iso.inv_hom_id_assoc _ f }))

theorem homEquiv_apply (K : V) {X : Aᵒᵖ} (f : op (T.cotensor Y K) ⟶ X) :
    T.homEquiv Y K X f = T.counit Y K ≫ eHomWhiskerRight V f.unop Y := by
  change (λ_ K).inv ≫ ((eHomEquiv V f.unop ⊗ₘ T.counit Y K) ≫ eComp V _ _ _) = _
  rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc]
  rfl

theorem homEquiv_naturality (K : V) (X X' : Aᵒᵖ) (g : X ⟶ X')
    (f : op (T.cotensor Y K) ⟶ X) :
    T.homEquiv Y K X' (f ≫ g) =
      T.homEquiv Y K X f ≫ ((eHomFunctor V A).flip.obj Y).map g := by
  change _ = _ ≫ eHomWhiskerRight V g.unop Y
  simp only [homEquiv_apply, unop_comp, eHomWhiskerRight_comp, assoc]

/-- The left adjoint to the contravariant enriched representable. -/
def cotensorParameter : V ⥤ Aᵒᵖ :=
  Adjunction.leftAdjointOfEquiv (G := (eHomFunctor V A).flip.obj Y)
    (F_obj := fun K ↦ op (T.cotensor Y K)) (T.homEquiv Y) (T.homEquiv_naturality Y)

/-- Contravariant enriched representables are right adjoints in a cotensored category. -/
def cotensorParameterAdjunction : T.cotensorParameter Y ⊣ (eHomFunctor V A).flip.obj Y :=
  Adjunction.adjunctionOfEquivLeft (G := (eHomFunctor V A).flip.obj Y)
    (F_obj := fun K ↦ op (T.cotensor Y K)) (T.homEquiv Y) (T.homEquiv_naturality Y)

variable (R : EnrichedTensors V A) (K : V)

/-- Tensoring and cotensoring by the same enriching object represent the same
maps into the enriched hom. -/
def tensorCotensorHomEquiv (X Y : A) :
    (R.tensor X K ⟶ Y) ≃ (X ⟶ T.cotensor Y K) :=
  (R.homEquiv X K Y).trans ((T.homEquiv Y K (op X)).symm.trans Quiver.Hom.opEquiv.symm)

theorem tensorCotensorHomEquiv_naturality (X' X Y : A) (f : X' ⟶ X)
    (g : R.tensor X K ⟶ Y) :
    T.tensorCotensorHomEquiv R K X' Y ((R.tensorCoefficient K).map f ≫ g) =
      f ≫ T.tensorCotensorHomEquiv R K X Y g := by
  let e (U : A) := T.homEquiv Y K (op U)
  apply Quiver.Hom.opEquiv.injective
  apply (e X').injective
  change e X' ((e X').symm (R.homEquiv X' K Y (R.coefficientMap f K ≫ g))) =
    e X' ((f ≫ T.tensorCotensorHomEquiv R K X Y g).op)
  rw [Equiv.apply_symm_apply, op_comp]
  have hn := T.homEquiv_naturality Y K (op X) (op X') f.op
    (T.tensorCotensorHomEquiv R K X Y g).op
  change e X' ((T.tensorCotensorHomEquiv R K X Y g).op ≫ f.op) =
    e X ((T.tensorCotensorHomEquiv R K X Y g).op) ≫ eHomWhiskerRight V f Y at hn
  have he : e X ((T.tensorCotensorHomEquiv R K X Y g).op) = R.homEquiv X K Y g :=
    (e X).apply_symm_apply _
  rw [hn, he, R.homEquiv_apply, R.homEquiv_apply, eHomWhiskerLeft_comp,
    R.unit_coefficientMap_assoc, ← eHom_whisker_exchange, assoc]

/-- Cotensoring by a fixed enriching object. -/
def cotensorCoefficient : A ⥤ A :=
  Adjunction.rightAdjointOfEquiv (F := R.tensorCoefficient K) (G_obj := fun Y ↦ T.cotensor Y K)
    (T.tensorCotensorHomEquiv R K) (T.tensorCotensorHomEquiv_naturality R K)

/-- The adjunction in the coefficient variable of the actual enriched tensor. -/
def tensorCotensorAdjunction : R.tensorCoefficient K ⊣ T.cotensorCoefficient R K :=
  Adjunction.adjunctionOfEquivRight (F := R.tensorCoefficient K) (G_obj := fun Y ↦ T.cotensor Y K)
    (T.tensorCotensorHomEquiv R K) (T.tensorCotensorHomEquiv_naturality R K)

end EnrichedCotensors

end HigherToposTheory
