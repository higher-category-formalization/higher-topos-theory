module

public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
public import HigherToposTheory.Chapter4.EnrichedRepresentability
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The weighted realization of enriched presheaves

Let `V` be a braided closed monoidal category, `C` a `V`-enriched category, `M` a
`V`-enriched category with chosen enriched tensors `T`, and `g : C ⥤ M` an enriched functor.
An enriched presheaf `P : Cᵒᵖ ⥤ V` has the weighted realization

`L_g P = coeq (∐_{(x, y)} T(g x, Map(x, y) ⊗ P y) ⇉ ∐_x T(g x, P x))`.

One leg tensors `g x` with the action `Map(x, y) ⊗ P y ⟶ P x` of the presheaf and lands in the
summand at `x`. The other is the transpose of `Map(x, y) ⊗ P y ⟶ Map(g x, g y) ⊗ Map(g y, T(g y,
P y)) ⟶ Map(g x, T(g y, P y))`, built from the given action of `g` and the tensor unit, and
lands in the summand at `y`. Both legs are determined by the representing property of the
given tensor, so no separately chosen associator is involved.

The right adjoint `R_g Z` is the presheaf `x ↦ Map(g x, Z)`, with its action given by
precomposition with the action of `g`. The coequalizer gives the adjunction
`realizationAdjunction : L_g ⊣ R_g` on the ordinary category of enriched presheaves and
enriched transformations. For the representable presheaf `Map(-, c)` the enriched Yoneda
bijection gives `realizationRepresentableIso : L_g (Map(-, c)) ≅ g c`. Its restriction to the
summand at `d` is the transpose of the action `Map(d, c) ⟶ Map(g d, g c)` of `g`, and its inverse
is the summand at `c` applied to the identity of `c`.

With chosen enriched cotensors on `M`, the adjunction holds on enriched Hom objects:
`enrichedHomIso : Map(L_g P, Z) ≅ Map(P, R_g Z)`, where the target is the end
`diagramEnrichedHom` of presheaves. For every `K` in `V` it sends `K ⟶ Map(L_g P, Z)` to the
`K`-graded transformation `P ⟶ R_g Z` obtained by restricting to the summands and transposing
with the tensor (`enrichedHomEquiv`). The inverse uses the cotensor `Z^K`, the coequalizer and
the action form `gradedNaturality_iff` of graded naturality. On points it is the ordinary
adjunction (`eHomEquiv_homEquiv`), and it is natural in ordinary maps of `P` and of `Z`.

This is the construction of the weighted realization in the converse direction of
[HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930) (April 2017,
printed p. 912). The "if" direction of that remark is
`SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence`. The enriched functor structures on
`L_g` and `R_g`, the enriched adjunction, the naturality of the representable comparison on
enriched Hom objects and the projective Quillen property of `L_g ⊣ R_g` are in
`Chapter5/EnrichedPresheafRealizationQuillen.lean`. The comparison of presentations needed for the
converse is not proved.

Relation to `Chapter1/EnrichedDiagramFree.lean`: `act` is the contravariant action of
`contravariantHomActionEquiv`, the presheaf counterpart of the tensor-form
`EnrichedTensors.diagramAction` for covariant diagrams. `yonedaEquiv` is the unit-grade special
case of `EnrichedTensors.freeHomEquiv` (free diagram on `𝟙_ V` at `c`, for presheaves with the
self-tensors of `V`). A later consolidation could derive both from that API.

Adapted from [Yonoha's plan in Hub #4099](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4099).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.EnrichedPresheafWeightedRealization

open EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]

variable (V C) in
/-- Enriched presheaves on `C` with values in `V`, with enriched transformations as morphisms. -/
abbrev EnrichedPresheaf := EnrichedFunctorCategory V Cᵒᵖ V

/-- The contravariant action `Map(x, y) ⊗ P y ⟶ P x` of an enriched presheaf. -/
def act (P : EnrichedPresheaf V C) (x y : C) :
    (x ⟶[V] y) ⊗ P.toEnrichedFunctor.obj (op y) ⟶ P.toEnrichedFunctor.obj (op x) :=
  (contravariantHomActionEquiv P.toEnrichedFunctor).act x y

theorem act_eq (P : EnrichedPresheaf V C) (x y : C) :
    act P x y = (β_ (P.toEnrichedFunctor.obj (op y)) (x ⟶[V] y)).inv ≫
      MonoidalClosed.uncurry (P.toEnrichedFunctor.map (op y) (op x)) := rfl

@[reassoc]
theorem eId_act (P : EnrichedPresheaf V C) (x : C) :
    eId V x ▷ P.toEnrichedFunctor.obj (op x) ≫ act P x x = (λ_ _).hom :=
  (contravariantHomActionEquiv P.toEnrichedFunctor).id_act x

@[reassoc]
theorem eComp_act (P : EnrichedPresheaf V C) (x y z : C) :
    eComp V x y z ▷ P.toEnrichedFunctor.obj (op z) ≫ act P x z =
      (α_ _ _ _).hom ≫ (x ⟶[V] y) ◁ act P y z ≫ act P x y :=
  (contravariantHomActionEquiv P.toEnrichedFunctor).comp_act x y z

/-- The enriched naturality square of presheaves, written with the actions. -/
theorem naturality_iff_act {P Q : EnrichedPresheaf V C}
    (f : ∀ x : C, P.toEnrichedFunctor.obj (op x) ⟶ Q.toEnrichedFunctor.obj (op x)) (x y : C) :
    P.toEnrichedFunctor.map (op y) (op x) ≫ eHomWhiskerLeft V _ (f x) =
        Q.toEnrichedFunctor.map (op y) (op x) ≫ eHomWhiskerRight V (f y) _ ↔
      act P x y ≫ f x = (x ⟶[V] y) ◁ f y ≫ act Q x y := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight, act_eq, act_eq, assoc,
    braiding_inv_naturality_right_assoc, cancel_epi]
  constructor
  · intro hf
    have := congrArg MonoidalClosed.uncurry hf
    rwa [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app] at this
  · intro hf
    apply MonoidalClosed.uncurry_injective
    rwa [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]

/-- A family of components commuting with the actions is an enriched transformation. -/
def homOfActs {P Q : EnrichedPresheaf V C}
    (f : ∀ x : C, P.toEnrichedFunctor.obj (op x) ⟶ Q.toEnrichedFunctor.obj (op x))
    (hf : ∀ x y : C, act P x y ≫ f x = (x ⟶[V] y) ◁ f y ≫ act Q x y) : P ⟶ Q :=
  homOfOrdinaryComponents (fun x ↦ f x.unop) (fun x y ↦
    (naturality_iff_act f y.unop x.unop).2 (hf y.unop x.unop))

@[simp]
theorem component_homOfActs {P Q : EnrichedPresheaf V C}
    (f : ∀ x : C, P.toEnrichedFunctor.obj (op x) ⟶ Q.toEnrichedFunctor.obj (op x)) (hf)
    (x : C) : component (homOfActs f hf) (op x) = f x :=
  component_homOfOrdinaryComponents _ _ _

/-- An enriched transformation of presheaves commutes with the actions. -/
@[reassoc]
theorem act_component {P Q : EnrichedPresheaf V C} (f : P ⟶ Q) (x y : C) :
    act P x y ≫ component f (op x) = (x ⟶[V] y) ◁ component f (op y) ≫ act Q x y :=
  (naturality_iff_act (fun z ↦ component f (op z)) x y).1 (component_naturality f (op y) (op x))

section Yoneda

/-- The enriched representable presheaf `Map(-, c)`. -/
abbrev representable (c : C) : EnrichedPresheaf V C := of (enrichedHomInto (V := V) c)

theorem act_representable (c x y : C) : act (representable (V := V) c) x y = eComp V x y c := by
  rw [act_eq]
  change (β_ (y ⟶[V] c) (x ⟶[V] y)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry
    ((β_ (y ⟶[V] c) (x ⟶[V] y)).hom ≫ eComp V x y c)) = _
  rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]

/-- The component at `x` of the transformation out of `Map(-, c)` given by a point of `P c`. -/
def yonedaComponent (P : EnrichedPresheaf V C) {c : C} (η : 𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c))
    (x : C) : (x ⟶[V] c) ⟶ P.toEnrichedFunctor.obj (op x) :=
  (ρ_ _).inv ≫ (x ⟶[V] c) ◁ η ≫ act P x c

@[reassoc]
theorem eComp_yonedaComponent (P : EnrichedPresheaf V C) {c : C}
    (η : 𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c)) (x y : C) :
    eComp V x y c ≫ yonedaComponent P η x = (x ⟶[V] y) ◁ yonedaComponent P η y ≫ act P x y := by
  rw [yonedaComponent, yonedaComponent, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, eComp_act]
  simp only [MonoidalCategory.whiskerLeft_comp, assoc, whiskerLeft_rightUnitor_inv]
  rw [associator_naturality_right_assoc]

/-- The transformation out of `Map(-, c)` given by a point of `P c`. -/
def yonedaHom (c : C) (P : EnrichedPresheaf V C) (η : 𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c)) :
    representable c ⟶ P :=
  homOfActs (yonedaComponent P η) (fun x y ↦ by
    rw [act_representable]
    exact eComp_yonedaComponent P η x y)

@[simp]
theorem component_yonedaHom (c : C) (P : EnrichedPresheaf V C)
    (η : 𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c)) (x : C) :
    component (yonedaHom c P η) (op x) = yonedaComponent P η x :=
  component_homOfActs _ _ _

/-- The enriched Yoneda bijection for maps out of a representable presheaf. -/
def yonedaEquiv (c : C) (P : EnrichedPresheaf V C) :
    (representable c ⟶ P) ≃ (𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c)) where
  toFun f := eId V c ≫ component f (op c)
  invFun η := yonedaHom c P η
  left_inv f := by
    apply ordinaryComponent_ext
    rintro ⟨x⟩
    dsimp only
    rw [component_yonedaHom, yonedaComponent, MonoidalCategory.whiskerLeft_comp_assoc]
    have h := act_component f x c
    rw [act_representable] at h
    rw [← h, e_comp_id_assoc]
  right_inv η := by
    dsimp only
    rw [component_yonedaHom, yonedaComponent, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, eId_act, ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc,
      Iso.inv_hom_id, comp_id]

@[simp]
theorem component_yonedaEquiv_symm (c : C) (P : EnrichedPresheaf V C)
    (η : 𝟙_ V ⟶ P.toEnrichedFunctor.obj (op c)) (x : C) :
    component ((yonedaEquiv c P).symm η) (op x) = yonedaComponent P η x :=
  component_yonedaHom c P η x

theorem yonedaEquiv_comp (c : C) {P Q : EnrichedPresheaf V C} (f : representable c ⟶ P)
    (k : P ⟶ Q) : yonedaEquiv c Q (f ≫ k) = yonedaEquiv c P f ≫ component k (op c) := by
  change eId V c ≫ component (f ≫ k) (op c) = (eId V c ≫ component f (op c)) ≫ _
  rw [component_comp, assoc]

end Yoneda

section Graded

omit [BraidedCategory V] [EnrichedCategory V C] in
/-- Uncurrying the internal composite of two transposes composes the uncurried maps. -/
theorem uncurry_tensorHom_eComp {X Y W K L : V} (f : K ⟶ (ihom X).obj Y)
    (f' : L ⟶ (ihom Y).obj W) :
    MonoidalClosed.uncurry ((f ⊗ₘ f') ≫ eComp V X Y W) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry f' := by
  change MonoidalClosed.uncurry ((f ⊗ₘ f') ≫ MonoidalClosed.comp X Y W) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    comp_whiskerRight, whisker_exchange_assoc]
  rfl

omit [MonoidalClosed V] [EnrichedCategory V C] in
private theorem hexagon_comp {A B H K D : V} (u : A ⊗ K ⟶ B) (a : H ⊗ B ⟶ D) :
    (α_ A K H).inv ≫ u ▷ H ≫ (β_ B H).hom ≫ a =
      A ◁ (β_ K H).hom ≫ (α_ A H K).inv ≫ (β_ A H).hom ▷ K ≫ (α_ H A K).hom ≫ H ◁ u ≫ a := by
  simp only [braiding_naturality_left_assoc, braiding_tensor_left_hom, assoc,
    Iso.inv_hom_id_assoc]

/-- The naturality square of a `K`-graded transformation of presheaves, written with the
actions: `(Map(x, y) ⊗ P y) ⊗ K ⟶ Q x`. -/
theorem gradedNaturality_iff {P Q : EnrichedPresheaf V C} {K : V}
    (f : ∀ x : C, K ⟶ (ihom (P.toEnrichedFunctor.obj (op x))).obj (Q.toEnrichedFunctor.obj (op x)))
    (x y : C) :
    (β_ K (op y ⟶[V] op x)).hom ≫ (P.toEnrichedFunctor.map (op y) (op x) ⊗ₘ f x) ≫
        eComp V (P.toEnrichedFunctor.obj (op y)) (P.toEnrichedFunctor.obj (op x))
          (Q.toEnrichedFunctor.obj (op x)) =
      (f y ⊗ₘ Q.toEnrichedFunctor.map (op y) (op x)) ≫
        eComp V (P.toEnrichedFunctor.obj (op y)) (Q.toEnrichedFunctor.obj (op y))
          (Q.toEnrichedFunctor.obj (op x)) ↔
      act P x y ▷ K ≫ MonoidalClosed.uncurry (f x) =
        (α_ _ _ _).hom ≫ (x ⟶[V] y) ◁ MonoidalClosed.uncurry (f y) ≫ act Q x y := by
  have hP : MonoidalClosed.uncurry (P.toEnrichedFunctor.map (op y) (op x)) =
      (β_ (P.toEnrichedFunctor.obj (op y)) (op y ⟶[V] op x)).hom ≫ act P x y := by
    rw [act_eq]
    exact (Iso.hom_inv_id_assoc _ _).symm
  have hQ : MonoidalClosed.uncurry (Q.toEnrichedFunctor.map (op y) (op x)) =
      (β_ (Q.toEnrichedFunctor.obj (op y)) (op y ⟶[V] op x)).hom ≫ act Q x y := by
    rw [act_eq]
    exact (Iso.hom_inv_id_assoc _ _).symm
  rw [← MonoidalClosed.uncurry_injective.eq_iff, MonoidalClosed.uncurry_natural_left,
    uncurry_tensorHom_eComp, uncurry_tensorHom_eComp, hP, hQ, hexagon_comp,
    comp_whiskerRight_assoc]
  rw [cancel_epi, cancel_epi, cancel_epi]
  exact Iff.rfl

end Graded

section Coefficients

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M] (g : EnrichedFunctor V C M)

/-- The contravariant action on `x ↦ Map(g x, Z)` by precomposition with the action of `g`. -/
@[simps]
def coefficientAction (Z : M) : ContravariantHomAction V C where
  obj x := g.obj x ⟶[V] Z
  act x y := g.map x y ▷ _ ≫ eComp V (g.obj x) (g.obj y) Z
  id_act x := by
    rw [← comp_whiskerRight_assoc, g.map_id, ← cancel_epi (λ_ _).inv, e_id_comp, Iso.inv_hom_id]
  comp_act x y z := by
    rw [← comp_whiskerRight_assoc, g.map_comp, comp_whiskerRight_assoc, tensorHom_def,
      comp_whiskerRight_assoc, ← e_assoc', associator_naturality_middle_assoc,
      associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]

/-- The right adjoint `R_g Z = Map(g -, Z)` as an enriched presheaf. -/
def coefficientPresheaf (Z : M) : EnrichedPresheaf V C :=
  of (contravariantHomActionEquiv.symm (coefficientAction g Z))

theorem act_coefficientPresheaf (Z : M) (x y : C) :
    act (coefficientPresheaf g Z) x y = g.map x y ▷ _ ≫ eComp V (g.obj x) (g.obj y) Z := by
  rw [act_eq]
  change (β_ (g.obj y ⟶[V] Z) (x ⟶[V] y)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry
    ((β_ (g.obj y ⟶[V] Z) (x ⟶[V] y)).hom ≫ (coefficientAction g Z).act x y)) = _
  rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
  rfl

/-- The map of presheaves `Map(g -, Z) ⟶ Map(g -, Z')` given by postcomposition. -/
def coefficientMap {Z Z' : M} (f : Z ⟶ Z') : coefficientPresheaf g Z ⟶ coefficientPresheaf g Z' :=
  homOfActs (fun x ↦ eHomWhiskerLeft V (g.obj x) f) (fun x y ↦ by
    rw [act_coefficientPresheaf, act_coefficientPresheaf, assoc, eComp_eHomWhiskerLeft]
    erw [whisker_exchange_assoc]
    rfl)

@[simp]
theorem component_coefficientMap {Z Z' : M} (f : Z ⟶ Z') (x : C) :
    component (coefficientMap g f) (op x) = eHomWhiskerLeft V (g.obj x) f :=
  component_homOfActs _ _ _

/-- The right adjoint `R_g : M ⥤ Fun(Cᵒᵖ, V)`, `Z ↦ Map(g -, Z)`. -/
def coefficientFunctor : M ⥤ EnrichedPresheaf V C where
  obj := coefficientPresheaf g
  map := coefficientMap g
  map_id Z := ordinaryComponent_ext fun x ↦ by
    rw [component_coefficientMap, eHomWhiskerLeft_id, component_id]
    rfl
  map_comp f f' := ordinaryComponent_ext fun x ↦ by
    rw [component_coefficientMap, component_comp, component_coefficientMap,
      component_coefficientMap, eHomWhiskerLeft_comp]

end Coefficients

section Realization

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M]
  (T : EnrichedTensors V M) (g : EnrichedFunctor V C M)

omit [BraidedCategory V] [MonoidalClosed V] in
theorem homEquiv_tensorParameter_map {X : M} {K L : V} {Z : M} (k : K ⟶ L)
    (f : T.tensor X L ⟶ Z) :
    T.homEquiv X K Z ((T.tensorParameter X).map k ≫ f) = k ≫ T.homEquiv X L Z f := by
  rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.homEquiv_apply, eHomWhiskerLeft_comp,
    EnrichedTensors.unit_tensorParameter_map_assoc]

/-- The transpose of `Map(x, y) ⊗ K ⟶ Map(g x, g y) ⊗ Map(g y, T(g y, K)) ⟶ Map(g x, T(g y, K))`.
It moves the Hom object of the index into the coefficient. -/
def coefficientTransport (x y : C) (K : V) :
    T.tensor (g.obj x) ((x ⟶[V] y) ⊗ K) ⟶ T.tensor (g.obj y) K :=
  (T.homEquiv _ _ _).symm ((g.map x y ⊗ₘ T.unit (g.obj y) K) ≫ eComp V _ _ _)

omit [BraidedCategory V] [MonoidalClosed V] in
theorem homEquiv_coefficientTransport (x y : C) (K : V) {Z : M} (f : T.tensor (g.obj y) K ⟶ Z) :
    T.homEquiv _ _ Z (coefficientTransport T g x y K ≫ f) =
      (x ⟶[V] y) ◁ T.homEquiv _ _ Z f ≫ g.map x y ▷ _ ≫ eComp V _ _ Z := by
  rw [EnrichedTensors.homEquiv_apply, eHomWhiskerLeft_comp, ← assoc,
    ← EnrichedTensors.homEquiv_apply, coefficientTransport, Equiv.apply_symm_apply, assoc,
    eComp_eHomWhiskerLeft, tensorHom_def', assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← EnrichedTensors.homEquiv_apply]

variable [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

/-- The coproduct `∐_x T(g x, P x)` of the generating summands. -/
abbrev generators (P : EnrichedPresheaf V C) : M :=
  ∐ fun x : C ↦ T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x))

/-- The coproduct `∐_{(x, y)} T(g x, Map(x, y) ⊗ P y)` of the relation summands. -/
abbrev relations (P : EnrichedPresheaf V C) : M :=
  ∐ fun p : C × C ↦ T.tensor (g.obj p.1) ((p.1 ⟶[V] p.2) ⊗ P.toEnrichedFunctor.obj (op p.2))

/-- The leg given by the action of the presheaf. -/
def actionLeg (P : EnrichedPresheaf V C) : relations T g P ⟶ generators T g P :=
  Sigma.desc fun p ↦ (T.tensorParameter (g.obj p.1)).map (act P p.1 p.2) ≫
    Sigma.ι (fun x : C ↦ T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x))) p.1

/-- The leg given by the action of the enriched functor `g`. -/
def coefficientLeg (P : EnrichedPresheaf V C) : relations T g P ⟶ generators T g P :=
  Sigma.desc fun p ↦ coefficientTransport T g p.1 p.2 _ ≫
    Sigma.ι (fun x : C ↦ T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x))) p.2

/-- The weighted realization `L_g P`, the coequalizer of the two legs. -/
def realization (P : EnrichedPresheaf V C) : M :=
  coequalizer (actionLeg T g P) (coefficientLeg T g P)

/-- The summand `T(g x, P x) ⟶ L_g P`. -/
def summand (P : EnrichedPresheaf V C) (x : C) :
    T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x)) ⟶ realization T g P :=
  Sigma.ι (fun x : C ↦ T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x))) x ≫
    coequalizer.π _ _

/-- The coend relation on the summand `T(g x, Map(x, y) ⊗ P y)`. -/
@[reassoc]
theorem balance (P : EnrichedPresheaf V C) (x y : C) :
    (T.tensorParameter (g.obj x)).map (act P x y) ≫ summand T g P x =
      coefficientTransport T g x y _ ≫ summand T g P y := by
  have h := Sigma.ι (fun p : C × C ↦ T.tensor (g.obj p.1)
    ((p.1 ⟶[V] p.2) ⊗ P.toEnrichedFunctor.obj (op p.2))) (x, y) ≫=
      coequalizer.condition (actionLeg T g P) (coefficientLeg T g P)
  simpa only [actionLeg, coefficientLeg, summand, Sigma.ι_comp_desc_assoc, assoc] using h

@[ext]
theorem realization_hom_ext {P : EnrichedPresheaf V C} {Z : M} {f f' : realization T g P ⟶ Z}
    (h : ∀ x, summand T g P x ≫ f = summand T g P x ≫ f') : f = f' := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro x
  simpa only [summand, assoc] using h x

/-- The maps out of the realization: compatible families `P x ⟶ Map(g x, Z)`. -/
def homEquiv (P : EnrichedPresheaf V C) (Z : M) :
    (realization T g P ⟶ Z) ≃ (P ⟶ (coefficientFunctor g).obj Z) where
  toFun f := homOfActs (fun x ↦ T.homEquiv _ _ _ (summand T g P x ≫ f)) (fun x y ↦ by
    change _ = _ ≫ act (coefficientPresheaf g Z) x y
    rw [← homEquiv_tensorParameter_map, balance_assoc, homEquiv_coefficientTransport,
      act_coefficientPresheaf])
  invFun φ := coequalizer.desc
    (Sigma.desc fun x ↦ (T.homEquiv _ _ _).symm (component φ (op x))) (by
      apply Sigma.hom_ext
      rintro ⟨x, y⟩
      simp only [actionLeg, coefficientLeg, Sigma.ι_comp_desc_assoc, assoc, Sigma.ι_comp_desc]
      apply (T.homEquiv _ _ _).injective
      rw [homEquiv_tensorParameter_map, homEquiv_coefficientTransport, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, act_component]
      erw [act_coefficientPresheaf])
  left_inv f := by
    ext x
    simp only [summand, assoc, coequalizer.π_desc, Sigma.ι_comp_desc, component_homOfActs,
      Equiv.symm_apply_apply]
  right_inv φ := by
    apply ordinaryComponent_ext
    rintro ⟨x⟩
    dsimp only
    rw [component_homOfActs]
    simp only [summand, assoc, coequalizer.π_desc, Sigma.ι_comp_desc, Equiv.apply_symm_apply]

@[reassoc (attr := simp)]
theorem summand_homEquiv_symm (P : EnrichedPresheaf V C) {Z : M}
    (φ : P ⟶ (coefficientFunctor g).obj Z) (x : C) :
    summand T g P x ≫ (homEquiv T g P Z).symm φ = (T.homEquiv _ _ _).symm (component φ (op x)) := by
  simp only [homEquiv, Equiv.coe_fn_symm_mk, summand, assoc, coequalizer.π_desc, Sigma.ι_comp_desc]

@[simp]
theorem component_homEquiv (P : EnrichedPresheaf V C) {Z : M} (f : realization T g P ⟶ Z)
    (x : C) : component (homEquiv T g P Z f) (op x) = T.homEquiv _ _ _ (summand T g P x ≫ f) := by
  simp only [homEquiv, Equiv.coe_fn_mk, component_homOfActs]

theorem homEquiv_naturality (P : EnrichedPresheaf V C) (Z Z' : M) (k : Z ⟶ Z')
    (f : realization T g P ⟶ Z) :
    homEquiv T g P Z' (f ≫ k) = homEquiv T g P Z f ≫ (coefficientFunctor g).map k := by
  apply ordinaryComponent_ext
  rintro ⟨x⟩
  change _ = component (_ ≫ coefficientMap g k) (op x)
  rw [component_comp, component_homEquiv, component_homEquiv, component_coefficientMap, ← assoc,
    T.homEquiv_naturality]
  rfl

/-- The weighted realization functor `L_g`. -/
def realizationFunctor : EnrichedPresheaf V C ⥤ M :=
  Adjunction.leftAdjointOfEquiv (G := coefficientFunctor g) (homEquiv T g)
    (fun P Z Z' k f ↦ homEquiv_naturality T g P Z Z' k f)

/-- **The weighted realization adjunction** `L_g ⊣ R_g`. -/
def realizationAdjunction : realizationFunctor T g ⊣ coefficientFunctor g :=
  Adjunction.adjunctionOfEquivLeft (G := coefficientFunctor g) (homEquiv T g)
    (fun P Z Z' k f ↦ homEquiv_naturality T g P Z Z' k f)

theorem realizationFunctor_obj (P : EnrichedPresheaf V C) :
    (realizationFunctor T g).obj P = realization T g P := rfl

/-- `L_g` acts on a map of presheaves through the same summands. -/
@[reassoc]
theorem summand_realizationFunctor_map {P Q : EnrichedPresheaf V C} (f : P ⟶ Q) (x : C) :
    summand T g P x ≫ (realizationFunctor T g).map f =
      (T.tensorParameter (g.obj x)).map (component f (op x)) ≫ summand T g Q x := by
  change summand T g P x ≫ (homEquiv T g P _).symm (f ≫ homEquiv T g Q _ (𝟙 _)) = _
  rw [summand_homEquiv_symm, component_comp, component_homEquiv, comp_id,
    Equiv.symm_apply_eq, homEquiv_tensorParameter_map]

section Representable

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
theorem eHomEquiv_symm_comp {X Y Z : M} (η : 𝟙_ V ⟶ (X ⟶[V] Y)) (k : Y ⟶ Z) :
    (eHomEquiv V).symm (η ≫ eHomWhiskerLeft V X k) = (eHomEquiv V).symm η ≫ k := by
  rw [Equiv.symm_apply_eq, eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply]

/-- Maps out of `L_g (Map(-, c))` are maps out of `g c`. -/
def representableHomEquiv (c : C) (Z : M) :
    (realization T g (representable c) ⟶ Z) ≃ (g.obj c ⟶ Z) :=
  (homEquiv T g _ Z).trans ((yonedaEquiv c _).trans (eHomEquiv V).symm)

theorem representableHomEquiv_naturality (c : C) {Z Z' : M} (f : realization T g (representable c) ⟶ Z)
    (k : Z ⟶ Z') : representableHomEquiv T g c Z' (f ≫ k) = representableHomEquiv T g c Z f ≫ k := by
  simp only [representableHomEquiv, Equiv.trans_apply]
  rw [homEquiv_naturality, yonedaEquiv_comp]
  erw [component_coefficientMap]
  exact eHomEquiv_symm_comp _ k

/-- **The representable receiver**: `L_g (Map(-, c)) ≅ g c`. -/
def realizationRepresentableIso (c : C) : realization T g (representable c) ≅ g.obj c where
  hom := (representableHomEquiv T g c _).symm (𝟙 _)
  inv := representableHomEquiv T g c _ (𝟙 _)
  hom_inv_id := by
    apply (representableHomEquiv T g c _).injective
    rw [representableHomEquiv_naturality, Equiv.apply_symm_apply, id_comp]
  inv_hom_id := by
    rw [← representableHomEquiv_naturality, id_comp, Equiv.apply_symm_apply]

/-- On the summand at `d`, the comparison `L_g (Map(-, c)) ⟶ g c` is the transpose of the action
`Map(d, c) ⟶ Map(g d, g c)` of `g`. -/
theorem summand_realizationRepresentableIso_hom (c d : C) :
    summand T g (representable c) d ≫ (realizationRepresentableIso T g c).hom =
      (T.homEquiv _ _ _).symm (g.map d c) := by
  change summand T g (representable c) d ≫ (homEquiv T g _ _).symm
    ((yonedaEquiv c _).symm (eHomEquiv V (𝟙 _))) = _
  rw [summand_homEquiv_symm, component_yonedaEquiv_symm, yonedaComponent, eHomEquiv_id]
  change (T.homEquiv _ _ _).symm ((ρ_ _).inv ≫ _ ◁ eId V (g.obj c) ≫
    act (coefficientPresheaf g (g.obj c)) d c) = _
  rw [act_coefficientPresheaf, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
    e_comp_id, comp_id]

/-- The inverse comparison is the summand at `c` applied to the identity of `c`. -/
theorem realizationRepresentableIso_inv (c : C) :
    (realizationRepresentableIso T g c).inv =
      (eHomEquiv V).symm (eId V c ≫ T.unit (g.obj c) (c ⟶[V] c)) ≫
        summand T g (representable c) c := by
  change (eHomEquiv V).symm (yonedaEquiv c _ (homEquiv T g _ _ (𝟙 _))) = _
  rw [Equiv.symm_apply_eq, eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply]
  change eId V c ≫ component (homEquiv T g (representable c) (realization T g (representable c))
    (𝟙 _)) (op c) = _
  rw [component_homEquiv, comp_id, EnrichedTensors.homEquiv_apply, assoc]
  rfl

end Representable

section EnrichedHom

/-! ### The enriched Hom objects

For every `K` in `V`, maps `K ⟶ Map(L_g P, Z)` correspond to `K`-graded transformations
`P ⟶ R_g Z`. The correspondence restricts along each summand and transposes with the given
tensor. Its inverse uses the given cotensors. -/

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
theorem equiv_tensorParameter_map {X Y : M} {K K' L : V} (k : K ⟶ K')
    (f : L ⟶ (T.tensor X K' ⟶[V] Y)) :
    T.equiv X (f ≫ eHomWhiskerRight V ((T.tensorParameter X).map k) Y) = k ▷ L ≫ T.equiv X f := by
  rw [EnrichedTensors.equiv_precomp, EnrichedTensors.homEquiv_apply,
    EnrichedTensors.unit_tensorParameter_map, EnrichedTensors.equiv_apply, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, id_comp]

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
theorem equiv_coefficientTransport (x y : C) {K L : V} {Z : M}
    (f : L ⟶ (T.tensor (g.obj y) K ⟶[V] Z)) :
    T.equiv (g.obj x) (f ≫ eHomWhiskerRight V (coefficientTransport T g x y K) Z) =
      (α_ _ _ _).hom ≫ (g.map x y ⊗ₘ T.equiv (g.obj y) f) ≫ eComp V _ _ _ := by
  rw [EnrichedTensors.equiv_precomp, coefficientTransport, Equiv.apply_symm_apply,
    EnrichedTensors.equiv_apply]
  conv_lhs => rw [← comp_id f, ← tensorHom_comp_tensorHom_assoc, tensorHom_id, ← e_assoc',
    associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id]

variable {T g} in
/-- The restriction of `φ : K ⟶ Map(L_g P, Z)` to the summand at `x`, transposed to
`P x ⊗ K ⟶ Map(g x, Z)`. -/
def transposeComponent {P : EnrichedPresheaf V C} {K : V} {Z : M}
    (φ : K ⟶ (realization T g P ⟶[V] Z)) (x : C) :
    P.toEnrichedFunctor.obj (op x) ⊗ K ⟶ (g.obj x ⟶[V] Z) :=
  T.equiv (g.obj x) (φ ≫ eHomWhiskerRight V (summand T g P x) Z)

theorem transposeComponent_act {P : EnrichedPresheaf V C} {K : V} {Z : M}
    (φ : K ⟶ (realization T g P ⟶[V] Z)) (x y : C) :
    act P x y ▷ K ≫ transposeComponent φ x =
      (α_ _ _ _).hom ≫ (x ⟶[V] y) ◁ transposeComponent φ y ≫
        act ((coefficientFunctor g).obj Z) x y := by
  rw [transposeComponent, ← equiv_tensorParameter_map, assoc, ← eHomWhiskerRight_comp, balance,
    eHomWhiskerRight_comp, ← assoc, equiv_coefficientTransport, tensorHom_def']
  erw [act_coefficientPresheaf]
  simp only [assoc, transposeComponent]

theorem transposeComponent_comp {P : EnrichedPresheaf V C} {K K' : V} {Z : M} (k : K' ⟶ K)
    (φ : K ⟶ (realization T g P ⟶[V] Z)) (x : C) :
    transposeComponent (k ≫ φ) x = _ ◁ k ≫ transposeComponent φ x := by
  rw [transposeComponent, transposeComponent, assoc, EnrichedTensors.equiv_natural_parameter]

variable {T g} in
/-- The `K`-graded transformation `P ⟶ R_g Z` given by `φ : K ⟶ Map(L_g P, Z)`. -/
def transpose {P : EnrichedPresheaf V C} {K : V} {Z : M} (φ : K ⟶ (realization T g P ⟶[V] Z)) :
    GradedNatTrans ((Center.ofBraided V).obj K) P.toEnrichedFunctor
      ((coefficientFunctor g).obj Z).toEnrichedFunctor where
  app x := MonoidalClosed.curry (transposeComponent φ x.unop)
  naturality x y := (gradedNaturality_iff (P := P) (Q := (coefficientFunctor g).obj Z) (K := K)
    (fun z ↦ MonoidalClosed.curry (transposeComponent φ z)) y.unop x.unop).2 (by
      simp only [MonoidalClosed.uncurry_curry]
      exact transposeComponent_act T g φ y.unop x.unop)

variable (S : EnrichedCotensors V M)

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
/-- The cotensor bijection `(X ⟶ Z^K) ≃ (K ⟶ Map(X, Z))`. -/
def cotensorEquiv (Z : M) (K : V) (X : M) : (X ⟶ S.cotensor Z K) ≃ (K ⟶ (X ⟶[V] Z)) :=
  Quiver.Hom.opEquiv.trans (S.homEquiv Z K (op X))

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
theorem cotensorEquiv_apply {Z : M} {K : V} {X : M} (h : X ⟶ S.cotensor Z K) :
    cotensorEquiv S Z K X h = S.counit Z K ≫ eHomWhiskerRight V h Z :=
  S.homEquiv_apply Z K h.op

omit [BraidedCategory V] [MonoidalClosed V] [HasColimitsOfShape (Discrete C) M]
  [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M] in
theorem cotensorEquiv_comp {Z : M} {K : V} {X X' : M} (f : X' ⟶ X) (h : X ⟶ S.cotensor Z K) :
    cotensorEquiv S Z K X' (f ≫ h) = cotensorEquiv S Z K X h ≫ eHomWhiskerRight V f Z := by
  rw [cotensorEquiv_apply, cotensorEquiv_apply, eHomWhiskerRight_comp, assoc]

include S in
theorem transpose_injective {P : EnrichedPresheaf V C} {K : V} {Z : M} :
    Function.Injective (transpose (T := T) (g := g) (P := P) (K := K) (Z := Z)) := by
  intro φ φ' h
  obtain ⟨c, rfl⟩ := (cotensorEquiv S Z K _).surjective φ
  obtain ⟨c', rfl⟩ := (cotensorEquiv S Z K _).surjective φ'
  congr 1
  ext x
  apply (cotensorEquiv S Z K _).injective
  apply (T.equiv (g.obj x)).injective
  have hx := congrArg (fun η : GradedNatTrans _ _ _ ↦ MonoidalClosed.uncurry (η.app (op x))) h
  simp only [transpose, MonoidalClosed.uncurry_curry, transposeComponent] at hx
  rw [cotensorEquiv_comp, cotensorEquiv_comp]
  exact hx

include S in
theorem transpose_surjective {P : EnrichedPresheaf V C} {K : V} {Z : M} :
    Function.Surjective (transpose (T := T) (g := g) (P := P) (K := K) (Z := Z)) := by
  intro η
  let χ (x : C) : K ⟶ (T.tensor (g.obj x) (P.toEnrichedFunctor.obj (op x)) ⟶[V] Z) :=
    (T.equiv (g.obj x)).symm (MonoidalClosed.uncurry (η.app (op x)))
  have hη (x y : C) := (gradedNaturality_iff (P := P) (Q := (coefficientFunctor g).obj Z) (K := K)
    (fun z ↦ η.app (op z)) x y).1 (η.naturality (op y) (op x))
  let c : realization T g P ⟶ S.cotensor Z K := coequalizer.desc
    (Sigma.desc fun x ↦ (cotensorEquiv S Z K _).symm (χ x)) (by
      apply Sigma.hom_ext
      rintro ⟨x, y⟩
      simp only [actionLeg, coefficientLeg, Sigma.ι_comp_desc_assoc, assoc, Sigma.ι_comp_desc]
      apply (cotensorEquiv S Z K _).injective
      apply (T.equiv (g.obj x)).injective
      rw [cotensorEquiv_comp, cotensorEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [equiv_tensorParameter_map, equiv_coefficientTransport]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine (hη x y).trans ?_
      erw [act_coefficientPresheaf]
      rw [tensorHom_def', assoc])
  have hc (x : C) : summand T g P x ≫ c = (cotensorEquiv S Z K _).symm (χ x) := by
    simp only [c, summand, assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  refine ⟨cotensorEquiv S Z K _ c, GradedNatTrans.ext (funext fun x ↦ ?_)⟩
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (MonoidalClosed.curry (transposeComponent _ x.unop)) = _
  rw [MonoidalClosed.uncurry_curry, transposeComponent]
  erw [← cotensorEquiv_comp]
  rw [hc]
  erw [Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

variable [HasLimitsOfShape (Discrete Cᵒᵖ) V] [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V]
  [HasEqualizers V]

/-- Maps `K ⟶ Map(L_g P, Z)` are maps `K ⟶ Map(P, R_g Z)` into the end of presheaves. -/
def enrichedHomEquiv (P : EnrichedPresheaf V C) (Z : M) (K : V) :
    (K ⟶ (realization T g P ⟶[V] Z)) ≃ (K ⟶ (P ⟶[V] (coefficientFunctor g).obj Z)) :=
  (Equiv.ofBijective transpose ⟨transpose_injective T g S, transpose_surjective T g S⟩).trans
    (diagramEnrichedHomEquiv _ _ K).symm

@[reassoc (attr := simp)]
theorem enrichedHomEquiv_projection (P : EnrichedPresheaf V C) (Z : M) {K : V}
    (φ : K ⟶ (realization T g P ⟶[V] Z)) (x : C) :
    enrichedHomEquiv T g S P Z K φ ≫ diagramEnrichedHomProjection _ _ (op x) =
      MonoidalClosed.curry (transposeComponent φ x) :=
  diagramEnrichedHomEquiv_symm_projection _ _

theorem enrichedHomEquiv_comp (P : EnrichedPresheaf V C) (Z : M) {K K' : V} (k : K' ⟶ K)
    (φ : K ⟶ (realization T g P ⟶[V] Z)) :
    enrichedHomEquiv T g S P Z K' (k ≫ φ) = k ≫ enrichedHomEquiv T g S P Z K φ := by
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [enrichedHomEquiv_projection, assoc, enrichedHomEquiv_projection, transposeComponent_comp,
    MonoidalClosed.curry_natural_left]

/-- **The enriched Hom objects of the weighted realization adjunction**:
`Map(L_g P, Z) ≅ Map(P, R_g Z)`, the latter the end of presheaves. -/
def enrichedHomIso (P : EnrichedPresheaf V C) (Z : M) :
    (realization T g P ⟶[V] Z) ≅ (P ⟶[V] (coefficientFunctor g).obj Z) where
  hom := enrichedHomEquiv T g S P Z _ (𝟙 _)
  inv := (enrichedHomEquiv T g S P Z _).symm (𝟙 _)
  hom_inv_id := by
    apply (enrichedHomEquiv T g S P Z _).injective
    rw [enrichedHomEquiv_comp, Equiv.apply_symm_apply, comp_id]
  inv_hom_id := by
    rw [← enrichedHomEquiv_comp, comp_id, Equiv.apply_symm_apply]

/-- The isomorphism of enriched Homs induces `enrichedHomEquiv` on generalized elements. -/
theorem comp_enrichedHomIso_hom (P : EnrichedPresheaf V C) (Z : M) {K : V}
    (φ : K ⟶ (realization T g P ⟶[V] Z)) :
    φ ≫ (enrichedHomIso T g S P Z).hom = enrichedHomEquiv T g S P Z K φ := by
  rw [enrichedHomIso, ← enrichedHomEquiv_comp, comp_id]

/-- On unit-graded elements, the isomorphism of enriched Homs is the ordinary adjunction. -/
theorem eHomEquiv_homEquiv (P : EnrichedPresheaf V C) (Z : M) (f : realization T g P ⟶ Z) :
    eHomEquiv V f ≫ (enrichedHomIso T g S P Z).hom = eHomEquiv V (homEquiv T g P Z f) := by
  rw [comp_enrichedHomIso_hom]
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [enrichedHomEquiv_projection, diagram_eHomEquiv_π, component_homEquiv, transposeComponent,
    ← eHomEquiv_comp_eHomWhiskerRight]
  change _ = MonoidalClosed.curry ((ρ_ _).hom ≫ ((ρ_ _).inv ≫
    T.equiv (g.obj x) (eHomEquiv V (summand T g P x ≫ f))))
  rw [Iso.hom_inv_id_assoc]

@[reassoc]
theorem enrichedHomIso_hom_projection (P : EnrichedPresheaf V C) (Z : M) (x : C) :
    (enrichedHomIso T g S P Z).hom ≫ diagramEnrichedHomProjection _ _ (op x) =
      MonoidalClosed.curry (T.equiv (g.obj x) (eHomWhiskerRight V (summand T g P x) Z)) := by
  rw [enrichedHomIso, enrichedHomEquiv_projection, transposeComponent, id_comp]

/-- The isomorphism of enriched Homs is natural in the target. -/
theorem enrichedHomIso_hom_naturality_right (P : EnrichedPresheaf V C) {Z Z' : M} (k : Z ⟶ Z') :
    (enrichedHomIso T g S P Z).hom ≫ eHomWhiskerLeft V P ((coefficientFunctor g).map k) =
      eHomWhiskerLeft V (realization T g P) k ≫ (enrichedHomIso T g S P Z').hom := by
  rw [comp_enrichedHomIso_hom]
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [assoc, diagram_whiskerLeft_π, enrichedHomIso_hom_projection_assoc,
    enrichedHomEquiv_projection, transposeComponent]
  erw [component_coefficientMap]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    ← MonoidalClosed.curry_natural_right, ← EnrichedTensors.equiv_postcomp, eHom_whisker_exchange]

/-- The isomorphism of enriched Homs is natural in the presheaf. -/
theorem enrichedHomIso_hom_naturality_left {P P' : EnrichedPresheaf V C} (u : P' ⟶ P) (Z : M) :
    (enrichedHomIso T g S P Z).hom ≫ eHomWhiskerRight V u ((coefficientFunctor g).obj Z) =
      eHomWhiskerRight V ((realizationFunctor T g).map u) Z ≫
        (enrichedHomIso T g S P' Z).hom := by
  rw [comp_enrichedHomIso_hom]
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [assoc, diagram_whiskerRight_π, enrichedHomIso_hom_projection_assoc]
  erw [enrichedHomEquiv_projection]
  rw [transposeComponent, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  erw [MonoidalClosed.curry_pre_app]
  rw [← eHomWhiskerRight_comp, summand_realizationFunctor_map, eHomWhiskerRight_comp]
  erw [equiv_tensorParameter_map]

end EnrichedHom

end Realization

end HigherToposTheory.EnrichedPresheafWeightedRealization
