module

public import HigherToposTheory.Chapter1.ClosedSelfEnrichment
public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

import all HigherToposTheory.Chapter1.EnrichedDiagramFree
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations

/-!
# Represented Hom tests for enriched homotopy right Kan extensions

[HTT Proposition A.3.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=894),
April 2017, printed pp. 876–877. The criterion works with any supplied right adjoints
to the literal enriched restriction functors. The pointwise tensor and Hom adjunctions
identify the right Kan comparison after applying represented Hom. The canonical
right adjoints are the separate construction of HTT Proposition A.3.3.7.
-/

@[expose] public section

open CategoryTheory Category Limits MorphismProperty MonoidalCategory MonoidalClosed
  HomotopicalAlgebra
open scoped MonoidalClosed

universe v u h a c d

namespace HigherToposTheory.EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {C : Type c} [EnrichedCategory V C] {D : Type d} [EnrichedCategory V D]

@[reassoc]
private theorem uncurry_def {X Y K : V} (f : K ⟶ (ihom X).obj Y) :
    uncurry f = (X ◁ f) ≫ (ihom.ev X).app Y :=
  uncurry_eq f

private theorem uncurry_self_identity (K : V) :
    uncurry (eId V K) = (ρ_ K).hom :=
  uncurry_curry _

private theorem uncurry_self_comp {X Y Z K L : V}
    (f : K ⟶ (ihom X).obj Y) (g : L ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ eComp V X Y Z) =
      (α_ X K L).inv ≫ (uncurry f ▷ L) ≫ uncurry g := by
  rw [uncurry_natural_left, enrichedCategorySelf_comp, comp_eq, uncurry_curry,
    compTranspose_eq, ← id_tensorHom, associator_inv_naturality_assoc]
  rw [tensorHom_def_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  simp only [id_tensorHom, uncurry_eq, Functor.id_obj]

def representedHomEnriched (a : A) : EnrichedFunctor V A V where
  obj X := a ⟶[V] X
  map X Y := curry (eComp V a X Y)
  map_id X := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_self_identity]
    simpa only [Category.comp_id] using (Iso.inv_comp_eq _).1 (e_comp_id V a X)
  map_comp X Y Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_self_comp, uncurry_curry, uncurry_curry]
    exact (e_assoc V a X Y Z).symm

def pointwiseTensorAction (T : EnrichedTensors V A) (a : A) (K L : V) :
    (ihom K).obj L ⟶ (T.tensor a K ⟶[V] T.tensor a L) :=
  (T.equiv a).symm ((ihom.ev K).app L ≫ T.unit a L)

private theorem equiv_pointwiseTensorAction (T : EnrichedTensors V A) (a : A) (K L : V) :
    T.equiv a (pointwiseTensorAction T a K L) = (ihom.ev K).app L ≫ T.unit a L :=
  (T.equiv a).apply_symm_apply _

def pointwiseTensorEnriched (T : EnrichedTensors V A) (a : A) : EnrichedFunctor V V A where
  obj := T.tensor a
  map := pointwiseTensorAction T a
  map_id K := by
    apply (T.equiv a).injective
    rw [T.equiv_natural_parameter]
    erw [equiv_pointwiseTensorAction]
    rw [T.equiv_apply, tensorHom_def_assoc, ← uncurry_def_assoc, uncurry_self_identity]
    apply (cancel_epi (ρ_ K).inv).1
    rw [Iso.inv_hom_id_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  map_comp K L M := by
    apply (T.equiv a).injective
    rw [T.equiv_natural_parameter, T.equiv_comp]
    erw [equiv_pointwiseTensorAction, equiv_pointwiseTensorAction]
    rw [← uncurry_def_assoc, enrichedCategorySelf_comp, comp_eq, uncurry_curry, compTranspose_eq]
    simp only [Category.assoc]
    congr 1
    have hAction := equiv_pointwiseTensorAction T a L M
    change (T.unit a L ⊗ₘ pointwiseTensorAction T a L M) ≫
      eComp V a (T.tensor a L) (T.tensor a M) = _ at hAction
    rw [← hAction, ← Category.id_comp (pointwiseTensorAction T a L M),
      ← tensorHom_comp_tensorHom_assoc,
      tensorHom_id ((ihom.ev K).app L) ((ihom L).obj M)]
    simp only [Category.id_comp]

private theorem representedHomEnriched_map_underlying (a : A) {X Y : A} (f : X ⟶ Y) :
    eHomEquiv V f ≫ (representedHomEnriched a).map X Y =
      eHomEquiv V ((eCoyoneda V a).map f) := by
  apply uncurry_injective
  change uncurry (eHomEquiv V f ≫ curry (eComp V a X Y)) =
    uncurry (curry ((ρ_ (a ⟶[V] X)).hom ≫ eHomWhiskerLeft V a f))
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  rw [eHomWhiskerLeft, Iso.hom_inv_id_assoc]

private theorem pointwiseTensorEnriched_map_underlying (T : EnrichedTensors V A) (a : A)
    {K L : V} (f : K ⟶ L) :
    eHomEquiv V f ≫ (pointwiseTensorEnriched T a).map K L =
      eHomEquiv V ((T.tensorParameter a).map f) := by
  apply (T.equiv a).injective
  change T.equiv a (curry' f ≫ pointwiseTensorAction T a K L) =
    T.equiv a (eHomEquiv V ((T.tensorParameter a).map f))
  rw [T.equiv_natural_parameter, equiv_pointwiseTensorAction, ← uncurry_def_assoc,
    curry', uncurry_curry]
  have h := T.unit_tensorParameter_map a f
  rw [← T.homEquiv_apply] at h
  change (ρ_ K).inv ≫ T.equiv a (eHomEquiv V ((T.tensorParameter a).map f)) = _ at h
  rw [Iso.inv_comp_eq] at h
  rw [h, Category.assoc]

section Postcompose

variable {B : Type*} [Category* B] [EnrichedOrdinaryCategory V B]

omit [MonoidalClosed V] in
private theorem eHomEquiv_component {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) (x : C) :
    eHomEquiv V (component f x) = (homEquiv P Q f).app x :=
  (eHomEquiv V).apply_symm_apply _

set_option backward.defeqAttrib.useBackward true in
/-- Whisker a represented tensor or Hom diagram using the original enriched components. -/
def postcomposeHomTestMap (F : EnrichedFunctor V A B)
    {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) :
    of (P.toEnrichedFunctor.comp V F) ⟶ of (Q.toEnrichedFunctor.comp V F) :=
  (homEquiv _ _).symm {
    app x := (homEquiv P Q f).app x ≫ F.map _ _
    naturality x y := by
      have hf := (homEquiv P Q f).naturality x y
      change _ ≫ ((P.toEnrichedFunctor.map x y ≫ F.map _ _) ⊗ₘ
        ((homEquiv P Q f).app y ≫ F.map _ _)) ≫ eComp V _ _ _ =
        (((homEquiv P Q f).app x ≫ F.map _ _) ⊗ₘ
          (Q.toEnrichedFunctor.map x y ≫ F.map _ _)) ≫ eComp V _ _ _
      rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
        ← F.map_comp, ← F.map_comp, reassoc_of% hf] }

omit [MonoidalClosed V] in
private theorem eHomEquiv_postcomposeHomTestMap (F : EnrichedFunctor V A B)
    {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) (x : C) :
    eHomEquiv V (component (postcomposeHomTestMap F f) x) =
      eHomEquiv V (component f x) ≫ F.map _ _ := by
  rw [eHomEquiv_component, eHomEquiv_component]
  rfl

/-- Pointwise postcomposition on the category of original enriched diagrams. -/
def postcomposeForHomTest (F : EnrichedFunctor V A B) :
    EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V C B where
  obj P := of (P.toEnrichedFunctor.comp V F)
  map f := postcomposeHomTestMap F f
  map_id P := ordinaryComponent_ext (fun x ↦ by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_postcomposeHomTestMap, component_id, component_id, eHomEquiv_id, eHomEquiv_id]
    exact F.map_id _)
  map_comp {P Q R} f g := ordinaryComponent_ext (fun x ↦ by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_postcomposeHomTestMap, component_comp, component_comp, eHomEquiv_comp,
      eHomEquiv_comp, eHomEquiv_postcomposeHomTestMap, eHomEquiv_postcomposeHomTestMap,
      ← tensorHom_comp_tensorHom_assoc]
    let k := eHomEquiv V (component f x) ⊗ₘ eHomEquiv V (component g x)
    let h := F.map_comp (P.toEnrichedFunctor.obj x) (Q.toEnrichedFunctor.obj x) (R.toEnrichedFunctor.obj x)
    exact (Category.assoc _ _ _).trans (congrArg ((λ_ (𝟙_ V)).inv ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) h))))

omit [MonoidalClosed V] in
private theorem component_postcomposeForHomTest (F : EnrichedFunctor V A B)
    {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) (x : C) :
    eHomEquiv V (component ((postcomposeForHomTest F).map f) x) =
      eHomEquiv V (component f x) ≫ F.map _ _ :=
  eHomEquiv_postcomposeHomTestMap F f x

end Postcompose

/-- The original pointwise diagram tensor by the fixed object `a`. -/
def pointwiseTensor (T : EnrichedTensors V A) (a : A) :
    EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V C A :=
  postcomposeForHomTest (pointwiseTensorEnriched T a)

/-- The represented enriched Hom diagram, on both enriched actions and transformation components. -/
def representedHom (a : A) : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V C V :=
  postcomposeForHomTest (representedHomEnriched a)

@[simp]
theorem component_pointwiseTensor_map (T : EnrichedTensors V A) (a : A)
    {P Q : EnrichedFunctorCategory V C V} (f : P ⟶ Q) (x : C) :
    component ((pointwiseTensor T a).map f) x = (T.tensorParameter a).map (component f x) := by
  apply (eHomEquiv V).injective
  exact (component_postcomposeForHomTest (pointwiseTensorEnriched T a) f x).trans
    (pointwiseTensorEnriched_map_underlying T a (component f x))

@[simp]
theorem component_representedHom_map (a : A)
    {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) (x : C) :
    component ((representedHom a).map f) x = eHomWhiskerLeft V a (component f x) := by
  apply (eHomEquiv V).injective
  exact (component_postcomposeForHomTest (representedHomEnriched a) f x).trans
    (representedHomEnriched_map_underlying a (component f x))

private theorem pointwiseTensorHom_naturality_iff (T : EnrichedTensors V A) (a : A)
    {K L H : V} {X Y : A} (k : H ⟶ (ihom K).obj L) (g : H ⟶ (X ⟶[V] Y))
    (fX : T.tensor a K ⟶ X) (fY : T.tensor a L ⟶ Y) :
    (k ≫ pointwiseTensorAction T a K L) ≫ eHomWhiskerLeft V _ fY =
      g ≫ eHomWhiskerRight V fX Y ↔
    k ≫ (ihom K).map (T.homEquiv a L Y fY) =
      (g ≫ curry (eComp V a X Y)) ≫ (pre (T.homEquiv a K X fX)).app (a ⟶[V] Y) := by
  rw [← (T.equiv a).injective.eq_iff, ← uncurry_injective.eq_iff]
  rw [T.equiv_postcomp, T.equiv_natural_parameter, equiv_pointwiseTensorAction,
    Category.assoc, Category.assoc, ← T.homEquiv_apply a fY, ← uncurry_def_assoc,
    T.equiv_precomp, uncurry_natural_right, uncurry_pre_app, uncurry_natural_left,
    uncurry_curry, tensorHom_def_assoc]

theorem pointwiseTensorDiagram_naturality_iff (T : EnrichedTensors V A) (a : A)
    (P : EnrichedFunctorCategory V C V) (G : EnrichedFunctorCategory V C A)
    (f : ∀ x : C, T.tensor a (P.toEnrichedFunctor.obj x) ⟶ G.toEnrichedFunctor.obj x) (x y : C) :
    ((pointwiseTensor T a).obj P).toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (f y) =
      G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (f x) _ ↔
    P.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _
      (T.homEquiv a _ _ (f y)) =
      ((representedHom a).obj G).toEnrichedFunctor.map x y ≫
        eHomWhiskerRight V (T.homEquiv a _ _ (f x)) _ := by
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  exact pointwiseTensorHom_naturality_iff T a (P.toEnrichedFunctor.map x y)
    (G.toEnrichedFunctor.map x y) (f x) (f y)

def pointwiseTensorHomEquiv (T : EnrichedTensors V A) (a : A)
    (P : EnrichedFunctorCategory V C V) (G : EnrichedFunctorCategory V C A) :
    ((pointwiseTensor T a).obj P ⟶ G) ≃ (P ⟶ (representedHom a).obj G) where
  toFun f := homOfOrdinaryComponents (fun x ↦ T.homEquiv a _ _ (component f x))
    (fun x y ↦ (pointwiseTensorDiagram_naturality_iff T a P G (component f) x y).1
      (component_naturality f x y))
  invFun g := homOfOrdinaryComponents (fun x ↦ (T.homEquiv a _ _).symm (component g x))
    (fun x y ↦ (pointwiseTensorDiagram_naturality_iff T a P G
      (fun z ↦ (T.homEquiv a _ _).symm (component g z)) x y).2 (by
        simpa only [Equiv.apply_symm_apply] using component_naturality g x y))
  left_inv f := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, Equiv.symm_apply_apply])
  right_inv g := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, Equiv.apply_symm_apply])

/-- The fixed-object tensor–Hom adjunction on the original enriched diagrams. -/
def pointwiseTensorHomAdjunction (T : EnrichedTensors V A) (a : A) :
    pointwiseTensor (C := C) T a ⊣ representedHom a :=
  Adjunction.mkOfHomEquiv {
    homEquiv := pointwiseTensorHomEquiv T a
    homEquiv_naturality_left_symm := fun {P P' G} f g ↦ ordinaryComponent_ext (fun x ↦ by
      simp only [pointwiseTensorHomEquiv, Equiv.coe_fn_symm_mk, component_homOfOrdinaryComponents,
        component_comp, component_pointwiseTensor_map]
      have h := (T.tensorParameterAdjunction a).homEquiv_naturality_left_symm
        (component f x) (component g x)
      unfold EnrichedTensors.tensorParameterAdjunction Adjunction.adjunctionOfEquivLeft at h
      rw [Adjunction.mkOfHomEquiv_homEquiv] at h
      exact h)
    homEquiv_naturality_right := fun {P G G'} f g ↦ ordinaryComponent_ext (fun x ↦ by
      simp only [pointwiseTensorHomEquiv, Equiv.coe_fn_mk, component_homOfOrdinaryComponents,
        component_comp, component_representedHom_map]
      exact T.homEquiv_naturality a _ _ _ (component g x) (component f x)) }

@[simp]
theorem component_pointwiseTensorHomAdjunction_homEquiv
    (T : EnrichedTensors V A) (a : A)
    {P : EnrichedFunctorCategory V C V} {G : EnrichedFunctorCategory V C A}
    (f : (pointwiseTensor T a).obj P ⟶ G) (x : C) :
    component ((pointwiseTensorHomAdjunction T a).homEquiv P G f) x =
      T.homEquiv a _ _ (component f x) := by
  rw [pointwiseTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change component (pointwiseTensorHomEquiv T a P G f) x = _
  simp only [pointwiseTensorHomEquiv, Equiv.coe_fn_mk, component_homOfOrdinaryComponents]

section Restriction

variable (A) in
/-- The restriction used in the Hom test is precomposition by the original enriched functor.
The canonical restriction adjunctions can be substituted using the object and component formulas. -/
def homTestRestriction (f : EnrichedFunctor V C D) :
    EnrichedFunctorCategory V D A ⥤ EnrichedFunctorCategory V C A where
  obj F := of (f.comp V F.toEnrichedFunctor)
  map α := homOfOrdinaryComponents (fun x ↦ component α (f.obj x)) (by
    intro x y
    change (f.map x y ≫ _ ) ≫ eHomWhiskerLeft V _ _ =
      (f.map x y ≫ _ ) ≫ eHomWhiskerRight V _ _
    rw [Category.assoc, Category.assoc, component_naturality α]
    rfl)
  map_id F := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_id]
    rfl)
  map_comp α β := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_comp])

omit [MonoidalClosed V] in
@[simp]
theorem component_homTestRestriction_map (f : EnrichedFunctor V C D)
    {F G : EnrichedFunctorCategory V D A} (α : F ⟶ G) (x : C) :
    component ((homTestRestriction A f).map α) x = component α (f.obj x) := by
  unfold homTestRestriction
  rw [component_homOfOrdinaryComponents]

omit [MonoidalClosed V] in
private theorem component_eqToHom {F G : EnrichedFunctorCategory V C A}
    (e : F = G) (x : C) :
    component (eqToHom e) x = eqToHom (congrArg (fun P ↦ P.toEnrichedFunctor.obj x) e) := by
  subst G
  rw [eqToHom_refl, component_id, eqToHom_refl]

theorem tensorRestriction_obj_eq (T : EnrichedTensors V A) (a : A)
    (f : EnrichedFunctor V C D) (P : EnrichedFunctorCategory V D V) :
    ((homTestRestriction V f) ⋙ pointwiseTensor T a).obj P =
      (pointwiseTensor T a ⋙ homTestRestriction A f).obj P := by
  have e : (f.comp V P.toEnrichedFunctor).comp V (pointwiseTensorEnriched T a) =
      f.comp V (P.toEnrichedFunctor.comp V (pointwiseTensorEnriched T a)) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    exact Category.assoc _ _ _
  exact congrArg of e

/-- Tensoring a diagram commutes with literal restriction, with identity components. -/
def tensorRestrictionIso (T : EnrichedTensors V A) (a : A) (f : EnrichedFunctor V C D) :
    homTestRestriction V f ⋙ pointwiseTensor T a ≅ pointwiseTensor T a ⋙ homTestRestriction A f :=
  NatIso.ofComponents (fun P ↦ eqToIso (tensorRestriction_obj_eq T a f P)) (fun {P Q} g ↦
    ordinaryComponent_ext (fun x ↦ by
      simp only [Functor.comp_map, component_comp, component_homTestRestriction_map,
        component_pointwiseTensor_map, eqToIso.hom, component_eqToHom, eqToHom_refl,
        Category.id_comp, Category.comp_id]))

theorem homRestriction_obj_eq (a : A) (f : EnrichedFunctor V C D)
    (F : EnrichedFunctorCategory V D A) :
    (representedHom a ⋙ homTestRestriction V f).obj F =
      (homTestRestriction A f ⋙ representedHom a).obj F := by
  have e : f.comp V (F.toEnrichedFunctor.comp V (representedHomEnriched a)) =
      (f.comp V F.toEnrichedFunctor).comp V (representedHomEnriched a) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    exact (Category.assoc _ _ _).symm
  exact congrArg of e

/-- The represented Hom action commutes with literal restriction. -/
def representedHomRestrictionIso (a : A) (f : EnrichedFunctor V C D) :
    representedHom a ⋙ homTestRestriction V f ≅ homTestRestriction A f ⋙ representedHom a :=
  NatIso.ofComponents (fun F ↦ eqToIso (homRestriction_obj_eq a f F)) (fun {F G} g ↦
    ordinaryComponent_ext (fun x ↦ by
      simp only [Functor.comp_map, component_comp, component_homTestRestriction_map,
        component_representedHom_map, eqToIso.hom, component_eqToHom, eqToHom_refl,
        Category.id_comp, Category.comp_id]))

/-- At every original index object the Hom restriction comparison is the identity. -/
@[simp]
theorem component_representedHomRestrictionIso (a : A) (f : EnrichedFunctor V C D)
    (F : EnrichedFunctorCategory V D A) (x : C) :
    component ((representedHomRestrictionIso a f).hom.app F) x =
      𝟙 (a ⟶[V] F.toEnrichedFunctor.obj (f.obj x)) := by
  change component (eqToHom (homRestriction_obj_eq a f F)) x = _
  rw [component_eqToHom, eqToHom_refl]
  rfl

variable {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
  {S : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
  {f : EnrichedFunctor V C D}

/-- Represented Hom commutes with the supplied right adjoints to the original restrictions.
The comparison is the right mate of the strict tensor restriction comparison. -/
def representedHomKanIso (T : EnrichedTensors V A) (a : A)
    (adjA : homTestRestriction A f ⊣ R) (adjV : homTestRestriction V f ⊣ S) :
    R ⋙ representedHom a ≅ representedHom a ⋙ S :=
  conjugateIsoEquiv ((pointwiseTensorHomAdjunction T a).comp adjA)
    (adjV.comp (pointwiseTensorHomAdjunction T a)) (tensorRestrictionIso T a f)

private theorem homEquiv_comp_conjugate {P Q : Type*} [Category* P] [Category* Q]
    {L₁ L₂ : P ⥤ Q} {R₁ R₂ : Q ⥤ P} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) {X : P} {Y : Q} (g : L₁.obj X ⟶ Y) :
    adj₂.homEquiv X Y (α.app X ≫ g) =
      adj₁.homEquiv X Y g ≫ (conjugateEquiv adj₁ adj₂ α).app Y := by
  apply (adj₂.homEquiv X Y).symm.injective
  rw [Equiv.symm_apply_apply, adj₂.homEquiv_counit, Functor.map_comp, Category.assoc,
    conjugateEquiv_counit, α.naturality_assoc, ← adj₁.homEquiv_counit,
    Equiv.symm_apply_apply]

/-- The right mate identifies the intended transformation after representing by Hom.
This pins down the comparison map on any supplied original transformation. -/
theorem representedHomKanIso_homEquiv (T : EnrichedTensors V A) (a : A)
    (adjA : homTestRestriction A f ⊣ R) (adjV : homTestRestriction V f ⊣ S)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : (homTestRestriction A f).obj G ⟶ F) :
    adjV.homEquiv _ _ ((representedHomRestrictionIso a f).hom.app G ≫ (representedHom a).map η) =
      (representedHom a).map (adjA.homEquiv G F η) ≫ (representedHomKanIso T a adjA adjV).hom.app F := by
  let h := pointwiseTensorHomAdjunction (C := D) T a
  let k := pointwiseTensorHomAdjunction (C := C) T a
  let g := (homTestRestriction A f).map (h.counit.app G) ≫ η
  have hg := homEquiv_comp_conjugate (h.comp adjA) (adjV.comp k)
    (tensorRestrictionIso T a f).hom g
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at hg
  change adjV.homEquiv _ _ (k.homEquiv _ _
      ((tensorRestrictionIso T a f).hom.app ((representedHom a).obj G) ≫ g)) =
    h.homEquiv _ _ (adjA.homEquiv _ _ g) ≫ (representedHomKanIso T a adjA adjV).hom.app F at hg
  have right : h.homEquiv _ _ (adjA.homEquiv _ _ g) =
      (representedHom a).map (adjA.homEquiv G F η) := by
    dsimp only [g]
    rw [adjA.homEquiv_naturality_left, h.homEquiv_naturality_right]
    simp only [Functor.id_obj, ← h.homEquiv_symm_id, Equiv.apply_symm_apply, Category.id_comp]
  have left : k.homEquiv _ _ ((tensorRestrictionIso T a f).hom.app ((representedHom a).obj G) ≫ g) =
      (representedHomRestrictionIso a f).hom.app G ≫ (representedHom a).map η := by
    apply ordinaryComponent_ext
    intro x
    dsimp only [k]
    simp only [component_pointwiseTensorHomAdjunction_homEquiv, component_comp,
      component_homTestRestriction_map, component_representedHom_map, tensorRestrictionIso,
      representedHomRestrictionIso, NatIso.ofComponents_hom_app, eqToIso.hom,
      component_eqToHom, eqToHom_refl, Category.id_comp, g]
    rw [T.homEquiv_naturality]
    have hε := component_pointwiseTensorHomAdjunction_homEquiv T a (h.counit.app G) (f.obj x)
    have hId : h.homEquiv _ G (h.counit.app G) = 𝟙 _ := by
      rw [← h.homEquiv_symm_id, Equiv.apply_symm_apply]
    change component (h.homEquiv _ G (h.counit.app G)) (f.obj x) = _ at hε
    rw [hId, component_id] at hε
    exact (congrArg (fun k ↦ k ≫ eHomWhiskerLeft V a (component η x)) hε.symm).trans (Category.id_comp _)
  rw [left, right] at hg
  exact hg

end Restriction

section Model

variable [ModelCategory V] [ModelCategory A]

local notation "Q[" B "]" => MorphismProperty.Q (weakEquivalences B)

omit [MonoidalClosed V] in
private theorem weakEquivalence_of_bifibrant_representedHom
    (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    {X Y : A} [IsFibrant X] [IsFibrant Y] (g : X ⟶ Y)
    (hg : ∀ (a : A) [IsCofibrant a] [IsFibrant a],
      WeakEquivalence (eHomWhiskerLeft V a g)) : WeakEquivalence g := by
  apply (weakEquivalence_iff_localization_isIso g).2
  apply isIso_of_yoneda_map_bijective
  intro W
  let L := Q[A]
  let I : BifibrantObject A ⥤ _ := BifibrantObject.ι ⋙ L
  let : I.EssSurj := Localization.essSurj I (weakEquivalences (BifibrantObject A))
  let a := I.objPreimage W
  let e : L.obj a.1 ≅ W := I.objObjPreimageIso W
  have hb : Function.Bijective (fun z : L.obj a.1 ⟶ L.obj X ↦ z ≫ L.map g) := by
    let eX := M.unitLocalizedHomEquiv a.1 X
    let eY := M.unitLocalizedHomEquiv a.1 Y
    have hw : IsIso ((Q[V]).map (eHomWhiskerLeft V a.1 g)) :=
      (weakEquivalence_iff_localization_isIso _).1 (hg a.1)
    let eH := Iso.homCongr (Iso.refl ((Q[V]).obj (𝟙_ V)))
      (asIso ((Q[V]).map (eHomWhiskerLeft V a.1 g)))
    convert ((eX.trans eH).trans eY.symm).bijective using 1
    funext z
    obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (X := a.1) (Y := X) L z
    apply eY.injective
    change eY (L.map f ≫ L.map g) = eY (eY.symm (eH (eX (L.map f))))
    rw [Equiv.apply_symm_apply, ← L.map_comp]
    simp only [eH, Iso.homCongr, Iso.refl_inv, asIso_hom, Category.id_comp]
    change M.unitLocalizedHomEquiv a.1 Y ((Q[A]).map (f ≫ g)) =
      M.unitLocalizedHomEquiv a.1 X ((Q[A]).map f) ≫ (Q[V]).map (eHomWhiskerLeft V a.1 g)
    rw [M.unitLocalizedHomEquiv_map, M.unitLocalizedHomEquiv_map, ← Functor.map_comp]
    congr 1
    rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
      unitors_inv_equal, tensorHom_def_assoc]
  let e₁ := Iso.homCongr e.symm (Iso.refl (L.obj X))
  let e₂ := Iso.homCongr e (Iso.refl (L.obj Y))
  convert ((e₁.trans (Equiv.ofBijective _ hb)).trans e₂).bijective using 1
  funext z
  simp [L, e₁, e₂, Iso.homCongr, Category.assoc]

/-- The defining left morphism classes of the injective model on the original enriched diagrams. -/
structure HasInjectiveClasses [ModelCategory (EnrichedFunctorCategory V C A)] : Prop where
  cof : cofibrations (EnrichedFunctorCategory V C A) = injectiveCofibrations
  weq : weakEquivalences (EnrichedFunctorCategory V C A) = diagramWeakEquivalences

section InjectiveQuillen

variable [ModelCategory (EnrichedFunctorCategory V C A)]
  [ModelCategory (EnrichedFunctorCategory V C V)]
  [ModelCategory (EnrichedFunctorCategory V D A)]

private theorem quillen_same_right {B E : Type*} [Category* B] [Category* E]
    [ModelCategory B] [ModelCategory E] {L L' : B ⥤ E} {G : E ⥤ B}
    {adj : L ⊣ G} (adj' : L' ⊣ G) (hq : IsQuillenAdjunction adj) :
    IsQuillenAdjunction adj' := by
  -- The two left adjoints are canonically isomorphic, as mates of the identity of G.
  let e : L' ≅ L := (conjugateIsoEquiv adj adj').symm (Iso.refl G)
  constructor
  · intro X Y i hi
    exact ((cofibrations E).arrow_mk_iso_iff
      (Arrow.isoOfNatIso e (Arrow.mk i))).2 (hq.map_cofibration i hi)
  · intro X Y i hi
    exact ((trivialCofibrations E).arrow_mk_iso_iff
      (Arrow.isoOfNatIso e (Arrow.mk i))).2 (hq.map_trivialCofibration i hi)

private theorem pointwiseTensorHomAdjunction_isQuillen
    (T : EnrichedTensors V A) (M : EnrichedModelTensors V A) (a : A) [IsCofibrant a]
    (hA : HasInjectiveClasses (V := V) (C := C) (A := A))
    (hV : HasInjectiveClasses (V := V) (C := C) (A := V)) :
    IsQuillenAdjunction (pointwiseTensorHomAdjunction (C := C) T a) := by
  have hq := quillen_same_right (T.tensorParameterAdjunction a) (M.tensorHomQuillen a)
  constructor
  · intro P Q i hi
    rw [hV.cof] at hi
    rw [hA.cof]
    intro x
    rw [component_pointwiseTensor_map]
    exact hq.map_cofibration _ (hi x)
  · intro P Q i hi
    change cofibrations (EnrichedFunctorCategory V C V) i ∧
      weakEquivalences (EnrichedFunctorCategory V C V) i at hi
    rw [hV.cof, hV.weq] at hi
    change cofibrations (EnrichedFunctorCategory V C A) _ ∧
      weakEquivalences (EnrichedFunctorCategory V C A) _
    rw [hA.cof, hA.weq]
    have hw (x : C) : cofibrations A ((T.tensorParameter a).map (component i x)) ∧
        weakEquivalences A ((T.tensorParameter a).map (component i x)) :=
      hq.map_trivialCofibration (component i x) ⟨hi.1 x, hi.2 x⟩
    exact ⟨fun x ↦ by rw [component_pointwiseTensor_map]; exact (hw x).1,
      fun x ↦ by rw [component_pointwiseTensor_map]; exact (hw x).2⟩

omit [MonoidalClosed V] [ModelCategory V] [ModelCategory (EnrichedFunctorCategory V C V)] in
private theorem restriction_isQuillen {f : EnrichedFunctor V C D}
    {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    (adj : homTestRestriction A f ⊣ R)
    (hC : HasInjectiveClasses (V := V) (C := C) (A := A))
    (hD : HasInjectiveClasses (V := V) (C := D) (A := A)) :
    IsQuillenAdjunction adj where
  map_cofibration := by
    intro P Q i hi
    rw [hD.cof] at hi
    rw [hC.cof]
    intro x
    rw [component_homTestRestriction_map]
    exact hi (f.obj x)
  map_trivialCofibration := by
    intro P Q i hi
    change cofibrations (EnrichedFunctorCategory V D A) i ∧
      weakEquivalences (EnrichedFunctorCategory V D A) i at hi
    rw [hD.cof, hD.weq] at hi
    change cofibrations (EnrichedFunctorCategory V C A) _ ∧
      weakEquivalences (EnrichedFunctorCategory V C A) _
    rw [hC.cof, hC.weq]
    exact ⟨fun x ↦ by rw [component_homTestRestriction_map]; exact hi.1 (f.obj x),
      fun x ↦ by rw [component_homTestRestriction_map]; exact hi.2 (f.obj x)⟩


omit [MonoidalClosed V] [ModelCategory (EnrichedFunctorCategory V C V)] in
private theorem isFibrant_component_of_injective (T : EnrichedTensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (hC : HasInjectiveClasses (V := V) (C := C) (A := A))
    (F : EnrichedFunctorCategory V C A) [IsFibrant F] (x : C) :
    IsFibrant (F.toEnrichedFunctor.obj x) := by
  have hq : IsQuillenAdjunction (T.freeEvaluationAdjunction x) := by
    constructor
    · intro X Y i hi
      rw [hC.cof]
      intro y
      let := hV (x ⟶[V] y)
      exact (freeEvaluation_map_component_cofibration T hT x y i hi).1
    · intro X Y i hi
      change cofibrations (EnrichedFunctorCategory V C A) _ ∧
        weakEquivalences (EnrichedFunctorCategory V C A) _
      rw [hC.cof, hC.weq]
      have ht (y : C) := by
        let := hV (x ⟶[V] y)
        exact freeEvaluation_map_component_cofibration T hT x y i hi.1
      exact ⟨fun y ↦ (ht y).1, fun y ↦ (ht y).2 hi.2⟩
  exact hq.isFibrant_obj F

end InjectiveQuillen

/-- The derived right Kan test uses the original adjoint comparison into the right adjoint
of an injectively fibrant replacement of the given diagram. -/
def IsHomotopyRightKan {B' : Type*} [Category* B'] [ModelCategory B']
    {B : Type*} [Category* B] [ModelCategory B]
    {L : B' ⥤ B} {R : B ⥤ B'} (adj : L ⊣ R) {F : B} {G : B'} (η : L.obj G ⟶ F) : Prop :=
  ∃ (F' : B) (_ : IsFibrant F') (i : F ⟶ F'), WeakEquivalence i ∧
    WeakEquivalence (adj.homEquiv G F' (η ≫ i))

/-- The original comparison can be computed using any specified fibrant replacement
in the injective model, with its literal weak-equivalence map. -/
theorem isHomotopyRightKan_iff_of_replacement
    {B B' : Type*} [Category* B] [Category* B'] [ModelCategory B] [ModelCategory B']
    {L : B' ⥤ B} {R : B ⥤ B'} {adj : L ⊣ R} (hq : IsQuillenAdjunction adj)
    {F F' : B} {G : B'} (η : L.obj G ⟶ F) (i : F ⟶ F')
    [IsFibrant F'] [WeakEquivalence i] :
    IsHomotopyRightKan adj η ↔ WeakEquivalence (adj.homEquiv G F' (η ≫ i)) := by
  let r := FibrantObject.HoCat.iResolutionObj F
  have test {Y : B} [IsFibrant Y] (j : F ⟶ Y) [WeakEquivalence j] :
      WeakEquivalence (adj.homEquiv G _ (η ≫ r)) ↔
        WeakEquivalence (adj.homEquiv G Y (η ≫ j)) := by
    let s : CommSq j r (terminal.from Y) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
    have : WeakEquivalence s.lift := weakEquivalence_of_precomp_of_fac s.fac_left
    have : WeakEquivalence (R.map s.lift) := hq.map_fibrant_weakEquivalence _
    rw [← weakEquivalence_postcomp_iff _ (R.map s.lift), ← adj.homEquiv_naturality_right,
      Category.assoc, s.fac_left]
  constructor
  · rintro ⟨Y, hY, j, hj, hh⟩
    exact (test i).1 ((test j).2 hh)
  · exact fun h ↦ ⟨F', inferInstance, i, inferInstance, h⟩

section Criterion

variable [ModelCategory (EnrichedFunctorCategory V C A)]
  [ModelCategory (EnrichedFunctorCategory V D A)]
  [ModelCategory (EnrichedFunctorCategory V C V)]
  [ModelCategory (EnrichedFunctorCategory V D V)]
  {f : EnrichedFunctor V C D}
  {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
  {S : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
  {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}

/-- The literal transformation on the represented Hom diagrams, retaining the given
enriched natural transformation and the original restriction. -/
def representedHomKanTransformation (a : A) (η : (homTestRestriction A f).obj G ⟶ F) :
    (homTestRestriction V f).obj ((representedHom a).obj G) ⟶ (representedHom a).obj F :=
  (representedHomRestrictionIso a f).hom.app G ≫ (representedHom a).map η

/-- The three conditions in HTT A.3.3.12 for supplied right adjoints to the
original enriched restrictions. The fibrancy of the input diagrams is objectwise,
as in the projective model. The derived comparisons use the injective models. -/
theorem isHomotopyRightKan_tfae_representedHom
    (T : EnrichedTensors V A) (M : EnrichedModelTensors V A) (hT : T.IsModelCompatible)
    (hV : ∀ K : V, IsCofibrant K)
    (hCA : HasInjectiveClasses (V := V) (C := C) (A := A))
    (hDA : HasInjectiveClasses (V := V) (C := D) (A := A))
    (hCV : HasInjectiveClasses (V := V) (C := C) (A := V))
    (hDV : HasInjectiveClasses (V := V) (C := D) (A := V))
    (adjA : homTestRestriction A f ⊣ R) (adjV : homTestRestriction V f ⊣ S)
    (η : G ⟶ R.obj F)
    (hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x))
    (hG : ∀ x : D, IsFibrant (G.toEnrichedFunctor.obj x)) :
    List.TFAE [
      IsHomotopyRightKan adjA ((adjA.homEquiv G F).symm η),
      ∀ (a : A) [IsCofibrant a],
        IsHomotopyRightKan adjV (representedHomKanTransformation a ((adjA.homEquiv G F).symm η)),
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV (representedHomKanTransformation a ((adjA.homEquiv G F).symm η))] := by
  let θ := (adjA.homEquiv G F).symm η
  let F' := FibrantObject.HoCat.resolutionObj F
  let i : F ⟶ F' := FibrantObject.HoCat.iResolutionObj F
  have : IsFibrant F' := inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj F))
  have : WeakEquivalence i := inferInstanceAs (WeakEquivalence (FibrantObject.HoCat.iResolutionObj F))
  let δ := adjA.homEquiv G F' (θ ≫ i)
  have qA := restriction_isQuillen adjA hCA hDA
  have qV := restriction_isQuillen adjV hCV hDV
  have first : IsHomotopyRightKan adjA θ ↔ WeakEquivalence δ :=
    isHomotopyRightKan_iff_of_replacement qA θ i
  have pointwise (a : A) [IsCofibrant a] :
      IsHomotopyRightKan adjV (representedHomKanTransformation a θ) ↔
        WeakEquivalence ((representedHom a).map δ) := by
    have q := pointwiseTensorHomAdjunction_isQuillen T M a hCA hCV
    let : IsFibrant ((representedHom a).obj F') := q.isFibrant_obj F'
    have : WeakEquivalence ((representedHom a).map i) := by
      apply (weakEquivalence_iff _).2
      rw [hCV.weq]
      intro x
      rw [component_representedHom_map]
      let := hF x
      let := isFibrant_component_of_injective T hV hT hCA F' x
      have : WeakEquivalence (component i x) := (weakEquivalence_iff _).2
        ((hCA.weq ▸ mem_weakEquivalences i) x)
      exact (weakEquivalence_iff _).1 ((M.tensorHomQuillen a).map_fibrant_weakEquivalence _)
    rw [isHomotopyRightKan_iff_of_replacement qV _ ((representedHom a).map i)]
    unfold representedHomKanTransformation
    rw [Category.assoc, ← Functor.map_comp, representedHomKanIso_homEquiv T a adjA adjV,
      weakEquivalence_postcomp_iff]
  have : IsFibrant (R.obj F') := qA.isFibrant_obj F'
  tfae_have 1 → 2
  | h, a, _ => (pointwise a).2 (by
      apply (weakEquivalence_iff _).2
      rw [hDV.weq]
      intro x
      rw [component_representedHom_map]
      let := hG x
      let := isFibrant_component_of_injective T hV hT hDA (R.obj F') x
      have : WeakEquivalence (component δ x) := (weakEquivalence_iff _).2
        ((hDA.weq ▸ (weakEquivalence_iff _).1 (first.1 h)) x)
      exact (weakEquivalence_iff _).1 ((M.tensorHomQuillen a).map_fibrant_weakEquivalence _))
  tfae_have 2 → 3
  | h, a, _, _ => h a
  tfae_have 3 → 1
  | h => first.2 (by
      apply (weakEquivalence_iff _).2
      rw [hDA.weq]
      intro x
      let := hV (𝟙_ V)
      let := hG x
      let := isFibrant_component_of_injective T hV hT hDA (R.obj F') x
      apply (weakEquivalence_iff _).1
      apply weakEquivalence_of_bifibrant_representedHom M
      intro a ca fa
      have ha := (pointwise a).1 (h a)
      have ha' := (hDV.weq ▸ (weakEquivalence_iff _).1 ha) x
      rw [component_representedHom_map] at ha'
      exact (weakEquivalence_iff _).2 ha')
  tfae_finish

end Criterion

end Model

end

end HigherToposTheory.EnrichedFunctorCategory
