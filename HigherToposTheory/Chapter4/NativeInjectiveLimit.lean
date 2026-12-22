module

public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter4.StrictSimplicialPresheafLimit
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# The strict limit and injective replacements

The strict limit is right adjoint to the literal constant presheaf functor.
The constant functor preserves the two componentwise left classes of the
injective model.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open CartesianMonoidalCategory (snd toUnit)
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.SimplicialPresheaf

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) limitOrdinaryEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) limitEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  enrichedCategorySelf SSet.{u}

local instance limitKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

open StrictEnrichedCocone (Presheaves)

variable {B : SmallSimplicialCategory.{u}}

private abbrev asObject (P : SimplicialPresheaf B) : Presheaves B := EnrichedFunctorCategory.of P

private abbrev asTransformation {P Q : Presheaves B} (f : P ⟶ Q) :
    Transformation (B := B) P.toEnrichedFunctor Q.toEnrichedFunctor :=
  EnrichedFunctorCategory.homEquivBraidedUnit P Q f

private theorem asTransformation_value {P Q : Presheaves B} (f : P ⟶ Q) (x : B) :
    (asTransformation f).mapValue x = EnrichedFunctorCategory.component f (op x) := by
  unfold asTransformation EnrichedFunctorCategory.homEquivBraidedUnit
  rfl

private abbrev constantPresheaf (B : SmallSimplicialCategory.{u}) (K : SSet.{u}) :
    SimplicialPresheaf B :=
  constant SSet.{u} Bᵒᵖ K

private theorem constantPresheaf_action (K : SSet.{u}) (x y : B) :
    (constantPresheaf B K).action x y = snd _ _ := by
  change (β_ _ _).hom ≫ uncurry (toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 K)) = _
  rw [eHomEquiv_id, enrichedCategorySelf_id, MonoidalClosed.id_eq, uncurry_natural_left,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom,
    CartesianMonoidalCategory.braiding_hom_fst]
  rfl

private def constantTransformation {K L : SSet.{u}} (f : K ⟶ L) :
    (constantPresheaf B K).Transformation (constantPresheaf B L) :=
  Transformation.ofAction (fun _ ↦ f) fun x y ↦ by
    rw [constantPresheaf_action, constantPresheaf_action, ← id_tensorHom]
    exact (CartesianMonoidalCategory.tensorHom_snd _ _).symm

private def constantMorphism {K L : SSet.{u}} (f : K ⟶ L) :
    asObject (constantPresheaf B K) ⟶ asObject (constantPresheaf B L) :=
  (EnrichedFunctorCategory.homEquivBraidedUnit _ _).symm (constantTransformation f)

private theorem constantMorphism_component {K L : SSet.{u}} (f : K ⟶ L) (x : Bᵒᵖ) :
    EnrichedFunctorCategory.component (constantMorphism (B := B) f) x = f := by
  rw [← asTransformation_value _ x.unop]
  unfold constantMorphism asTransformation
  rw [Equiv.apply_symm_apply]
  exact Transformation.mapValue_ofAction _ _ _

/-- The constant diagram on an original simplicial set, in the literal native
category of enriched presheaves. -/
def nativeConstant (B : SmallSimplicialCategory.{u}) : SSet.{u} ⥤ Presheaves B where
  obj K := asObject (constantPresheaf B K)
  map := constantMorphism
  map_id K := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    rw [constantMorphism_component, EnrichedFunctorCategory.component_id]
    rfl)
  map_comp f g := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    rw [constantMorphism_component, EnrichedFunctorCategory.component_comp,
      constantMorphism_component, constantMorphism_component])

/-- The chosen strict limit, acting by the actual enriched transformation. -/
def nativeStrictLimit (B : SmallSimplicialCategory.{u}) : Presheaves B ⥤ SSet.{u} where
  obj P := strictLimit P.toEnrichedFunctor
  map f := strictLimitMap (asTransformation f)
  map_id P := strictLimit_hom_ext fun x ↦ by
    rw [strictLimitMap_projection, asTransformation_value, EnrichedFunctorCategory.component_id,
      Category.id_comp, Category.comp_id]
  map_comp f g := strictLimit_hom_ext fun x ↦ by
    rw [strictLimitMap_projection, Category.assoc, strictLimitMap_projection,
      strictLimitMap_projection_assoc, asTransformation_value, asTransformation_value,
      asTransformation_value, EnrichedFunctorCategory.component_comp]

private def constantHomConeEquiv (K : SSet.{u}) (P : Presheaves B) :
    ((nativeConstant B).obj K ⟶ P) ≃ StrictCone P.toEnrichedFunctor K :=
  (EnrichedFunctorCategory.homEquivBraidedUnit _ _).trans
    { toFun := fun f ↦
        let g : (constantPresheaf B K).Transformation P.toEnrichedFunctor := f
        ⟨g.mapValue, fun x y ↦ by
          rw [← g.action_naturality, constantPresheaf_action]
          rfl⟩
      invFun := fun c ↦ Transformation.ofAction c.leg fun x y ↦ by
        change (constantPresheaf B K).action x y ≫ c.leg x = _
        rw [constantPresheaf_action, c.compatibility]
        rfl
      left_inv := fun f ↦ Transformation.ext_mapValue
        fun x ↦ Transformation.mapValue_ofAction _ _ _
      right_inv := fun c ↦ StrictCone.ext
        (funext fun x ↦ Transformation.mapValue_ofAction _ _ _) }

private def constLimitHomEquiv (K : SSet.{u}) (P : Presheaves B) :
    ((nativeConstant B).obj K ⟶ P) ≃ (K ⟶ (nativeStrictLimit B).obj P) :=
  (constantHomConeEquiv K P).trans strictLimitHomEquiv.symm

private theorem constLimitHomEquiv_projection {K : SSet.{u}} {P : Presheaves B}
    (f : (nativeConstant B).obj K ⟶ P) (x : B) :
    constLimitHomEquiv K P f ≫ strictLimitProjection x =
      EnrichedFunctorCategory.component f (op x) := by
  unfold constLimitHomEquiv
  simp only [Equiv.trans_apply]
  unfold strictLimitHomEquiv
  change StrictCone.lift ((constantHomConeEquiv K P) f) ≫ strictLimitProjection x = _
  rw [StrictCone.lift_projection]
  exact asTransformation_value f x

/-- Strict limit is right adjoint to the actual constant enriched presheaf. -/
def nativeConstLimitAdjunction (B : SmallSimplicialCategory.{u}) :
    nativeConstant B ⊣ nativeStrictLimit B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := constLimitHomEquiv
      homEquiv_naturality_left_symm := fun f g ↦ by
        obtain ⟨t, rfl⟩ := (constLimitHomEquiv _ _).surjective g
        apply (constLimitHomEquiv _ _).injective
        apply strictLimit_hom_ext
        intro x
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Category.assoc,
          constLimitHomEquiv_projection, constLimitHomEquiv_projection, EnrichedFunctorCategory.component_comp]
        exact congrArg (· ≫ _) (constantMorphism_component f (op x)).symm
      homEquiv_naturality_right := fun f g ↦ by
        apply strictLimit_hom_ext
        intro x
        rw [constLimitHomEquiv_projection, EnrichedFunctorCategory.component_comp, Category.assoc]
        change _ = _ ≫ strictLimitMap (asTransformation g) ≫ strictLimitProjection x
        rw [strictLimitMap_projection, ← Category.assoc]
        exact congrArg₂ (· ≫ ·) (constLimitHomEquiv_projection f x).symm
          (asTransformation_value g x).symm }

/-- The constant–limit adjunction is Quillen for the literal injective classes. -/
theorem nativeConstLimitAdjunction_isQuillen {B : SmallSimplicialCategory.{u}}
    [ModelCategory (Presheaves B)]
    (hC : cofibrations (Presheaves B) = EnrichedFunctorCategory.injectiveCofibrations)
    (hW : weakEquivalences (Presheaves B) = EnrichedFunctorCategory.diagramWeakEquivalences) :
    IsQuillenAdjunction (nativeConstLimitAdjunction B) where
  map_cofibration _ _ f hf := by
    rw [hC]
    intro x
    change cofibrations SSet (EnrichedFunctorCategory.component (constantMorphism f) x)
    rw [constantMorphism_component]
    exact hf
  map_trivialCofibration _ _ f hf := by
    change cofibrations (Presheaves B) _ ∧ weakEquivalences (Presheaves B) _
    rw [hC, hW]
    exact ⟨fun x ↦ (constantMorphism_component f x).symm ▸ hf.1,
      fun x ↦ (constantMorphism_component f x).symm ▸ hf.2⟩

open Limits in
/-- A supplied trivial cofibration into an injectively fibrant diagram
compares to every weakly equivalent injectively fibrant replacement under the
same diagram. The comparison retains the maps out of the supplied diagram. -/
theorem exists_nativeStrictLimitReplacementMap {B : SmallSimplicialCategory.{u}}
    [ModelCategory (Presheaves B)]
    (hC : cofibrations (Presheaves B) = EnrichedFunctorCategory.injectiveCofibrations)
    (hW : weakEquivalences (Presheaves B) = EnrichedFunctorCategory.diagramWeakEquivalences)
    {P R R' : Presheaves B} [IsFibrant R] [IsFibrant R']
    (i : P ⟶ R) (j : P ⟶ R') [Cofibration i] [WeakEquivalence i] [WeakEquivalence j] :
    ∃ k : R ⟶ R', i ≫ k = j ∧ WeakEquivalence ((nativeStrictLimit B).map k) := by
  have hi : trivialCofibrations (Presheaves B) i :=
    ⟨(cofibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩
  let : HasLiftingProperty i (terminal.from R') :=
    hasLiftingProperty_of_wfs i (terminal.from R') hi (mem_fibrations _)
  let sq : CommSq j i (terminal.from R') (terminal.from R) := ⟨terminal.hom_ext _ _⟩
  let : WeakEquivalence sq.lift := weakEquivalence_of_precomp_of_fac sq.fac_left
  exact ⟨sq.lift, sq.fac_left,
    (nativeConstLimitAdjunction_isQuillen hC hW).map_fibrant_weakEquivalence sq.lift⟩

/-- The actual strict-limit comparison of a supplied cone is independent of
which of the two injectively fibrant replacements is used. -/
theorem nativeStrictLimit_weakEquivalence_iff_of_replacements {B : SmallSimplicialCategory.{u}}
    [ModelCategory (Presheaves B)]
    (hC : cofibrations (Presheaves B) = EnrichedFunctorCategory.injectiveCofibrations)
    (hW : weakEquivalences (Presheaves B) = EnrichedFunctorCategory.diagramWeakEquivalences)
    {P R R' : Presheaves B} [IsFibrant R] [IsFibrant R']
    (i : P ⟶ R) (j : P ⟶ R') [Cofibration i] [WeakEquivalence i] [WeakEquivalence j]
    {K : SSet.{u}} (α : (nativeConstant B).obj K ⟶ P) :
    WeakEquivalence ((nativeConstLimitAdjunction B).homEquiv K R (α ≫ i)) ↔
      WeakEquivalence ((nativeConstLimitAdjunction B).homEquiv K R' (α ≫ j)) := by
  obtain ⟨k, h, hk⟩ := exists_nativeStrictLimitReplacementMap hC hW i j
  have hcomp := (nativeConstLimitAdjunction B).homEquiv_naturality_right (α ≫ i) k
  rw [Category.assoc, h] at hcomp
  let := hk
  constructor
  · intro h'
    rw [hcomp]
    infer_instance
  · intro h'
    exact weakEquivalence_of_postcomp_of_fac hcomp.symm

end

end HigherToposTheory.SimplicialPresheaf
