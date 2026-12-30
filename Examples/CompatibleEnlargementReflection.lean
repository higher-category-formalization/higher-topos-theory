module

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementReflection
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Concrete non-Kan moving witnesses and controls for enriched model-class reflection

Instantiates `HigherToposTheory.EnrichedModel.CompatibleEnlargementReflection` on the non-Kan
compatible same-model enlargement `uliftFunctor.{1, 0} : Type 0 ⥤ Type 1` between the trivial
excellent model structures on `Type 0` and `Type 1` (`compatibleModelEnlargement_type`), where
`Cat_{Type 0}` and `Cat_{Type 1}` carry the folk/canonical model structures on enriched categories:

1. **Positive moving witness for cofibration & trivial-cofibration reflection**
   (`pointToWalkingIsoMap : [0] ⟶ [1]~`, 1 object vs. 2 objects):
   we verify directly in `Cat_{Type 1}` that `(changeBaseLift uliftFunctor).map pointToWalkingIsoMap`
   is an enriched cofibration and enriched weak equivalence (hence an enriched trivial cofibration
   in `Cat_{Type 1}`), and apply `cofibrations_of_changeBaseLift` and
   `trivialCofibrations_of_changeBaseLift` to reflect both properties back to `Cat_{Type 0}`.
2. **Positive moving witness for trivial-fibration preservation & negative non-cofibration control**
   (`walkingIsoToPointMap : [1]~ ⟶ [0]`, 2 objects vs. 1 object):
   we verify directly in `Cat_{Type 0}` that `walkingIsoToPointMap` is an enriched trivial
   fibration, apply `trivialFibrations_changeBaseLift` to transport it to `Cat_{Type 1}`, and prove
   that it fails to be an enriched cofibration (failing left lifting against itself) — yielding via
   `cofibrations_of_changeBaseLift` and `trivialCofibrations_of_changeBaseLift` a concrete moving
   enriched weak equivalence (even a trivial fibration) that is neither a cofibration nor a trivial
   cofibration in either `Cat_{Type 0}` or `Cat_{Type 1}`.
3. **Negative non-trivial-cofibration control on a cofibration**
   (`walkingArrowToIsomorphism (Type 0) : [1] ⟶ [1]~`):
   we verify directly in `Cat_{Type 1}` that `(changeBaseLift uliftFunctor).map (walkingArrowToIsomorphism (Type 0))`
   is an enriched cofibration (and reflect it to `Cat_{Type 0}` via `cofibrations_of_changeBaseLift`),
   while showing via `trivialCofibrations_changeBaseLift_iff` that it is NOT an enriched trivial
   cofibration in either `Cat_{Type 0}` or `Cat_{Type 1}`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.CompatibleEnlargementReflection

noncomputable section

universe w v

attribute [local instance] enrichedCategory

/-! ### Local non-Kan `CompatibleModelEnlargement` instance on `Type w ⥤ Type (max w v)` -/

section TypeEnlargement

local instance instTrivialModelType.{t} : ModelCategory (Type t) :=
  trivialModelStructure (Type t)

local instance instWeakEqMonoidalType.{t} : (weakEquivalences (Type t)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial (Type t)

local instance : (uliftFunctor.{v, w}).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts uliftFunctor.{v, w}

private def fullyFaithful_uliftFunctor : (uliftFunctor.{v, w}).FullyFaithful where
  preimage f := TypeCat.ofHom (fun x ↦ (f (ULift.up x)).down)
  map_preimage _ := rfl
  preimage_map _ := rfl

private def sharedSmallCore_type : SharedSmallCore (uliftFunctor.{v, w}) where
  fullyFaithful := fullyFaithful_uliftFunctor.{w, v}
  preservesColimits := inferInstance
  rank := Cardinal.aleph0.{w}
  rank_regular := Cardinal.fact_isRegular_aleph0
  generator := ObjectProperty.singleton PUnit.{w + 1}
  generator_strong := Types.isStrongGenerator_punit
  generator_presentable := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
    rw [ObjectProperty.singleton_le_iff, CategoryTheory.isCardinalPresentable_iff,
      Types.isCardinalPresentable_iff]
    exact hasCardinalLT_of_finite _ _ le_rfl
  image_strong := by
    have heq : (ObjectProperty.singleton PUnit.{w + 1}).map uliftFunctor.{v, w} =
        (ObjectProperty.singleton PUnit.{max w v + 1}).isoClosure := by
      ext X
      constructor
      · rintro ⟨_, hA, ⟨e⟩⟩
        rw [ObjectProperty.singleton_iff] at hA
        subst hA
        let e1 : ULift.{v, w} PUnit.{w + 1} ≅ PUnit.{max w v + 1} :=
          Equiv.toIso ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨PUnit.unit⟩, fun ⟨⟨⟩⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
        exact ⟨PUnit.{max w v + 1}, (ObjectProperty.singleton_iff _ _).2 rfl, ⟨e.symm ≪≫ e1⟩⟩
      · rintro ⟨_, hA, ⟨e⟩⟩
        rw [ObjectProperty.singleton_iff] at hA
        subst hA
        let e1 : ULift.{v, w} PUnit.{w + 1} ≅ PUnit.{max w v + 1} :=
          Equiv.toIso ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨PUnit.unit⟩, fun ⟨⟨⟩⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
        exact ⟨PUnit.{w + 1}, (ObjectProperty.singleton_iff _ _).2 rfl, ⟨e1 ≪≫ e.symm⟩⟩
    rw [heq, ObjectProperty.isStrongGenerator_iff]
    have hsg := (ObjectProperty.isStrongGenerator_iff
      (P := ObjectProperty.singleton PUnit.{max w v + 1})).1 Types.isStrongGenerator_punit.{max w v}
    refine ⟨fun X Y f g h ↦ hsg.1 f g fun G hG u ↦ h G (ObjectProperty.le_isoClosure _ G hG) u,
      fun X Y f _ h ↦ hsg.2 f fun G hG u ↦ h G (ObjectProperty.le_isoClosure _ G hG) u⟩
  image_presentable := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
    have : Fact (Cardinal.lift.{v, w} Cardinal.aleph0.{w}).IsRegular :=
      ⟨Cardinal.IsRegular.lift Fact.out⟩
    rintro X ⟨A, hA, ⟨e⟩⟩
    rw [ObjectProperty.singleton_iff] at hA
    subst hA
    have : IsCardinalPresentable (uliftFunctor.{v, w}.obj PUnit.{w + 1})
        (Cardinal.lift.{v, w} Cardinal.aleph0.{w}) := by
      change IsCardinalPresentable (ULift.{v, w} PUnit.{w + 1})
        (Cardinal.lift.{v, w} Cardinal.aleph0.{w})
      rw [Types.isCardinalPresentable_iff, Cardinal.lift_aleph0]
      exact hasCardinalLT_of_finite _ _ le_rfl
    exact isCardinalPresentable_of_iso e _

private def typeCofGenFamily : Bool → Arrow (Type w)
  | false => Arrow.mk (TypeCat.ofHom (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1}))
  | true => Arrow.mk (TypeCat.ofHom (fun _ : ULift.{w, 0} Bool ↦ PUnit.unit))

private def typeCofGen : MorphismProperty (Type w) :=
  MorphismProperty.ofHoms (fun b : Bool ↦ (typeCofGenFamily.{w} b).hom)

private theorem isSmall_typeCofGen : IsSmall.{w} typeCofGen.{w} :=
  (isSmall_iff_eq_ofHoms.{w} _).2
    ⟨ULift.{w, 0} Bool, fun b ↦ (typeCofGenFamily.{w} b.down).left,
     fun b ↦ (typeCofGenFamily.{w} b.down).right, fun b ↦ (typeCofGenFamily.{w} b.down).hom, by
      ext X Y f
      simp only [typeCofGen, MorphismProperty.ofHoms_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨ULift.up b, hb⟩, fun ⟨⟨b⟩, hb⟩ ↦ ⟨b, hb⟩⟩⟩

private theorem typeCofGen_rlp_eq_isos :
    typeCofGen.{w}.rlp = isomorphisms (Type w) := by
  ext X Y p
  constructor
  · intro hp
    rw [isomorphisms.iff, isIso_iff_bijective]
    constructor
    · intro x₁ x₂ hx
      have hl := hp (typeCofGenFamily.{w} true).hom (MorphismProperty.ofHoms.mk true)
      let f : ULift.{w, 0} Bool ⟶ X := TypeCat.ofHom (fun b ↦ if b.down then x₂ else x₁)
      let g : PUnit.{w + 1} ⟶ Y := TypeCat.ofHom (fun _ ↦ p x₁)
      have sq : CommSq f (typeCofGenFamily.{w} true).hom p g := ⟨by
        ext ⟨b⟩; cases b <;> [rfl; exact hx.symm]⟩
      obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
      have h1 : x₁ = m.l PUnit.unit :=
        (congrArg (fun k : ULift.{w, 0} Bool ⟶ X ↦ k (ULift.up false)) m.fac_left).symm
      have h2 : x₂ = m.l PUnit.unit :=
        (congrArg (fun k : ULift.{w, 0} Bool ⟶ X ↦ k (ULift.up true)) m.fac_left).symm
      exact h1.trans h2.symm
    · intro y
      have hl := hp (typeCofGenFamily.{w} false).hom (MorphismProperty.ofHoms.mk false)
      let f : PEmpty.{w + 1} ⟶ X := TypeCat.ofHom PEmpty.elim
      let g : PUnit.{w + 1} ⟶ Y := TypeCat.ofHom (fun _ ↦ y)
      have sq : CommSq f (typeCofGenFamily.{w} false).hom p g := ⟨by ext x; exact x.elim⟩
      obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
      exact ⟨m.l PUnit.unit, ConcreteCategory.congr_hom m.fac_right PUnit.unit⟩
  · intro (hp : IsIso p) _ _ _ _
    infer_instance

private theorem typeCofGen_image_rlp_eq_isos :
    (MorphismProperty.ofHoms fun a : typeCofGen.{w}.toSet ↦
      (uliftFunctor.{v, w}).map a.1.hom).rlp = isomorphisms (Type (max w v)) := by
  ext X Y p
  constructor
  · intro hp
    rw [isomorphisms.iff, isIso_iff_bijective]
    constructor
    · intro x₁ x₂ hx
      have hl := hp ((uliftFunctor.{v, w}).map (typeCofGenFamily.{w} true).hom)
        (MorphismProperty.ofHoms.mk
          (⟨Arrow.mk (typeCofGenFamily.{w} true).hom, MorphismProperty.ofHoms.mk true⟩ :
            typeCofGen.{w}.toSet))
      let f : ULift.{v, w} (ULift.{w, 0} Bool) ⟶ X :=
        TypeCat.ofHom (fun b ↦ if b.down.down then x₂ else x₁)
      let g : ULift.{v, w} PUnit.{w + 1} ⟶ Y := TypeCat.ofHom (fun _ ↦ p x₁)
      have sq : CommSq f ((uliftFunctor.{v, w}).map (typeCofGenFamily.{w} true).hom) p g := ⟨by
        ext ⟨⟨b⟩⟩; cases b <;> [rfl; exact hx.symm]⟩
      obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
      have h1 : x₁ = m.l ⟨PUnit.unit⟩ :=
        (congrArg (fun k : ULift.{v, w} (ULift.{w, 0} Bool) ⟶ X ↦ k (ULift.up (ULift.up false)))
          m.fac_left).symm
      have h2 : x₂ = m.l ⟨PUnit.unit⟩ :=
        (congrArg (fun k : ULift.{v, w} (ULift.{w, 0} Bool) ⟶ X ↦ k (ULift.up (ULift.up true)))
          m.fac_left).symm
      exact h1.trans h2.symm
    · intro y
      have hl := hp ((uliftFunctor.{v, w}).map (typeCofGenFamily.{w} false).hom)
        (MorphismProperty.ofHoms.mk
          (⟨Arrow.mk (typeCofGenFamily.{w} false).hom, MorphismProperty.ofHoms.mk false⟩ :
            typeCofGen.{w}.toSet))
      let f : ULift.{v, w} PEmpty.{w + 1} ⟶ X := TypeCat.ofHom (fun x ↦ x.down.elim)
      let g : ULift.{v, w} PUnit.{w + 1} ⟶ Y := TypeCat.ofHom (fun _ ↦ y)
      have sq : CommSq f ((uliftFunctor.{v, w}).map (typeCofGenFamily.{w} false).hom) p g := ⟨by
        ext ⟨x⟩; exact x.elim⟩
      obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
      exact ⟨m.l ⟨PUnit.unit⟩, ConcreteCategory.congr_hom m.fac_right ⟨PUnit.unit⟩⟩
  · intro (hp : IsIso p) _ _ _ _
    infer_instance

private theorem weakSaturation_bot_eq_isos {C : Type*} [Category.{w} C] [IsLocallyPresentable.{w} C] :
    weakSaturation.{w} (⊥ : MorphismProperty C) = isomorphisms C := by
  have : IsSmall.{w} (⊥ : MorphismProperty C) :=
    (isSmall_iff_eq_ofHoms.{w} _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim,
      fun i ↦ i.elim, by ext _ _ f; exact ⟨fun h ↦ h.elim, fun ⟨i⟩ ↦ i.elim⟩⟩
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  ext X Y f
  refine ⟨fun h ↦ ?_, fun (h : IsIso f) _ _ p _ ↦ inferInstance⟩
  have := h f (fun _ _ _ hi ↦ hi.elim)
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private def compatibleModelEnlargement_type :
    CompatibleModelEnlargement
      (isExcellentModelCategory_trivial (Type w))
      (isExcellentModelCategory_trivial (Type (max w v)))
      uliftFunctor.{v, w} where
  core := sharedSmallCore_type.{w, v}
  I₀ := typeCofGen.{w}
  I₀_small := isSmall_typeCofGen.{w}
  J₀ := ⊥
  J₀_small :=
    (isSmall_iff_eq_ofHoms.{w} _).2 ⟨PEmpty, PEmpty.elim, PEmpty.elim,
      fun i ↦ i.elim, by ext _ _ f; exact ⟨fun h ↦ h.elim, fun ⟨i⟩ ↦ i.elim⟩⟩
  cofibrations_source := by
    have : IsSmall.{w} typeCofGen.{w} := isSmall_typeCofGen.{w}
    rw [trivialModelStructure_cofibrations, weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
      typeCofGen_rlp_eq_isos]
    ext X Y f
    exact ⟨fun _ _ _ p (hp : IsIso p) ↦ inferInstance, fun _ ↦ trivial⟩
  cofibrations_target := by
    have : IsSmall.{w} typeCofGen.{w} := isSmall_typeCofGen.{w}
    have hsm : Small.{max w v} typeCofGen.{w}.toSet := small_max_of_small.{w, v}
    have : IsSmall.{max w v} (MorphismProperty.ofHoms fun a : typeCofGen.{w}.toSet ↦
        (uliftFunctor.{v, w}).map a.1.hom) :=
      (isSmall_iff_eq_ofHoms.{max w v} _).2
        ⟨Shrink.{max w v} typeCofGen.{w}.toSet, _, _,
         fun k ↦ (uliftFunctor.{v, w}).map ((equivShrink.{max w v} _).symm k).1.hom, by
          ext X Y f
          simp only [MorphismProperty.ofHoms_iff]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨equivShrink.{max w v} _ a, by
                   rw [Equiv.symm_apply_apply]
                   exact ha⟩,
                 fun ⟨k, hk⟩ ↦ ⟨(equivShrink.{max w v} _).symm k, hk⟩⟩⟩
    rw [trivialModelStructure_cofibrations, weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
      typeCofGen_image_rlp_eq_isos]
    ext X Y f
    exact ⟨fun _ _ _ p (hp : IsIso p) ↦ inferInstance, fun _ ↦ trivial⟩
  trivialCofibrations_source := by
    rw [trivialModelStructure_trivialCofibrations, weakSaturation_bot_eq_isos]
  trivialCofibrations_target := by
    have hbot : (MorphismProperty.ofHoms fun a : (⊥ : MorphismProperty (Type w)).toSet ↦
        (uliftFunctor.{v, w}).map a.1.hom) = ⊥ := by
      ext X Y f
      rw [MorphismProperty.ofHoms_iff]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h.elim, fun h ↦ h.elim⟩
    rw [hbot, trivialModelStructure_trivialCofibrations, weakSaturation_bot_eq_isos]

end TypeEnlargement

/-! ### Concrete non-Kan moving witnesses and negative controls on `Type 0 ⥤ Type 1` -/

section ConcreteReflectionWitness

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)
local instance : ModelCategory (Type 1) := trivialModelStructure (Type 1)

local instance : (weakEquivalences (Type 0)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial (Type 0)
local instance : (weakEquivalences (Type 1)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial (Type 1)

local instance : (uliftFunctor.{1, 0}).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts uliftFunctor.{1, 0}

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorLeft X) :=
  have := (isExcellentModelCategory_trivial (Type 0)).preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorRight X) :=
  have := (isExcellentModelCategory_trivial (Type 0)).preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance (X : Type 1) : PreservesColimit (Functor.empty.{0} (Type 1)) (tensorLeft X) :=
  have := (isExcellentModelCategory_trivial (Type 1)).preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 1, 1} (tensorLeft X)
  inferInstance

local instance (X : Type 1) : PreservesColimit (Functor.empty.{0} (Type 1)) (tensorRight X) :=
  have := (isExcellentModelCategory_trivial (Type 1)).preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 1, 1} (tensorRight X)
  inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Helper: in `Cat_{Type t}` with the trivial model structure, any enriched functor injective on
objects is an enriched cofibration (by direct lifting against surjective-on-objects fully faithful
enriched functors). -/
private theorem enrichedCofibrations_type_of_injective.{t}
    [∀ X : Type t, PreservesColimit (Functor.empty.{0} (Type t)) (tensorLeft X)]
    [∀ X : Type t, PreservesColimit (Functor.empty.{0} (Type t)) (tensorRight X)]
    {A B : EnrichedCat.{t, t + 1, t} (Type t)} (i : A ⟶ B) (hinj : Function.Injective i.obj) :
    letI : ModelCategory (Type t) := trivialModelStructure (Type t)
    enrichedCofibrations (Type t) i := by
  classical
  let : ModelCategory (Type t) := trivialModelStructure (Type t)
  intro X Y p hp
  obtain ⟨hsurj, hhom⟩ := (enrichedCells_rlp_iff p).1 hp
  have hhomIso (x y : X) : IsIso (p.map x y) := by
    have h : WeakEquivalence (p.map x y) := (weakEquivalence_iff (p.map x y)).2 (hhom x y).2
    rwa [trivialModelStructure_weakEquivalence_iff] at h
  constructor
  intro f g sq
  let lObj (b : B) : X :=
    if h : ∃ a : A, i.obj a = b then f.obj h.choose else (hsurj (g.obj b)).choose
  have hlObj_i (a : A) : lObj (i.obj a) = f.obj a := by
    have hex : ∃ a' : A, i.obj a' = i.obj a := ⟨a, rfl⟩
    dsimp only [lObj]
    rw [dite_eq_left hex, hinj hex.choose_spec]
  have hp_lObj (b : B) : p.obj (lObj b) = g.obj b := by
    dsimp only [lObj]
    split_ifs with hex
    · have hw : p.obj (f.obj hex.choose) = g.obj (i.obj hex.choose) :=
        congrArg (fun k : A ⟶ Y ↦ k.obj hex.choose) sq.w
      rw [hw, hex.choose_spec]
    · exact (hsurj (g.obj b)).choose_spec
  let eHom (b₁ b₂ : B) : (g.obj b₁ ⟶[Type t] g.obj b₂) ≅ (p.obj (lObj b₁) ⟶[Type t] p.obj (lObj b₂)) :=
    eqToIso (by rw [hp_lObj b₁, hp_lObj b₂])
  let lMap (b₁ b₂ : B) : (b₁ ⟶[Type t] b₂) ⟶ (lObj b₁ ⟶[Type t] lObj b₂) :=
    letI := hhomIso (lObj b₁) (lObj b₂)
    g.map b₁ b₂ ≫ (eHom b₁ b₂).hom ≫ inv (p.map (lObj b₁) (lObj b₂))
  have hlMap_p (b₁ b₂ : B) :
      lMap b₁ b₂ ≫ p.map (lObj b₁) (lObj b₂) = g.map b₁ b₂ ≫ (eHom b₁ b₂).hom := by
    let := hhomIso (lObj b₁) (lObj b₂)
    dsimp only [lMap]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hEqId {y₁ y₂ : Y} (hy : y₁ = y₂) :
      eId (Type t) y₁ ≫ eqToHom (by rw [hy]) = eId (Type t) y₂ := by
    subst hy; exact Category.comp_id _
  have hEqComp {y₁ y₂ y₃ y₁' y₂' y₃' : Y} (h1 : y₁ = y₁') (h2 : y₂ = y₂') (h3 : y₃ = y₃') :
      eComp (Type t) y₁ y₂ y₃ ≫ eqToHom (by rw [h1, h3]) =
        (eqToHom (by rw [h1, h2]) ⊗ₘ eqToHom (by rw [h2, h3])) ≫ eComp (Type t) y₁' y₂' y₃' := by
    subst h1; subst h2; subst h3
    simp [tensorHom_id]
  have hEqNat {x₁ x₂ x₁' x₂' : X} (h1 : x₁ = x₁') (h2 : x₂ = x₂') :
      eqToHom (by rw [h1, h2]) ≫ p.map x₁' x₂' =
        p.map x₁ x₂ ≫ eqToHom (by rw [h1, h2]) := by
    subst h1; subst h2; simp
  have hMapEq {F G : A ⟶ Y} (hFG : F = G) (a₁ a₂ : A) :
      F.map a₁ a₂ ≫ eqToHom (by rw [hFG]) = G.map a₁ a₂ := by
    subst hFG; exact Category.comp_id _
  let l : B ⟶ X :=
    { obj := lObj
      map := lMap
      map_id := fun b ↦ by
        let := hhomIso (lObj b) (lObj b)
        apply (cancel_mono (p.map (lObj b) (lObj b))).1
        rw [Category.assoc, hlMap_p, p.map_id, ← Category.assoc, g.map_id]
        exact hEqId (hp_lObj b).symm
      map_comp := fun b₁ b₂ b₃ ↦ by
        let := hhomIso (lObj b₁) (lObj b₃)
        apply (cancel_mono (p.map (lObj b₁) (lObj b₃))).1
        have hstep1 :
            (eComp (Type t) b₁ b₂ b₃ ≫ lMap b₁ b₃) ≫ p.map (lObj b₁) (lObj b₃) =
              (g.map b₁ b₂ ⊗ₘ g.map b₂ b₃) ≫ eComp (Type t) (g.obj b₁) (g.obj b₂) (g.obj b₃) ≫
                (eHom b₁ b₃).hom := by
          rw [Category.assoc, hlMap_p, ← Category.assoc, g.map_comp, Category.assoc]
        have hstep2 :
            (g.map b₁ b₂ ⊗ₘ g.map b₂ b₃) ≫ eComp (Type t) (g.obj b₁) (g.obj b₂) (g.obj b₃) ≫
                (eHom b₁ b₃).hom =
              ((g.map b₁ b₂ ≫ (eHom b₁ b₂).hom) ⊗ₘ (g.map b₂ b₃ ≫ (eHom b₂ b₃).hom)) ≫
                eComp (Type t) (p.obj (lObj b₁)) (p.obj (lObj b₂)) (p.obj (lObj b₃)) := by
          dsimp only [eHom, eqToIso]
          rw [hEqComp (hp_lObj b₁).symm (hp_lObj b₂).symm (hp_lObj b₃).symm,
            tensorHom_comp_tensorHom_assoc]
        have hstep3 :
            ((lMap b₁ b₂ ⊗ₘ lMap b₂ b₃) ≫ eComp (Type t) (lObj b₁) (lObj b₂) (lObj b₃)) ≫
                p.map (lObj b₁) (lObj b₃) =
              ((g.map b₁ b₂ ≫ (eHom b₁ b₂).hom) ⊗ₘ (g.map b₂ b₃ ≫ (eHom b₂ b₃).hom)) ≫
                eComp (Type t) (p.obj (lObj b₁)) (p.obj (lObj b₂)) (p.obj (lObj b₃)) := by
          rw [Category.assoc, p.map_comp, tensorHom_comp_tensorHom_assoc, hlMap_p, hlMap_p]
        exact (hstep1.trans hstep2).trans hstep3.symm }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · refine EnrichedFunctor.ext (Type t) hlObj_i fun a₁ a₂ ↦ ?_
    let := hhomIso (f.obj a₁) (f.obj a₂)
    apply (cancel_mono (p.map (f.obj a₁) (f.obj a₂))).1
    have hsq := hMapEq sq.w.symm a₁ a₂
    change (i.map a₁ a₂ ≫ g.map (i.obj a₁) (i.obj a₂)) ≫ eqToHom _ =
      f.map a₁ a₂ ≫ p.map (f.obj a₁) (f.obj a₂) at hsq
    change (i.map a₁ a₂ ≫ lMap (i.obj a₁) (i.obj a₂)) ≫
      eqToHom (by rw [hlObj_i a₁, hlObj_i a₂]) ≫ p.map (f.obj a₁) (f.obj a₂) =
      f.map a₁ a₂ ≫ p.map (f.obj a₁) (f.obj a₂)
    rw [hEqNat (hlObj_i a₁) (hlObj_i a₂), ← Category.assoc, Category.assoc (i.map a₁ a₂),
      hlMap_p, Category.assoc, Category.assoc]
    dsimp only [eHom, eqToIso]
    rw [eqToHom_trans, ← Category.assoc]
    exact hsq
  · refine EnrichedFunctor.ext (Type t) hp_lObj fun b₁ b₂ ↦ ?_
    change (lMap b₁ b₂ ≫ p.map (lObj b₁) (lObj b₂)) ≫ (eHom b₁ b₂).inv = g.map b₁ b₂
    rw [hlMap_p, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The strictly moving inclusion `[0] ⟶ [1]~` (1 object → 2 objects) in `Cat_{Type 0}`. -/
private def pointToWalkingIsoMap :
    (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) ⟶
      (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) :=
  selectObject (Type 0)
    (WalkingIsomorphismObject.source : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)))

/-- The strictly moving collapse `[1]~ ⟶ [0]` (2 objects → 1 object) in `Cat_{Type 0}`. -/
private def walkingIsoToPointMap :
    (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) ⟶
      (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) where
  obj _ := PUnit.unit
  map _ _ := 𝟙 (𝟙_ (Type 0))
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ (Type 0))).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ (Type 0))).hom
    rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Both morphisms are strictly moving (`1 ≠ 2` objects). -/
example :
    ¬ Nonempty ((point (Type 0) : Type) ≃ (walkingIsomorphism (Type 0) : Type)) := by
  rintro ⟨e⟩
  have h : WalkingIsomorphismObject.source =
      (WalkingIsomorphismObject.target : WalkingIsomorphismObject.{0} (Type 0)) :=
    e.symm.injective (Subsingleton.elim (α := PUnit.{1}) _ _)
  exact walkingIsomorphism_source_ne_target (Type 0) h

set_option backward.isDefEq.respectTransparency false in
/-- Direct verification in `Cat_{Type 1}` that the lifted inclusion
`(changeBaseLift uliftFunctor).map pointToWalkingIsoMap` is an enriched trivial cofibration. -/
private theorem lifted_pointToWalkingIsoMap_trivialCofibration :
    letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
    trivialCofibrations (EnrichedCat.{1, 2, 1} (Type 1))
      ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map pointToWalkingIsoMap) := by
  let := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
  refine ⟨?_, ?_⟩
  · rw [(isExcellentModelCategory_trivial (Type 1)).enrichedModel_cofibrations]
    exact enrichedCofibrations_type_of_injective _ fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ ↦ rfl
  · rw [(isExcellentModelCategory_trivial (Type 1)).enrichedModel_weakEquivalences]
    refine ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ ↦ ?_, ⟨fun z ↦ ?_⟩⟩
    · change WeakEquivalence (uliftFunctor.{1, 0}.map (𝟙 (𝟙_ (Type 0))))
      rw [uliftFunctor.map_id]
      infer_instance
    · let L := homotopyBase (Type 1)
      let H := localizedModelBase (Type 1)
      let C₁ := (changeBaseLift.{0, 1} uliftFunctor.{1, 0}).obj
        (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))
      let P₁ := (changeBaseLift.{0, 1} uliftFunctor.{1, 0}).obj
        (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))
      let y : C₁ := ForgetEnrichment.to H (C := TransportEnrichment L C₁) z
      let s : C₁ := ULift.up WalkingIsomorphismObject.source
      refine ⟨ForgetEnrichment.of H (C := TransportEnrichment L P₁) (ULift.up PUnit.unit), ⟨?_⟩⟩
      let mkHom (a b : C₁) :
          ForgetEnrichment.of H (C := TransportEnrichment L C₁) a ⟶
            ForgetEnrichment.of H (C := TransportEnrichment L C₁) b :=
        ForgetEnrichment.homOf H (C := TransportEnrichment L C₁)
          (Functor.LaxMonoidal.ε L ≫ L.map (Functor.LaxMonoidal.ε uliftFunctor.{1, 0}))
      have hcomp (a b c : C₁) : mkHom a b ≫ mkHom b c = mkHom a c := by
        dsimp only [mkHom]
        rw [← ForgetEnrichment.homOf_comp]
        refine congrArg (ForgetEnrichment.homOf H) ?_
        change (λ_ (𝟙_ H)).inv ≫
            ((Functor.LaxMonoidal.ε L ≫ L.map (Functor.LaxMonoidal.ε uliftFunctor.{1, 0})) ⊗ₘ
             (Functor.LaxMonoidal.ε L ≫ L.map (Functor.LaxMonoidal.ε uliftFunctor.{1, 0}))) ≫
            Functor.LaxMonoidal.μ L _ _ ≫
            L.map (Functor.LaxMonoidal.μ uliftFunctor.{1, 0} (𝟙_ (Type 0)) (𝟙_ (Type 0)) ≫
              uliftFunctor.{1, 0}.map (λ_ (𝟙_ (Type 0))).hom) =
          Functor.LaxMonoidal.ε L ≫ L.map (Functor.LaxMonoidal.ε uliftFunctor.{1, 0})
        have hU : (Functor.LaxMonoidal.ε uliftFunctor.{1, 0} ⊗ₘ
              Functor.LaxMonoidal.ε uliftFunctor.{1, 0}) ≫
            Functor.LaxMonoidal.μ uliftFunctor.{1, 0} (𝟙_ (Type 0)) (𝟙_ (Type 0)) ≫
            uliftFunctor.{1, 0}.map (λ_ (𝟙_ (Type 0))).hom =
            (λ_ (𝟙_ (Type 1))).hom ≫ Functor.LaxMonoidal.ε uliftFunctor.{1, 0} := by
          rw [tensorHom_def', Category.assoc,
            ← Functor.LaxMonoidal.left_unitality (F := uliftFunctor.{1, 0}) (𝟙_ (Type 0)),
            leftUnitor_naturality]
        rw [← tensorHom_comp_tensorHom_assoc,
          Functor.LaxMonoidal.μ_natural_assoc, ← L.map_comp, hU, L.map_comp,
          ← Category.assoc (Functor.LaxMonoidal.μ L _ _),
          tensorHom_def', Category.assoc, Category.assoc,
          ← Functor.LaxMonoidal.left_unitality_assoc (F := L) (𝟙_ (Type 1)),
          leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      have hid (a : C₁) : mkHom a a = 𝟙 _ := by
        have h := ForgetEnrichment.homOf_eId H (C := TransportEnrichment L C₁) a
        change ForgetEnrichment.homOf H (C := TransportEnrichment L C₁)
          (Functor.LaxMonoidal.ε L ≫
            L.map (Functor.LaxMonoidal.ε uliftFunctor.{1, 0} ≫
              uliftFunctor.{1, 0}.map (𝟙 (𝟙_ (Type 0))))) = 𝟙 _ at h
        rw [uliftFunctor.map_id, Category.comp_id] at h
        exact h
      exact ⟨mkHom s y, mkHom y s, (hcomp s y s).trans (hid s), (hcomp y s y).trans (hid y)⟩

/-- **Check 1 (Positive moving reflection of cofibrations and trivial cofibrations)**:
starting from the direct `Cat_{Type 1}` proof `lifted_pointToWalkingIsoMap_trivialCofibration`,
`enrichedCofibrations_of_changeBaseLift` and `trivialCofibrations_of_changeBaseLift` reflect that
`pointToWalkingIsoMap : [0] ⟶ [1]~` is an enriched cofibration AND an enriched trivial cofibration
in `Cat_{Type 0}`. -/
example :
    letI := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
    enrichedCofibrations (Type 0) pointToWalkingIsoMap ∧
      trivialCofibrations (EnrichedCat.{0, 1, 0} (Type 0)) pointToWalkingIsoMap := by
  let := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
  let := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
  have htc1 := lifted_pointToWalkingIsoMap_trivialCofibration
  have hcof1 : enrichedCofibrations (Type 1)
      ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map pointToWalkingIsoMap) :=
    (isExcellentModelCategory_trivial (Type 1)).enrichedModel_cofibrations ▸ htc1.1
  let J := uliftFunctor.{1, 0}
  have hJ : trivialFibrations (Type 0) ≤ (trivialFibrations (Type 1)).inverseImage J :=
    fun _ _ f hf ↦ (compatibleModelEnlargement_type.{0, 1}.trivialFibrations_map_iff f).2 hf
  exact ⟨enrichedCofibrations_of_changeBaseLift J
    (fullyFaithful_changeBaseLift J fullyFaithful_uliftFunctor.{0, 1}) hJ hcof1,
    compatibleModelEnlargement_type.{0, 1}.trivialCofibrations_of_changeBaseLift htc1⟩

/-- The image of a point misses one object strictly. Its localized isomorphism witness
descends from the two-object target along the Type universe lift. -/
example : enrichedWeakEquivalences (Type 0) pointToWalkingIsoMap := by
  let h := compatibleModelEnlargement_type.{0, 1}
  let J := uliftFunctor.{1, 0}
  have hJ {X Y : Type 0} (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (J.map f) :=
    (weakEquivalence_iff _).2 ((h.weakEquivalences_map_iff f).2 ((weakEquivalence_iff _).1 hf))
  have hw := lifted_pointToWalkingIsoMap_trivialCofibration.2
  rw [(isExcellentModelCategory_trivial (Type 1)).enrichedModel_weakEquivalences] at hw
  exact enrichedWeakEquivalences_of_changeBaseLift J hJ h.localizedMap_map_bijective
    (fun _ _ f hf ↦ (h.weakEquivalences_map_iff f).1 hf) hw

private theorem walkingIsoToPointMap_trivialFibration :
    letI := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
    trivialFibrations (EnrichedCat.{0, 1, 0} (Type 0)) walkingIsoToPointMap := by
  let := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
  rw [← cofibrations_rlp, (isExcellentModelCategory_trivial (Type 0)).enrichedModel_cofibrations,
    enrichedCofibrations]
  intro A B i hi
  refine hi walkingIsoToPointMap ((enrichedCells_rlp_iff walkingIsoToPointMap).2 ⟨?_, ?_⟩)
  · intro ⟨⟩
    exact ⟨WalkingIsomorphismObject.source, rfl⟩
  · intro _ _
    exact (trivialFibrations (Type 0)).id_mem _

private theorem walkingIsoToPointMap_not_cofibration :
    ¬ enrichedCofibrations (Type 0) walkingIsoToPointMap := by
  intro hcof
  have hrlp : (enrichedCells (Type 0)).rlp walkingIsoToPointMap :=
    (enrichedCells_rlp_iff walkingIsoToPointMap).2
      ⟨fun ⟨⟩ ↦ ⟨WalkingIsomorphismObject.source, rfl⟩,
       fun _ _ ↦ (trivialFibrations (Type 0)).id_mem _⟩
  have hlift : HasLiftingProperty walkingIsoToPointMap walkingIsoToPointMap :=
    hcof walkingIsoToPointMap hrlp
  let sq : CommSq (𝟙 _) walkingIsoToPointMap walkingIsoToPointMap (𝟙 _) :=
    ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨m⟩ := (hlift.sq_hasLift sq).exists_lift
  have hsrc := congrArg (fun F : walkingIsomorphism (Type 0) ⟶ walkingIsomorphism (Type 0) ↦
    F.obj WalkingIsomorphismObject.source) m.fac_left
  have htgt := congrArg (fun F : walkingIsomorphism (Type 0) ⟶ walkingIsomorphism (Type 0) ↦
    F.obj WalkingIsomorphismObject.target) m.fac_left
  change m.l.obj PUnit.unit = WalkingIsomorphismObject.source at hsrc
  change m.l.obj PUnit.unit = WalkingIsomorphismObject.target at htgt
  exact walkingIsomorphism_source_ne_target (Type 0) (hsrc.symm.trans htgt)

/-- **Check 2 (Trivial-fibration preservation + negative non-cofibration / non-trivial-cofibration control)**:
`walkingIsoToPointMap : [1]~ ⟶ [0]` is a strictly moving enriched trivial fibration in `Cat_{Type 0}`;
`trivialFibrations_changeBaseLift` transports it to an enriched trivial fibration in `Cat_{Type 1}`,
while `cofibrations_of_changeBaseLift` and `trivialCofibrations_of_changeBaseLift` certify that its
lift is NEITHER an enriched cofibration NOR an enriched trivial cofibration in `Cat_{Type 1}`. -/
example :
    letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
    trivialFibrations (EnrichedCat.{1, 2, 1} (Type 1))
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map walkingIsoToPointMap) ∧
      ¬ enrichedCofibrations (Type 1)
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map walkingIsoToPointMap) ∧
      ¬ trivialCofibrations (EnrichedCat.{1, 2, 1} (Type 1))
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map walkingIsoToPointMap) := by
  let := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
  let := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
  refine ⟨compatibleModelEnlargement_type.{0, 1}.trivialFibrations_changeBaseLift
      walkingIsoToPointMap_trivialFibration,
    fun hcof1 ↦ walkingIsoToPointMap_not_cofibration
      (compatibleModelEnlargement_type.{0, 1}.cofibrations_of_changeBaseLift hcof1),
    fun htc1 ↦ walkingIsoToPointMap_not_cofibration
      ((isExcellentModelCategory_trivial (Type 0)).enrichedModel_cofibrations ▸
        (compatibleModelEnlargement_type.{0, 1}.trivialCofibrations_of_changeBaseLift htc1).1)⟩

/-- **Check 3 (Negative non-trivial-cofibration control on an actual cofibration)**:
`(changeBaseLift uliftFunctor).map (walkingArrowToIsomorphism (Type 0))` IS an enriched cofibration
in `Cat_{Type 1}` (reflected to `Cat_{Type 0}` by `cofibrations_of_changeBaseLift`), yet is NOT an
enriched trivial cofibration in either `Cat_{Type 0}` or `Cat_{Type 1}` (via
`trivialCofibrations_changeBaseLift_iff`). -/
example :
    letI := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
    letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
    enrichedCofibrations (Type 0) (walkingArrowToIsomorphism (Type 0)) ∧
      ¬ trivialCofibrations (EnrichedCat.{1, 2, 1} (Type 1))
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map (walkingArrowToIsomorphism (Type 0))) := by
  let := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
  let := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
  have hcof1 : enrichedCofibrations (Type 1)
      ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map (walkingArrowToIsomorphism (Type 0))) :=
    enrichedCofibrations_type_of_injective _ fun ⟨a⟩ ⟨b⟩ h ↦ by
      cases a <;> cases b
      · rfl
      · exact absurd (congrArg ULift.down h) (walkingIsomorphism_source_ne_target (Type 0))
      · exact absurd (congrArg ULift.down h).symm (walkingIsomorphism_source_ne_target (Type 0))
      · rfl
  refine ⟨compatibleModelEnlargement_type.{0, 1}.cofibrations_of_changeBaseLift hcof1, fun htc1 ↦ ?_⟩
  have htc0 := (compatibleModelEnlargement_type.{0, 1}.trivialCofibrations_changeBaseLift_iff _).1 htc1
  have hwe0 : enrichedWeakEquivalences (Type 0) (walkingArrowToIsomorphism (Type 0)) :=
    (isExcellentModelCategory_trivial (Type 0)).enrichedModel_weakEquivalences ▸ htc0.2
  have hhom := hwe0.1 WalkingArrow.Obj.target WalkingArrow.Obj.source
  rw [trivialModelStructure_weakEquivalence_iff] at hhom
  let e : (⊥_ (Type 0) : Type 0) :=
    inv ((walkingArrowToIsomorphism (Type 0)).map
      WalkingArrow.Obj.target WalkingArrow.Obj.source) PUnit.unit
  exact (initial.to PEmpty.{1} e).elim

end ConcreteReflectionWitness

end

end HigherToposTheory.Examples.CompatibleEnlargementReflection
