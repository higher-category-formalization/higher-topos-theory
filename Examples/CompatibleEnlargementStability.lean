module

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementRank
import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import HigherToposTheory.Chapter3.EnrichedModel.NativeContinuousPresheafLocalizationLimits
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.EvaluationClasses
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Concrete non-Kan moving witness for compatible same-model enlargement stability (`hstab`)

Demonstrates that `HigherToposTheory.EnrichedModel.CompatibleModelEnlargement` and its
`w`-small stability theorem (`CompatibleModelEnlargement.exists_small_stabilityCardinal`)
apply genuinely beyond Kan–Quillen simplicial sets, by instantiating them on the trivial
excellent model structure on types (`Type w ⥤ Type (max w v)` along `uliftFunctor.{v, w}`):

1. `compatibleModelEnlargement_type`: constructs a `CompatibleModelEnlargement` for
   `uliftFunctor.{v, w} : Type w ⥤ Type (max w v)` with `isExcellentModelCategory_trivial`,
   using the shared `ℵ₀`-presentable strong generator `{PUnit}`, shared generating cofibrations
   `I₀ = {∅ ⟶ PUnit, Bool ⟶ PUnit}` (whose right lifting class is the bijections/isomorphisms),
   and shared generating trivial cofibrations `J₀ = ⊥`.
2. **Enriched weak equivalence detection & non-example**: verifies on `Type 0 ⥤ Type 1` that
   `enrichedWeakEquivalences_changeBaseLift_iff` preserves the strictly moving enriched weak
   equivalence `[0] ⟶ [1]~` (1 object vs. 2 objects) and reflects that the free-arrow inclusion
   `[1] ⟶ [1]~` is NOT an enriched weak equivalence.
3. **Non-Kan `hstab` descent & moving witness**: extracts a `Type 0`-small stability cardinal
   `κ_stab : Cardinal.{0}` from the source model `Type 0` and the shape `Boolᵒᵖ`,
   specializes it to the concrete universe lift, and instantiates
   `compatibleModelEnlargement_type.{0, 1}.largeLocalizedDiagram_isHomotopyLimit_of_interval`
   on the concrete non-Kan moving diagram `pointToWalkingIso : Bool ⥤ Cat_{Type 0}` with
   `𝒜 = Type 0` (`Small.{1} (Type 0)`), exhibiting the exact plug-in interface for the sibling
   homotopy-limit-lifting (`hlift`) scope.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.EnrichedModel
  HigherToposTheory.EnrichedModel.EvaluationMap HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.Examples.CompatibleEnlargementStability

noncomputable section

universe w v

attribute [local instance] enrichedCategory

/-! ### Part 1: `CompatibleModelEnlargement` for `uliftFunctor : Type w ⥤ Type (max w v)` -/

section TypeEnlargement

local instance instTrivialModelType.{t} : ModelCategory (Type t) :=
  trivialModelStructure (Type t)

local instance instWeakEqMonoidalType.{t} : (weakEquivalences (Type t)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial (Type t)

local instance : (uliftFunctor.{v, w}).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts uliftFunctor.{v, w}

/-- `uliftFunctor.{v, w} : Type w ⥤ Type (max w v)` is fully faithful. -/
def fullyFaithful_uliftFunctor : (uliftFunctor.{v, w}).FullyFaithful where
  preimage f := TypeCat.ofHom (fun x ↦ (f (ULift.up x)).down)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `uliftFunctor.{v, w} : Type w ⥤ Type (max w v)` is a `SharedSmallCore` presentable
enlargement with shared `ℵ₀`-presentable strong generator `{PUnit}`. -/
def sharedSmallCore_type : SharedSmallCore (uliftFunctor.{v, w}) where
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

/-- Two-arrow generating family `{∅ ⟶ PUnit, Bool ⟶ PUnit}` in `Type w`. -/
def typeCofGenFamily : Bool → Arrow (Type w)
  | false => Arrow.mk (TypeCat.ofHom (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1}))
  | true => Arrow.mk (TypeCat.ofHom (fun _ : ULift.{w, 0} Bool ↦ PUnit.unit))

/-- The two-arrow generating cofibrations `I₀ = {∅ ⟶ PUnit, Bool ⟶ PUnit}` in `Type w`. -/
def typeCofGen : MorphismProperty (Type w) :=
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
        ext ⟨b⟩
        cases b
        · rfl
        · exact hx.symm⟩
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
        ext ⟨⟨b⟩⟩
        cases b
        · rfl
        · exact hx.symm⟩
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

/-- **Non-Kan compatible same-model enlargement**: `uliftFunctor.{v, w} : Type w ⥤ Type (max w v)`
between the trivial excellent model structures on `Type w` and `Type (max w v)`. -/
def compatibleModelEnlargement_type :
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

/-! ### Part 2: Concrete non-Kan moving witnesses on `Type 0 ⥤ Type 1` -/

section ConcreteTypeWitness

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

/-- The inclusion `[0] ⟶ [1]~` of the source object in `Cat_{Type 0}` (1 object vs. 2 objects). -/
def typePointToWalkingIsoMap :
    (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) ⟶
      (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) :=
  selectObject (Type 0)
    (WalkingIsomorphismObject.source : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)))

/-- The strictly moving diagram `[0] ⟶ [1]~` indexed by `Bool` in `Cat_{Type 0}`. -/
def typePointToWalkingIso : Bool ⥤ EnrichedCat.{0, 1, 0} (Type 0) where
  obj b := Bool.rec (point (Type 0)) (walkingIsomorphism (Type 0)) b
  map {a b} f :=
    match a, b with
    | false, false => 𝟙 (point (Type 0))
    | false, true => typePointToWalkingIsoMap
    | true, false => absurd (leOfHom f) (by decide)
    | true, true => 𝟙 (walkingIsomorphism (Type 0))
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact absurd (leOfHom g) (by decide)
    · exact (Category.comp_id _).symm
    · exact absurd (leOfHom f) (by decide)
    · exact absurd (leOfHom f) (by decide)
    · exact absurd (leOfHom g) (by decide)
    · exact (Category.id_comp _).symm

/-- `typePointToWalkingIso` is strictly non-constant (`1 ≠ 2` objects). -/
example : ¬ Nonempty ((typePointToWalkingIso.obj false : Type) ≃ (typePointToWalkingIso.obj true : Type)) := by
  rintro ⟨e⟩
  have h : WalkingIsomorphismObject.source =
      (WalkingIsomorphismObject.target : WalkingIsomorphismObject.{0} (Type 0)) :=
    e.symm.injective (Subsingleton.elim (α := PUnit.{1}) _ _)
  exact walkingIsomorphism_source_ne_target (Type 0) h

set_option backward.isDefEq.respectTransparency false in
private theorem typePointToWalkingIsoMap_enrichedWeakEquivalence :
    enrichedWeakEquivalences (Type 0) typePointToWalkingIsoMap := by
  refine ⟨fun _ _ ↦ ?_, ⟨fun z ↦ ?_⟩⟩
  · change WeakEquivalence (𝟙 (𝟙_ (Type 0)))
    infer_instance
  · let L := homotopyBase (Type 0)
    let H := localizedModelBase (Type 0)
    let y : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) :=
      ForgetEnrichment.to H
        (C := TransportEnrichment L (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) z
    let s : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) :=
      WalkingIsomorphismObject.source
    refine ⟨ForgetEnrichment.of H
      (C := TransportEnrichment L (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) PUnit.unit,
      ⟨?_⟩⟩
    let mkHom (a b : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) :
        ForgetEnrichment.of H (C := TransportEnrichment L
          (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) a ⟶
          ForgetEnrichment.of H (C := TransportEnrichment L
            (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) b :=
      ForgetEnrichment.homOf H (C := TransportEnrichment L
        (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) (Functor.LaxMonoidal.ε L)
    have hcomp (a b c : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) :
        mkHom a b ≫ mkHom b c = mkHom a c := by
      dsimp only [mkHom]
      rw [← ForgetEnrichment.homOf_comp]
      refine congrArg (ForgetEnrichment.homOf H) ?_
      change (λ_ (𝟙_ H)).inv ≫ (Functor.LaxMonoidal.ε L ⊗ₘ Functor.LaxMonoidal.ε L) ≫
          Functor.LaxMonoidal.μ L (𝟙_ (Type 0)) (𝟙_ (Type 0)) ≫ L.map (λ_ (𝟙_ (Type 0))).hom =
        Functor.LaxMonoidal.ε L
      rw [tensorHom_def', Category.assoc,
        ← Functor.LaxMonoidal.left_unitality (F := L) (𝟙_ (Type 0)),
        leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have hid (a : (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) :
        mkHom a a = 𝟙 _ := by
      have h := ForgetEnrichment.homOf_eId H
        (C := TransportEnrichment L (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0))) a
      change ForgetEnrichment.homOf H (C := TransportEnrichment L
        (walkingIsomorphism (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)))
        (Functor.LaxMonoidal.ε L ≫ L.map (𝟙 (𝟙_ (Type 0)))) = 𝟙 _ at h
      rw [L.map_id, Category.comp_id] at h
      exact h
    exact ⟨mkHom s y, mkHom y s, (hcomp s y s).trans (hid s), (hcomp y s y).trans (hid y)⟩

/-- The bounded generators saturate to a trivial cofibration adding an object. -/
example :
    let source := isExcellentModelCategory_trivial (Type 0)
    let target := isExcellentModelCategory_trivial (Type 1)
    letI := source.enrichedModel
    letI := target.enrichedModel
    let fac := MorphismProperty.factorizationData
      (cofibrations _) (trivialFibrations _) typePointToWalkingIsoMap
    let i := (changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map fac.i
    ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular)
      (G : MorphismProperty (EnrichedCat.{1, 2, 1} (Type 1))),
      letI : Fact (Cardinal.lift.{1, 0} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      (∀ a : G.toSet, IsCardinalPresentable a.val.left (Cardinal.lift.{1, 0} μ) ∧
        IsCardinalPresentable a.val.right (Cardinal.lift.{1, 0} μ)) ∧
      weakSaturation.{1} G i ∧ ¬ Function.Surjective i.obj := by
  dsimp only
  let source := isExcellentModelCategory_trivial (Type 0)
  let target := isExcellentModelCategory_trivial (Type 1)
  let := source.enrichedModel
  let := target.enrichedModel
  let fac := MorphismProperty.factorizationData
    (cofibrations _) (trivialFibrations _) typePointToWalkingIsoMap
  let h := compatibleModelEnlargement_type.{0, 1}
  have hi : enrichedCofibrations (Type 0) fac.i := source.enrichedModel_cofibrations ▸ fac.hi
  have hw : enrichedWeakEquivalences (Type 0) fac.i := by
    rw [← source.enrichedModel_weakEquivalences]
    exact (weakEquivalences _).of_postcomp fac.i fac.p fac.hp.2
      (fac.fac.symm ▸ (source.enrichedModel_weakEquivalences.symm ▸
        typePointToWalkingIsoMap_enrichedWeakEquivalence))
  obtain ⟨μ, _, G, _, hG, hBound⟩ := h.exists_smallPresentable_trivialGenerators_enrichedCat
  refine ⟨μ, inferInstance, G, hBound, hG ▸ ⟨?_, ?_⟩, ?_⟩
  · rw [target.enrichedModel_cofibrations]
    exact h.cofibrations_changeBaseLift hi
  · rw [target.enrichedModel_weakEquivalences, h.enrichedWeakEquivalences_changeBaseLift_iff]
    exact hw
  · have hp : (enrichedCells (Type 0)).rlp fac.p := by
      intro A B f hf
      have hR : (cofibrations (EnrichedCat.{0, 1, 0} (Type 0))).rlp fac.p :=
        (cofibrations_rlp (C := EnrichedCat.{0, 1, 0} (Type 0))).symm ▸ fac.hp
      apply hR
      rw [source.enrichedModel_cofibrations]
      exact le_llp_rlp _ _ hf
    obtain ⟨y, hy⟩ := ((enrichedCells_rlp_iff fac.p).1 hp).1 WalkingIsomorphismObject.target
    intro hsurj
    obtain ⟨⟨x⟩, hx⟩ := hsurj (ULift.up y)
    have hxy : fac.i.obj x = y := congrArg ULift.down hx
    have he := congrArg
      (fun (f : (point (Type 0) : EnrichedCat.{0, 1, 0} (Type 0)) ⟶ walkingIsomorphism (Type 0)) ↦
        f.obj x) fac.fac
    change fac.p.obj (fac.i.obj x) = WalkingIsomorphismObject.source at he
    exact walkingIsomorphism_source_ne_target _ (he.symm.trans ((congrArg fac.p.obj hxy).trans hy))

/-- **Check 1 (Positive moving witness + negative non-example on `Type 0 ⥤ Type 1`)**:
`changeBaseLift uliftFunctor` preserves the strictly moving enriched weak equivalence
`[0] ⟶ [1]~` and reflects that `[1] ⟶ [1]~` is NOT an enriched weak equivalence. -/
example :
    enrichedWeakEquivalences (Type 1)
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map typePointToWalkingIsoMap) ∧
      ¬ enrichedWeakEquivalences (Type 1)
        ((changeBaseLift.{0, 1} uliftFunctor.{1, 0}).map (walkingArrowToIsomorphism (Type 0))) := by
  refine ⟨(compatibleModelEnlargement_type.{0, 1}.enrichedWeakEquivalences_changeBaseLift_iff _).2
    typePointToWalkingIsoMap_enrichedWeakEquivalence, fun hwe ↦ ?_⟩
  have h0 := (compatibleModelEnlargement_type.{0, 1}.enrichedWeakEquivalences_changeBaseLift_iff _).1 hwe
  have hhom := h0.1 WalkingArrow.Obj.target WalkingArrow.Obj.source
  rw [trivialModelStructure_weakEquivalence_iff] at hhom
  let e : (⊥_ (Type 0) : Type 0) :=
    inv ((walkingArrowToIsomorphism (Type 0)).map
      WalkingArrow.Obj.target WalkingArrow.Obj.source) PUnit.unit
  exact (initial.to PEmpty.{1} e).elim

/-- **Check 2 (Non-Kan `hstab` cardinal descent from `Cardinal.{1}` to `Cardinal.{0}`)**:
the source `Type 0` and shape `Boolᵒᵖ` determine a threshold before the compatible
enlargement to `Type 1` is supplied. At this threshold homotopy limit
cones at `⊤` are stable under `Type 1`-small `Cardinal.lift.{1, 0} κ`-filtered colimits. -/
example :
    letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
    letI := (isExcellentModelCategory_trivial (Type 1)).isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{1, 2, 1} (Type 1))
    letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{1, 2, 1} (Type 1)) :=
      hasLimitsOfSizeShrink.{0, 0, 1, 1} _
    ∃ κ_stab : Cardinal.{0}, ∀ (κ : Cardinal.{0}) [Fact κ.IsRegular], κ_stab ≤ κ →
      letI : Fact (Cardinal.lift.{1, 0} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type 1) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{1, 0} κ)]
        (Z : I ⥤ Boolᵒᵖ ⥤ EnrichedCat.{1, 2, 1} (Type 1)) (c : Cocone Z),
        IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
          IsHomotopyLimit (topCone c.pt) := by
  obtain ⟨κ_stab, hκ⟩ :=
    CompatibleModelEnlargement.exists_uniform_small_stabilityCardinal.{0, 1, 1, 2}
      (isExcellentModelCategory_trivial (Type 0)) Bool
  exact ⟨κ_stab, hκ (Type 1) uliftFunctor.{1, 0} (isExcellentModelCategory_trivial (Type 1))
    compatibleModelEnlargement_type.{0, 1}⟩

private theorem type_isCombinatorial : IsCombinatorialModelCategory.{0} (Type 0) :=
  ⟨inferInstance,
   (isExcellentModelCategory_trivial (Type 0)).exists_cofibrationGenerators,
   (isExcellentModelCategory_trivial (Type 0)).exists_trivialCofibrationGenerators⟩

local instance : IsMonoidalModelCategory (Type 0) where
  tensor := (isExcellentModelCategory_trivial (Type 0)).isLeftQuillenBifunctor_tensor
  isCofibrant_unit := (isExcellentModelCategory_trivial (Type 0)).allCofibrant (𝟙_ (Type 0))
  tensorLeft_isLeftAdjoint X := (MonoidalClosed.internalHomAdjunction₂.adj X).isLeftAdjoint
  tensorRight_isLeftAdjoint Y :=
    ((MonoidalClosed.internalHomAdjunction₂.adj Y).ofNatIsoLeft
      ((BraidedCategory.curriedBraidingNatIso (Type 0)).app Y)).isLeftAdjoint

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

@[instance_reducible] private def typeProjective (C : EnrichedCat.{0, 1, 0} (Type 0)) :
    ModelCategory (EnrichedFunctorCategory (Type 0) C (Type 0)) :=
  (exists_projectiveModel (isExcellentModelCategory_trivial (Type 0)) type_isCombinatorial
    isEnrichedModelCategory_self C).choose

local instance (C : EnrichedCat.{0, 1, 0} (Type 0)) :
    ModelCategory (EnrichedFunctorCategory (Type 0) C (Type 0)) := typeProjective C

private theorem typeProjective_isProjective (C : EnrichedCat.{0, 1, 0} (Type 0)) :
    IsProjectiveModel (Type 0) C (Type 0) :=
  (exists_projectiveModel (isExcellentModelCategory_trivial (Type 0)) type_isCombinatorial
    isEnrichedModelCategory_self C).choose_spec

set_option backward.isDefEq.respectTransparency false in
private theorem typePointToWalkingIso_isHomotopyColimit :
    letI := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
    letI := (isExcellentModelCategory_trivial (Type 0)).hasColimitsOfSize_enrichedCat
    IsHomotopyColimit (topCocone typePointToWalkingIso) := by
  let := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
  have : HasColimitsOfSize.{0, 0} (EnrichedCat.{0, 1, 0} (Type 0)) :=
    (isExcellentModelCategory_trivial (Type 0)).hasColimitsOfSize_enrichedCat
  have : HasColimit (belowTopInclusion ⋙ typePointToWalkingIso) :=
    ((isExcellentModelCategory_trivial (Type 0)).hasColimitsOfSize_enrichedCat.has_colimits_of_shape
      (BelowTop Bool)).has_colimit _
  let : Unique (BelowTop Bool) :=
    { default := ⟨false, by decide⟩
      uniq := fun ⟨b, hb⟩ ↦ Subtype.ext (by cases b; rfl; exact (hb rfl).elim) }
  have hcof0 : IsCofibrant (typePointToWalkingIso.obj (default : BelowTop Bool).1) := by
    have hcell : enrichedCells (Type 0) (addObject (Type 0)) := enrichedCells.object
    have hcof : cofibrations (EnrichedCat.{0, 1, 0} (Type 0)) (addObject (Type 0)) := by
      rw [(isExcellentModelCategory_trivial (Type 0)).enrichedModel_cofibrations]
      exact fun _ _ _ hp ↦ hp _ hcell
    have hinit : IsInitial (empty (Type 0)) :=
      IsInitial.ofUniqueHom
        (fun C ↦ { obj := PEmpty.elim, map := fun x ↦ PEmpty.elim x,
                   map_id := fun x ↦ PEmpty.elim x, map_comp := fun x ↦ PEmpty.elim x })
        (fun _ _ ↦ EnrichedFunctor.ext _ (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x))
    exact (isCofibrant_iff_of_isInitial (addObject (Type 0)) hinit).2 ((cofibration_iff _).2 hcof)
  let R : ProjectiveCofibrantReplacement (belowTopInclusion ⋙ typePointToWalkingIso) :=
    { diagram := belowTopInclusion ⋙ typePointToWalkingIso
      hom := 𝟙 _
      weakEquivalence := fun _ ↦ (weakEquivalences _).id_mem _
      cofibrant := fun A B p hp ↦ ⟨fun {f g} sq ↦ by
        have : Cofibration (initial.to (typePointToWalkingIso.obj (default : BelowTop Bool).1)) :=
          hcof0
        have : Fibration (p.app default) := (fibration_iff _).2 (hp.1 default)
        have : WeakEquivalence (p.app default) := (weakEquivalence_iff _).2 (hp.2 default)
        have hlift : HasLiftingProperty
            (initial.to (typePointToWalkingIso.obj (default : BelowTop Bool).1))
            (p.app default) := inferInstance
        let sq0 : CommSq (f.app default) (initial.to _) (p.app default) (g.app default) :=
          ⟨initialIsInitial.hom_ext _ _⟩
        let l0 := (hlift.sq_hasLift sq0).exists_lift.some.l
        have hl0 : l0 ≫ p.app default = g.app default :=
          (hlift.sq_hasLift sq0).exists_lift.some.fac_right
        refine ⟨⟨{
          l :=
            { app := fun j ↦ eqToHom (congrArg _ (Subsingleton.elim j default)) ≫ l0 ≫
                eqToHom (congrArg A.obj (Subsingleton.elim default j))
              naturality := fun j k h ↦ by
                have hj : j = default := Subsingleton.elim _ _
                have hk : k = default := Subsingleton.elim _ _
                subst hj hk
                have hh : h = 𝟙 default := Subsingleton.elim _ _
                subst hh
                simp }
          fac_left := by
            ext j
            have hj : j = default := Subsingleton.elim _ _
            subst hj
            exact initialIsInitial.hom_ext _ _
          fac_right := by
            ext j
            have hj : j = default := Subsingleton.elim _ _
            subst hj
            simp only [NatTrans.comp_app, eqToHom_refl, Category.id_comp, Category.comp_id]
            exact hl0 }⟩⟩⟩ }
  refine ⟨R, ?_⟩
  let iso : colimit R.diagram ≅ typePointToWalkingIso.obj false :=
    { hom := colimit.desc R.diagram ⟨typePointToWalkingIso.obj false, {
        app := fun j ↦ eqToHom (congrArg R.diagram.obj (Subsingleton.elim j default))
        naturality := fun j k h ↦ by
          have hj : j = default := Subsingleton.elim _ _
          have hk : k = default := Subsingleton.elim _ _
          subst hj hk
          have hh : h = 𝟙 default := Subsingleton.elim _ _
          subst hh
          simp }⟩
      inv := colimit.ι R.diagram default
      hom_inv_id := by
        apply colimit.hom_ext
        intro j
        have hj : j = default := Subsingleton.elim _ _
        subst hj
        rw [colimit.ι_desc_assoc]
        simp
      inv_hom_id := by simp; rfl }
  have hcomp : R.comparison (topCocone typePointToWalkingIso) = iso.hom ≫ typePointToWalkingIsoMap := by
    apply colimit.hom_ext
    intro j
    have hj : j = default := Subsingleton.elim _ _
    subst hj
    simp only [ProjectiveCofibrantReplacement.comparison, colimit.ι_desc,
      Cocone.precompose_obj_pt, Cocone.precompose_obj_ι, NatTrans.comp_app, iso]
    rfl
  rw [hcomp]
  have : IsIso iso.hom := ⟨⟨iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩⟩
  have h1 : WeakEquivalence iso.hom :=
    (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso iso.hom)
  have h2 : WeakEquivalence typePointToWalkingIsoMap :=
    (weakEquivalence_iff _).2
      ((isExcellentModelCategory_trivial (Type 0)).enrichedModel_weakEquivalences.symm ▸
        typePointToWalkingIsoMap_enrichedWeakEquivalence)
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _
    ((weakEquivalence_iff _).1 h1) ((weakEquivalence_iff _).1 h2))

/-- **Check 3 (Exact plug-in interface on a non-Kan moving diagram)**:
instantiates `CompatibleModelEnlargement.largeLocalizedDiagram_isHomotopyLimit_of_interval` on
`S = Type 0`, `S' = Type 1`, `𝒜 = Type 0` (`Small.{1} (Type 0)`), and the strictly moving
homotopy colimit diagram `[0] ⟶ [1]~` in `Cat_{Type 0}`, discharging `hstab` and both interval
preservation comparisons automatically and leaving ONLY the disjoint `hlift` hypothesis. -/
example
    (hlift :
      letI := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
      letI := (isExcellentModelCategory_trivial (Type 0)).isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{0, 1, 0} (Type 0))
      letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
      letI := (isExcellentModelCategory_trivial (Type 1)).isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{1, 2, 1} (Type 1))
      letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{1, 2, 1} (Type 1)) :=
        hasLimitsOfSizeShrink.{0, 0, 1, 1} _
      ∀ (D : Boolᵒᵖ ⥤ EnrichedCat.{0, 1, 0} (Type 0)),
        IsHomotopyLimit (topCone D) →
          IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{0, 1} uliftFunctor.{1, 0}))) :
    letI := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
    letI := (isExcellentModelCategory_trivial (Type 1)).isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{1, 2, 1} (Type 1))
    letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{1, 2, 1} (Type 1)) :=
      hasLimitsOfSizeShrink.{0, 0, 1, 1} _
    letI := (isExcellentModelCategory_trivial (Type 1)).hasColimitsOfSize_enrichedCat
    let fac :=
      MorphismProperty.factorizationData
        (cofibrations (EnrichedCat.{1, 2, 1} (Type 1)))
        (trivialFibrations (EnrichedCat.{1, 2, 1} (Type 1)))
        (walkingArrowToIsomorphism.{1} (Type 1))
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{0, 1} uliftFunctor.{1, 0}
      isEnrichedModelCategory_self typePointToWalkingIso
      (fun _ ↦ typeProjective_isProjective _) fac.i)) := by
  let := (isExcellentModelCategory_trivial (Type 1)).enrichedModel
  let fac :=
    MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{1, 2, 1} (Type 1)))
      (trivialFibrations (EnrichedCat.{1, 2, 1} (Type 1)))
      (walkingArrowToIsomorphism.{1} (Type 1))
  have hi' : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  have hwe' : WeakEquivalence fac.p := (weakEquivalence_iff _).2 fac.hp.2
  exact compatibleModelEnlargement_type.{0, 1}.largeLocalizedDiagram_isHomotopyLimit_of_interval
    (Type 0) type_isCombinatorial isEnrichedModelCategory_self typePointToWalkingIso
    (fun _ ↦ typeProjective_isProjective _) fac.i fac.p fac.fac hi' hwe'
    typePointToWalkingIso_isHomotopyColimit hlift

open HigherToposTheory.PresentableUniverseCore HigherToposTheory.PresentableUniverseCartesian
  HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

/-- The moving point-to-walking-isomorphism diagram has its localized limit
over the actual Cartesian continuous presheaves on `Type 0`. -/
example :
    let source := isExcellentModelCategory_trivial (Type 0)
    let ρ := Cardinal.aleph0.{0}
    letI : Fact ρ.IsRegular := Cardinal.fact_isRegular_aleph0
    let V := (isContinuous.{0, 1} (Type 0) ρ).FullSubcategory
    let F := toContinuousPresheaves.{0, 1} (Type 0) ρ
    let M := EnrichedCat.{1, 2, 1} V
    letI := source.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{0, 1} (Type 0) ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{0, 1, 1} source ρ
    letI : HasLimitsOfSize.{1, 1} M := hasLimitsOfSize_of_isLocallyPresentable
    letI : HasLimitsOfSize.{0, 0} M := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
    letI := preservesColimitsOfSize_toContinuousPresheaves.{0, 1} (Type 0) ρ
    letI := preservesColimit_empty_tensorLeft.{0, 1} (Type 0) ρ source.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{0, 1} (Type 0) ρ source.preservesColimits_tensorLeft
    let fac := MorphismProperty.factorizationData (cofibrations (EnrichedCat.{0, 1, 0} (Type 0)))
      (trivialFibrations _) (walkingArrowToIsomorphism.{0} (Type 0))
    ∃ native : ModelCategory M, letI := native
      IsHomotopyLimit (topCone (largeLocalizedDiagram.{0, 1} F isEnrichedModelCategory_self
        typePointToWalkingIso (fun _ ↦ typeProjective_isProjective _)
        (liftLocalizationInterval.{0, 1} F fac.i))) := by
  let source := isExcellentModelCategory_trivial (Type 0)
  let := source.enrichedModel
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let fac := MorphismProperty.factorizationData (cofibrations (EnrichedCat.{0, 1, 0} (Type 0)))
    (trivialFibrations _) (walkingArrowToIsomorphism.{0} (Type 0))
  obtain ⟨κ, _, hκ, G, hG, hL, hR, hI, hJ, native, hC, hW, hi, he, hc⟩ :=
    source.largeLocalizedDiagram_isHomotopyLimit_nativeContinuousPresheaves.{0, 1, 1}
      Cardinal.aleph0.{0} (Type 0) type_isCombinatorial isEnrichedModelCategory_self
      typePointToWalkingIso (fun _ ↦ typeProjective_isProjective _) fac.i fac.p fac.fac
      ((cofibration_iff _).2 fac.hi) ((weakEquivalence_iff _).2 fac.hp.2)
      typePointToWalkingIso_isHomotopyColimit
  exact ⟨native, hc⟩

end ConcreteTypeWitness

end

end HigherToposTheory.Examples.CompatibleEnlargementStability
