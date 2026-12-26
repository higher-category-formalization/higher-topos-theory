module

import HigherToposTheory.Chapter3.EnrichedModel.KanLargeLocalizedDiagram
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Concrete moving witness for unconditional universe-enlarged HTT Corollary A.3.6.18

Instantiates `HigherToposTheory.EnrichedModel.kanLargeLocalizedDiagram_isHomotopyLimit` on:
* `S = SSet.{0}` and `S' = SSet.{1}` with `J = SSet.uliftFunctor.{1, 0}`;
* the large combinatorial simplicial model category `𝒜 = SSet.{0}` (`Type 1`, `Small.{1} SSet.{0}`),
  enriched over itself by internal homs;
* the strictly non-constant diagram `pointToWalkingIso : Bool ⥤ Cat_{SSet.{0}}` sending `false`
  to the one-object simplicial category `[0]` and `true` to the two-object walking isomorphism
  `[1]~` (with no cofibrancy assumption on `[1]~`);
* an explicit localization interval `i : [1] ⟶ E`, `e : E ⟶ [1]~` obtained by factoring
  `walkingArrowToIsomorphism SSet.{0}` into a cofibration followed by a trivial fibration;

and proves unconditionally that the large localized diagram
`b ↦ (J_!(SSet.{0}_f^{pointToWalkingIso b}))[(W_b)⁻¹]` in `Boolᵒᵖ ⥤ Cat_{SSet.{1}}`
is a homotopy limit diagram at `⊤ = true` (`IsHomotopyLimit (topCone ...)`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.EvaluationMap
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.Examples.KanLargeLocalizedDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] enrichedCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

attribute [local instance] isMonoidal_weakEquivalences_kan

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

private theorem sSet_isCombinatorial : IsCombinatorialModelCategory.{0} SSet.{0} :=
  ⟨KanModelStructure.combinatorial.1,
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩,
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩⟩

@[instance_reducible] private def sSetProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial
    isEnrichedModelCategory_self C).choose

local instance (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) := sSetProjective C

private theorem sSetProjective_isProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    IsProjectiveModel SSet.{0} C SSet.{0} :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial
    isEnrichedModelCategory_self C).choose_spec

/-- The inclusion of the source object `[0] ⟶ [1]~` in `Cat_Δ`. -/
def pointToWalkingIsoMap : (point SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) ⟶
    (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) :=
  selectObject SSet.{0} (WalkingIsomorphismObject.source :
    (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}))

/-- The strictly moving diagram `[0] ⟶ [1]~` indexed by `Bool` (`false < true`). -/
def pointToWalkingIso : Bool ⥤ EnrichedCat.{0, 1, 0} SSet.{0} where
  obj b := Bool.rec (point SSet.{0}) (walkingIsomorphism SSet.{0}) b
  map {a b} f :=
    match a, b with
    | false, false => 𝟙 (point SSet.{0})
    | false, true => pointToWalkingIsoMap
    | true, false => absurd (leOfHom f) (by decide)
    | true, true => 𝟙 (walkingIsomorphism SSet.{0})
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

/-- `[0]` and `[1]~` have different cardinalities of objects, so `pointToWalkingIso` is
strictly non-constant. -/
example : ¬ Nonempty ((pointToWalkingIso.obj false : Type) ≃ (pointToWalkingIso.obj true : Type)) := by
  rintro ⟨e⟩
  have h : WalkingIsomorphismObject.source =
      (WalkingIsomorphismObject.target : WalkingIsomorphismObject.{0} SSet.{0}) :=
    e.symm.injective (Subsingleton.elim (α := PUnit.{1}) _ _)
  exact walkingIsomorphism_source_ne_target SSet.{0} h

private theorem pointToWalkingIsoMap_weakEquivalence :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    WeakEquivalence pointToWalkingIsoMap := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  rw [weakEquivalence_iff, isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences]
  refine ⟨fun x y ↦ ?_, ⟨fun z ↦ ?_⟩⟩
  · change WeakEquivalence (𝟙 (𝟙_ SSet.{0}))
    infer_instance
  · let L := homotopyBase SSet.{0}
    let H := LocalizedMonoidal (weakEquivalences SSet.{0}).Q (weakEquivalences SSet.{0}) (Iso.refl _)
    let y : (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) :=
      ForgetEnrichment.to H
        (C := TransportEnrichment L (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) z
    let s : (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) :=
      WalkingIsomorphismObject.source
    refine ⟨ForgetEnrichment.of H
      (C := TransportEnrichment L (point SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) PUnit.unit,
      ⟨?_⟩⟩
    let mkHom (a b : (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) :
        ForgetEnrichment.of H (C := TransportEnrichment L
          (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) a ⟶
          ForgetEnrichment.of H (C := TransportEnrichment L
            (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) b :=
      ForgetEnrichment.homOf H (C := TransportEnrichment L
        (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) (Functor.LaxMonoidal.ε L)
    have hcomp (a b c : (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) :
        mkHom a b ≫ mkHom b c = mkHom a c := by
      dsimp only [mkHom]
      rw [← ForgetEnrichment.homOf_comp]
      refine congrArg (ForgetEnrichment.homOf H) ?_
      change (λ_ (𝟙_ H)).inv ≫ (Functor.LaxMonoidal.ε L ⊗ₘ Functor.LaxMonoidal.ε L) ≫
          Functor.LaxMonoidal.μ L (𝟙_ SSet.{0}) (𝟙_ SSet.{0}) ≫ L.map (λ_ (𝟙_ SSet.{0})).hom =
        Functor.LaxMonoidal.ε L
      rw [tensorHom_def', Category.assoc,
        ← Functor.LaxMonoidal.left_unitality (F := L) (𝟙_ SSet.{0}),
        leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have hid (a : (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) :
        mkHom a a = 𝟙 _ := by
      have h := ForgetEnrichment.homOf_eId H
        (C := TransportEnrichment L (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) a
      change ForgetEnrichment.homOf H (C := TransportEnrichment L
        (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}))
        (Functor.LaxMonoidal.ε L ≫ L.map (𝟙 (𝟙_ SSet.{0}))) = 𝟙 _ at h
      rw [L.map_id, Category.comp_id] at h
      exact h
    exact ⟨mkHom s y, mkHom y s, (hcomp s y s).trans (hid s), (hcomp y s y).trans (hid y)⟩

private theorem point_isCofibrant :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    IsCofibrant (point SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have hcell : enrichedCells SSet.{0} (addObject SSet.{0}) := enrichedCells.object
  have hcof : cofibrations (EnrichedCat.{0, 1, 0} SSet.{0}) (addObject SSet.{0}) := by
    rw [isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations]
    exact fun _ _ _ hp ↦ hp _ hcell
  have hinit : IsInitial (empty SSet.{0}) :=
    IsInitial.ofUniqueHom
      (fun C ↦ { obj := PEmpty.elim, map := fun x ↦ PEmpty.elim x,
                 map_id := fun x ↦ PEmpty.elim x, map_comp := fun x ↦ PEmpty.elim x })
      (fun _ _ ↦ EnrichedFunctor.ext _ (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x))
  exact (isCofibrant_iff_of_isInitial (addObject SSet.{0}) hinit).2 ((cofibration_iff _).2 hcof)

private theorem pointToWalkingIso_isHomotopyColimit :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    letI := isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
    IsHomotopyColimit (topCocone pointToWalkingIso) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have : HasColimitsOfSize.{0, 0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
  have : HasColimit (belowTopInclusion ⋙ pointToWalkingIso) :=
    (isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat.has_colimits_of_shape
      (BelowTop Bool)).has_colimit _
  let : Unique (BelowTop Bool) :=
    { default := ⟨false, by decide⟩
      uniq := fun ⟨b, hb⟩ ↦ Subtype.ext (by cases b; rfl; exact (hb rfl).elim) }
  have hcof0 : IsCofibrant (pointToWalkingIso.obj (default : BelowTop Bool).1) :=
    point_isCofibrant
  let R : ProjectiveCofibrantReplacement (belowTopInclusion ⋙ pointToWalkingIso) :=
    { diagram := belowTopInclusion ⋙ pointToWalkingIso
      hom := 𝟙 _
      weakEquivalence := fun _ ↦ (weakEquivalences _).id_mem _
      cofibrant := fun A B p hp ↦ ⟨fun {f g} sq ↦ by
        have : Cofibration (initial.to (pointToWalkingIso.obj (default : BelowTop Bool).1)) :=
          hcof0
        have : Fibration (p.app default) := (fibration_iff _).2 (hp.1 default)
        have : WeakEquivalence (p.app default) := (weakEquivalence_iff _).2 (hp.2 default)
        have hlift : HasLiftingProperty
            (initial.to (pointToWalkingIso.obj (default : BelowTop Bool).1))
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
            simpa using hl0 }⟩⟩⟩ }
  refine ⟨R, ?_⟩
  let iso : colimit R.diagram ≅ pointToWalkingIso.obj false :=
    { hom := colimit.desc R.diagram ⟨pointToWalkingIso.obj false, {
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
        simp
      inv_hom_id := by simp; rfl }
  have hcomp : R.comparison (topCocone pointToWalkingIso) = iso.hom ≫ pointToWalkingIsoMap := by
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
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _
    ((weakEquivalence_iff _).1 h1)
    ((weakEquivalence_iff _).1 pointToWalkingIsoMap_weakEquivalence))

/-- Concrete localization interval `walkingArrow (𝟙_ SSet.{0}) ⟶ E ⟶ walkingIsomorphism SSet.{0}`
obtained by factoring `walkingArrowToIsomorphism SSet.{0}` in `Cat_{SSet.{0}}`. -/
def concreteIntervalFac :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (cofibrations (EnrichedCat.{0, 1, 0} SSet.{0})).MapFactorizationData
      (trivialFibrations (EnrichedCat.{0, 1, 0} SSet.{0}))
      (walkingArrowToIsomorphism SSet.{0}) :=
  letI := isExcellentModelCategory_kan.{0}.enrichedModel
  MorphismProperty.factorizationData _ _ (walkingArrowToIsomorphism SSet.{0})

/-- Bundled A.3.5.1 localization interval in `Cat_{SSet.{0}}` from `concreteIntervalFac`. -/
def concreteSourceInterval :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    EnrichedLocalizationInterval SSet.{0} :=
  letI := isExcellentModelCategory_kan.{0}.enrichedModel
  { obj := concreteIntervalFac.Z
    i := concreteIntervalFac.i
    e := concreteIntervalFac.p
    fac := concreteIntervalFac.fac
    cof := (cofibration_iff _).2 concreteIntervalFac.hi
    we := (weakEquivalence_iff _).2 concreteIntervalFac.hp.2 }

/-- Independent concrete localization interval `walkingArrow (𝟙_ SSet.{1}) ⟶ E' ⟶ [1]~_{SSet.{1}}`
obtained by factoring `walkingArrowToIsomorphism SSet.{1}` directly in `Cat_{SSet.{1}}`. -/
def concreteTargetIntervalFac :
    letI := isExcellentModelCategory_kan.{1}.enrichedModel
    (cofibrations (EnrichedCat.{1, 2, 1} SSet.{1})).MapFactorizationData
      (trivialFibrations (EnrichedCat.{1, 2, 1} SSet.{1}))
      (walkingArrowToIsomorphism.{1} SSet.{1}) :=
  letI := isExcellentModelCategory_kan.{1}.enrichedModel
  MorphismProperty.factorizationData _ _ (walkingArrowToIsomorphism.{1} SSet.{1})

/-- **Check 1 (Transported A.3.5.1 interval and A.3.5.4 recognition)**:
transporting `concreteSourceInterval` along `SSet.uliftFunctor.{1, 0}` yields an actual A.3.5.1
localization interval in `Cat_{SSet.{1}}`, and `kanLargeLocalizedDiagram_exists_extension_iff`
recognizes `(largeLocalizedDiagram ... (liftLocalizationInterval ...)).obj (Opposite.op true)`
as the intended localization against any fibrant target `D : Cat_{SSet.{1}}`. -/
example {D : EnrichedCat.{1, 2, 1} SSet.{1}}
    (hD : letI := isExcellentModelCategory_kan.{1}.enrichedModel; IsFibrant D)
    (f₀ : largeFibrantDiagram.{0, 1} (𝒜 := SSet.{0}) SSet.uliftFunctor.{1, 0}
      (pointToWalkingIso.obj true) ⟶ D) :
    letI := isExcellentModelCategory_kan.{1}.enrichedModel
    letI := isExcellentModelCategory_kan.{1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimit (Functor.empty.{0} SSet.{0}) SSet.uliftFunctor.{1, 0} :=
      preservesColimit_empty_ssetULift.{0, 1}
    (kanTransportLocalizationInterval.{0, 1} concreteSourceInterval).i ≫
        (kanTransportLocalizationInterval.{0, 1} concreteSourceInterval).e =
      walkingArrowToIsomorphism.{1} SSet.{1} ∧
    ((∃ f : (largeLocalizedDiagram.{0, 1} SSet.uliftFunctor.{1, 0}
        isEnrichedModelCategory_self pointToWalkingIso
        (fun _ ↦ sSetProjective_isProjective _)
        (liftLocalizationInterval.{0, 1} SSet.uliftFunctor.{1, 0}
          concreteIntervalFac.i)).obj (Opposite.op true) ⟶ D,
        toEnrichedLocalization
          (liftLocalizationInterval.{0, 1} SSet.uliftFunctor.{1, 0} concreteIntervalFac.i)
          (largeFamily (𝒜 := SSet.{0}) SSet.uliftFunctor.{1, 0}
            (pointToWalkingIso.obj true)) ≫ f = f₀) ↔
      ∀ w, IsIso (localizedClassifiedEdge
        (largeFamily (𝒜 := SSet.{0}) SSet.uliftFunctor.{1, 0}
          (pointToWalkingIso.obj true) w ≫ f₀))) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have hi : Cofibration concreteIntervalFac.i := (cofibration_iff _).2 concreteIntervalFac.hi
  have hwe : WeakEquivalence concreteIntervalFac.p :=
    (weakEquivalence_iff _).2 concreteIntervalFac.hp.2
  refine ⟨?_, kanLargeLocalizedDiagram_exists_extension_iff.{0, 1} SSet.{0}
    isEnrichedModelCategory_self pointToWalkingIso (fun _ ↦ sSetProjective_isProjective _)
    concreteIntervalFac.i concreteIntervalFac.p concreteIntervalFac.fac hi hwe
    (Opposite.op true) hD f₀⟩
  exact @EnrichedLocalizationInterval.fac SSet.{1} _ _ _ _ _
    isExcellentModelCategory_kan.{1}.enrichedModel
    (kanTransportLocalizationInterval.{0, 1} concreteSourceInterval)

/-- **Check 2 (Concrete moving witness for the transported interval)**:
for `𝒜 = SSet.{0}` (`Small.{1} SSet.{0}`) and the strictly non-constant homotopy colimit diagram
`[0] ⟶ [1]~` in `Cat_{SSet.{0}}`, the large localized diagram formed with the transported
interval in `Boolᵒᵖ ⥤ Cat_{SSet.{1}}` is a homotopy limit diagram at `⊤ = true`. -/
example :
    letI := isExcellentModelCategory_kan.{1}.enrichedModel
    letI := isExcellentModelCategory_kan.{1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{1, 2, 1} SSet.{1})
    letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{1, 2, 1} SSet.{1}) :=
      hasLimitsOfSizeShrink.{0, 0, 1, 1} _
    letI := isExcellentModelCategory_kan.{1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{1, 0} :=
      preservesColimits_ssetULift.{0, 1}
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{0, 1}
      SSet.uliftFunctor.{1, 0} isEnrichedModelCategory_self pointToWalkingIso
      (fun _ ↦ sSetProjective_isProjective _)
      (liftLocalizationInterval.{0, 1} SSet.uliftFunctor.{1, 0} concreteIntervalFac.i))) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have hi : Cofibration concreteIntervalFac.i := (cofibration_iff _).2 concreteIntervalFac.hi
  have hwe : WeakEquivalence concreteIntervalFac.p := (weakEquivalence_iff _).2 concreteIntervalFac.hp.2
  exact kanLargeLocalizedDiagram_isHomotopyLimit.{0, 1} SSet.{0}
    sSet_isCombinatorial isEnrichedModelCategory_self pointToWalkingIso
    (fun _ ↦ sSetProjective_isProjective _)
    concreteIntervalFac.i concreteIntervalFac.p concreteIntervalFac.fac hi hwe
    pointToWalkingIso_isHomotopyColimit

/-- **Check 3 (Concrete moving witness for an independently factored target interval in
`Cat_{SSet.{1}}`)**: instantiating `kanLargeLocalizedDiagram_isHomotopyLimit_of_interval` on
`concreteTargetIntervalFac` (factored directly in `Cat_{SSet.{1}}`, not transported from
`Cat_{SSet.{0}}`). -/
example :
    letI := isExcellentModelCategory_kan.{1}.enrichedModel
    letI := isExcellentModelCategory_kan.{1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{1, 2, 1} SSet.{1})
    letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{1, 2, 1} SSet.{1}) :=
      hasLimitsOfSizeShrink.{0, 0, 1, 1} _
    letI := isExcellentModelCategory_kan.{1}.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{0, 1}
      SSet.uliftFunctor.{1, 0} isEnrichedModelCategory_self pointToWalkingIso
      (fun _ ↦ sSetProjective_isProjective _)
      concreteTargetIntervalFac.i)) := by
  let := isExcellentModelCategory_kan.{1}.enrichedModel
  have hi' : Cofibration concreteTargetIntervalFac.i :=
    (cofibration_iff _).2 concreteTargetIntervalFac.hi
  have hwe' : WeakEquivalence concreteTargetIntervalFac.p :=
    (weakEquivalence_iff _).2 concreteTargetIntervalFac.hp.2
  exact kanLargeLocalizedDiagram_isHomotopyLimit_of_interval.{0, 1} SSet.{0}
    sSet_isCombinatorial isEnrichedModelCategory_self pointToWalkingIso
    (fun _ ↦ sSetProjective_isProjective _)
    concreteTargetIntervalFac.i concreteTargetIntervalFac.p concreteTargetIntervalFac.fac
    hi' hwe' pointToWalkingIso_isHomotopyColimit

end

end HigherToposTheory.Examples.KanLargeLocalizedDiagram
