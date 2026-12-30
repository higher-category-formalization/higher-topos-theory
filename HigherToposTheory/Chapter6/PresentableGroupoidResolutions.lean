module

public import HigherToposTheory.Chapter6.GroupoidObjectsStronglyReflective
public import HigherToposTheory.Chapter6.GroupoidResolutionReflectivity
public import HigherToposTheory.Chapter6.CechNerveFunctor
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter2.FibrationClasses

/-!
# Unconditional generated groupoid resolutions for presentable ∞-categories

[HTT Remark 6.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=576)
(April 2017, printed p. 558, §6.1.4): in a presentable ∞-category `C`, every simplicial
resolution admits a map to a groupoid resolution that is initial with respect to mapping
spaces into groupoid resolutions, matching the localization of simplicial objects at
groupoid objects via the forgetful equivalence `Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)`.

This module combines the unconditional strong reflectivity of `Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)`
(HTT Proposition 6.1.2.9, `GroupoidObjectsStronglyReflective`) with the resolution-level
equivalence criteria (`GroupoidResolutionReflectivity`) and the trivial Kan fibration
`simplicialResolutions C ⟶ simplicialObjectCategory C` (`CechNerveFunctor`), removing any
effectiveness hypothesis on groupoid objects:

* `small_simplexCategoryNerve_op`, `hasSimplicialRealizations_of_simplicialColimits`,
  `hasSimplicialRealizations_of_admitsSmallColimits`, and
  `hasSimplicialRealizations_of_isPresentable`: every quasicategory admitting small
  simplicial colimits (in particular every presentable quasicategory) satisfies
  `GroupoidResolution.HasSimplicialRealizations`.
* `hasZeroTruncationLimits_of_admitsSmallLimits`,
  `hasZeroTruncationLimits_of_isPresentable_max`, and
  `hasZeroTruncationLimits_of_isPresentable`: small limits (hence presentability by HTT
  Corollary 5.5.2.4) supply `GroupoidResolution.HasZeroTruncationLimits`.
* `isReflectiveSubcategory_groupoidObjectProperty_of_isPresentable`,
  `hasGroupoidLocalizations_of_isPresentable`,
  `generatesGroupoidResolutions_of_isPresentable`,
  `exists_exhibitsGroupoidResolution_of_isPresentable`, and
  `exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable` (together with
  arbitrary-ambient-universe `_of_presentable_simplicialObjects` counterparts):
  unconditional groupoid localizations and generated groupoid resolutions compatible with
  HTT Lemmas 6.1.4.5 and 6.1.4.6 and unique up to homotopy.
* `simplicialResolutionsForget`, `groupoidResolutionProperty`, `groupoidResolutions`,
  `groupoidResolutionsForget`, `trivialKanFibrations_groupoidResolutionsForget`,
  `isLocalizationMorphism_groupoidResolutionProperty_iff`,
  `HasGroupoidResolutionLocalizations`,
  `isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty`,
  `isReflectiveSubcategory_groupoidResolutionProperty_iff_groupoidObjectProperty`,
  `isPresentableQuasicategory_simplicialResolutions`, and
  `isStronglyReflectiveSubcategory_groupoidResolutionProperty`: explicit transport of the
  reflective (and strongly reflective) localization onto `groupoidResolutions C ⊆
  simplicialResolutions C` across the trivial Kan fibration `Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.GroupoidResolutionReflectivity
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization
  (AdmitsSmallLimits IsStronglyReflectiveSubcategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w a

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Simplicial realizations and zero-truncation limits from presentability -/

/-- `N(Δ)ᵒᵖ` is degreewise `w`-small for every universe `w`, since each level of `N(Δ)` is in
bijection with composable arrows in `SimplexCategory : Type 0`. -/
private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{w} (simplexCategoryNerve.{v}).op := by
  intro d
  change Small.{w} (ComposableArrows (AsSmall.{v} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let n := (SimplexCategory.rev.obj d.unop).len
  let e :
      ComposableArrows (AsSmall.{v} SimplexCategory) n ≃
        ULift.{w} (ComposableArrows SimplexCategory n) :=
    { toFun F := ULift.up (F ⋙ AsSmall.down)
      invFun G := G.down ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }
  exact small_of_injective e.injective

/-- Existence of colimit cones over `N(Δ)ᵒᵖ` yields `HasSimplicialRealizations`. -/
theorem hasSimplicialRealizations_of_simplicialColimits {C : SSet.{v}}
    (hColim : ∀ U : SimplicialObjectIn C,
      ∃ c : simplicialRightCone (simplexCategoryNerve.{v}).op ⟶ C,
        simplicialRightConeDiagram.app (simplexCategoryNerve.{v}).op ≫ c = U ∧
          IsColimitDiagram c) :
    HasSimplicialRealizations C := by
  intro U
  obtain ⟨c, hc, hCol⟩ := hColim U
  let V : AugmentedSimplicialObjectIn C := (augmentedSimplicialObjectConeEquiv C).symm c
  have hEq : augmentedSimplicialObjectConeEquiv C V = c := Equiv.apply_symm_apply _ _
  refine ⟨V, ?_, hEq.symm ▸ hCol⟩
  rw [← augmentedSimplicialObjectConeEquiv_inl, hEq]
  exact hc

/-- Every simplicial set admitting `w`-small colimits admits geometric realizations of all
simplicial objects. -/
theorem hasSimplicialRealizations_of_admitsSmallColimits {C : SSet.{v}}
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, v} C) :
    HasSimplicialRealizations C :=
  let : FunctorToTypes.Small.{w} (simplexCategoryNerve.{v}).op := small_simplexCategoryNerve_op
  hasSimplicialRealizations_of_simplicialColimits fun U ↦ hColim U

/-- Every presentable quasicategory admits geometric realizations of all simplicial objects. -/
theorem hasSimplicialRealizations_of_isPresentable {C : SSet.{v}}
    (hC : IsPresentableQuasicategory.{w, v} C) :
    HasSimplicialRealizations C :=
  hasSimplicialRealizations_of_admitsSmallColimits hC.2

private theorem small_of_finite_sset (K : SSet.{v}) [K.Finite] :
    FunctorToTypes.Small.{w} K := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K.obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{w} (Fin n) ≃ Fin n).symm)

/-- Any simplicial set admitting `w`-small limits admits the finite comma limits required by
`HasZeroTruncationLimits`. -/
theorem hasZeroTruncationLimits_of_admitsSmallLimits {C : SSet.{v}}
    (hLim : AdmitsSmallLimits.{w, v} C) :
    HasZeroTruncationLimits C :=
  hasZeroTruncationLimits_of_finiteLimits fun K _ d ↦
    let : FunctorToTypes.Small.{w} K := small_of_finite_sset K
    hLim d

/-- Every presentable quasicategory in an arbitrary ambient universe `max (w + 1) a` admits
zero-truncation Čech comma limits (via HTT Corollary 5.5.2.4). -/
theorem hasZeroTruncationLimits_of_isPresentable_max {C : SSet.{max (w + 1) a}}
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C) :
    HasZeroTruncationLimits C := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact hasZeroTruncationLimits_of_admitsSmallLimits fun {_} _ d ↦ hC.exists_limitDiagram d

/-- Every presentable quasicategory `C : SSet.{u + 1}` admits zero-truncation Čech comma limits. -/
theorem hasZeroTruncationLimits_of_isPresentable {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    HasZeroTruncationLimits C :=
  hasZeroTruncationLimits_of_isPresentable_max.{u, u} hC

/-! ### Section 2: Unconditional reflectivity and generated groupoid resolutions -/

/-- Reflectivity of `Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` in an arbitrary ambient universe `max (w + 1) a`,
assuming presentability of `C` and of `Fun(N(Δ)ᵒᵖ, C)`. -/
theorem isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    IsReflectiveSubcategory (groupoidObjectProperty C) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact (isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects hC hFun).1

/-- Existence of `Gpd(C)`-localization morphisms for every simplicial object in an arbitrary
ambient universe `max (w + 1) a`, assuming presentability of `C` and of `Fun(N(Δ)ᵒᵖ, C)`. -/
theorem hasGroupoidLocalizations_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    HasGroupoidLocalizations C := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact isReflectiveSubcategory_groupoidObjectProperty_iff.1
    (isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects hC hFun)

/-- Unconditional `GeneratesGroupoidResolutions C` in an arbitrary ambient universe
`max (w + 1) a`, assuming presentability of `C` and of `Fun(N(Δ)ᵒᵖ, C)`. -/
theorem generatesGroupoidResolutions_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    GeneratesGroupoidResolutions C :=
  (generatesGroupoidResolutions_iff_isReflectiveSubcategory
    (hasSimplicialRealizations_of_isPresentable hC)).2
    (isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects hC hFun)

/-- Existence of a generated groupoid resolution for any simplicial resolution `U` in an
arbitrary ambient universe `max (w + 1) a`, without assuming effective groupoid objects. -/
theorem exists_exhibitsGroupoidResolution_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C))
    {U : AugmentedSimplicialObjectIn C} (hU : IsResolution U) :
    ∃ f : (Δ[1] : SSet.{max (w + 1) a}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ ExhibitsGroupoidResolution f :=
  generatesGroupoidResolutions_of_presentable_simplicialObjects hC hFun U hU

/-- Generated groupoid resolution in an arbitrary ambient universe `max (w + 1) a`, bundled with
HTT Lemmas 6.1.4.5 and 6.1.4.6 and uniqueness up to homotopy, without assuming effective
groupoid objects. -/
theorem exists_exhibitsGroupoidResolution_with_lemmas_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C))
    {U : AugmentedSimplicialObjectIn C} (hU : IsResolution U) :
    ∃ f : (Δ[1] : SSet.{max (w + 1) a}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ ExhibitsGroupoidResolution f ∧
        (∀ W : AugmentedSimplicialObjectIn C, IsGroupoidObject W.forget →
          IsIso (precomposition f (functionSpaceVertexEquiv _ C W))) ∧
        IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (componentAt f augmentedEmptyVertex)))) ∧
        IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
          (componentAt f (augmentedSimplexVertex 0))))) ∧
        (∀ f' : (Δ[1] : SSet.{max (w + 1) a}) ⟶ augmentedSimplicialObjectCategory C,
          endpointDiagram f' 1 = U → ExhibitsGroupoidResolution f' →
            AreHomotopic (endpointDiagram f 0) (endpointDiagram f' 0)) := by
  obtain ⟨f, hf₁, hf, h₅, hAug, hZero⟩ := exists_exhibitsGroupoidResolution_with_lemmas
    (hasSimplicialRealizations_of_isPresentable hC)
    (hasZeroTruncationLimits_of_isPresentable_max hC)
    (isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects hC hFun) hU
  exact ⟨f, hf₁, hf, h₅, hAug, hZero, fun f' hf'₁ hf' ↦
    areHomotopic_target_of_exhibitsGroupoidResolution hf hf' (hf₁.trans hf'₁.symm)⟩

/-- Unconditional reflectivity of `Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` for every presentable quasicategory
`C : SSet.{u + 1}` (HTT Proposition 6.1.2.9 / Remark 6.1.4.4). -/
theorem isReflectiveSubcategory_groupoidObjectProperty_of_isPresentable {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsReflectiveSubcategory (groupoidObjectProperty C) :=
  (isStronglyReflectiveSubcategory_groupoidObjectProperty hC).1

/-- Every simplicial object of a presentable quasicategory `C : SSet.{u + 1}` admits a
`Gpd(C)`-localization morphism (HTT Proposition 5.2.7.8 / Remark 6.1.4.4). -/
theorem hasGroupoidLocalizations_of_isPresentable {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    HasGroupoidLocalizations C :=
  hasGroupoidLocalizations_of_presentable_simplicialObjects.{u, u} hC
    (isPresentableQuasicategory_simplicialObjectCategory hC)

/-- **HTT Remark 6.1.4.4.** Every presentable quasicategory `C : SSet.{u + 1}` unconditionally
generates groupoid resolutions for all of its simplicial resolutions. -/
theorem generatesGroupoidResolutions_of_isPresentable {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    GeneratesGroupoidResolutions C :=
  generatesGroupoidResolutions_of_presentable_simplicialObjects.{u, u} hC
    (isPresentableQuasicategory_simplicialObjectCategory hC)

/-- **HTT Remark 6.1.4.4, existence.** In a presentable quasicategory `C : SSet.{u + 1}`, every
simplicial resolution `U` admits an augmented morphism `f` with source `U` satisfying
`ExhibitsGroupoidResolution f`, with no effectiveness assumption on groupoid objects. -/
theorem exists_exhibitsGroupoidResolution_of_isPresentable {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {U : AugmentedSimplicialObjectIn C} (hU : IsResolution U) :
    ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ ExhibitsGroupoidResolution f :=
  generatesGroupoidResolutions_of_isPresentable hC U hU

/-- **HTT Remark 6.1.4.4 with Lemmas 6.1.4.5 and 6.1.4.6.** In a presentable quasicategory
`C : SSet.{u + 1}`, every simplicial resolution `U` admits a generated groupoid resolution
`f : U ⟶ V` such that precomposition with `f` is invertible on mapping spaces into any
augmented simplicial object with groupoid underlying diagram (6.1.4.5), the induced maps at
`[-1]` and `[0]` are equivalences in `C` (6.1.4.6), and `V` is unique up to homotopy among
generated groupoid resolutions of `U`. -/
theorem exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {U : AugmentedSimplicialObjectIn C} (hU : IsResolution U) :
    ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ ExhibitsGroupoidResolution f ∧
        (∀ W : AugmentedSimplicialObjectIn C, IsGroupoidObject W.forget →
          IsIso (precomposition f (functionSpaceVertexEquiv _ C W))) ∧
        IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (componentAt f augmentedEmptyVertex)))) ∧
        IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
          (componentAt f (augmentedSimplexVertex 0))))) ∧
        (∀ f' : (Δ[1] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectCategory C,
          endpointDiagram f' 1 = U → ExhibitsGroupoidResolution f' →
            AreHomotopic (endpointDiagram f 0) (endpointDiagram f' 0)) :=
  exists_exhibitsGroupoidResolution_with_lemmas_of_presentable_simplicialObjects.{u, u} hC
    (isPresentableQuasicategory_simplicialObjectCategory hC) hU

/-! ### Section 3: Explicit transport to the quasicategory of simplicial resolutions -/

/-- `simplicialResolutionProperty C` (`CechNerveFunctor`) and `GroupoidResolution.resolutionObjects C`
(`GroupoidResolutionMappings`) coincide definitionally. -/
theorem simplicialResolutionProperty_eq_resolutionObjects (C : SSet.{v}) :
    simplicialResolutionProperty C = resolutionObjects C :=
  rfl

/-- `simplicialResolutions C` (`CechNerveFunctor`) is definitionally
`fullSubcategory (augmentedSimplicialObjectCategory C) (GroupoidResolution.resolutionObjects C)`. -/
theorem simplicialResolutions_eq_fullSubcategory_resolutionObjects (C : SSet.{v}) :
    simplicialResolutions C =
      fullSubcategory (augmentedSimplicialObjectCategory C) (resolutionObjects C) :=
  rfl

/-- The forgetful restriction `Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)` dropping the colimit augmentation. -/
def simplicialResolutionsForget (C : SSet.{v}) :
    (simplicialResolutions C : SSet.{v}) ⟶ simplicialObjectCategory C :=
  (simplicialResolutions C).ι ≫ forgetMap C

/-- When `C` admits geometric realizations of simplicial objects, `simplicialResolutionsForget C`
is a trivial Kan fibration (`trivialKanFibrations_simplicialResolutionsForget`). -/
theorem trivialKanFibrations_simplicialResolutionsForget_of_hasSimplicialRealizations
    {C : SSet.{v}} [C.Quasicategory] (hReal : HasSimplicialRealizations C) :
    trivialKanFibrations (simplicialResolutionsForget C) :=
  trivialKanFibrations_simplicialResolutionsForget hReal

/-- For every presentable quasicategory `C`, the forgetful restriction
`simplicialResolutionsForget C : Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialResolutionsForget_of_isPresentable
    {C : SSet.{v}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, v} C) :
    trivialKanFibrations (simplicialResolutionsForget C) :=
  trivialKanFibrations_simplicialResolutionsForget (hasSimplicialRealizations_of_isPresentable hC)

/-- Object property on `h(Res(C))` selecting the groupoid resolutions of `C`. -/
def groupoidResolutionProperty (C : SSet.{v}) :
    ObjectProperty (simplicialResolutions C : SSet.{v}).HomotopyCategory := fun X ↦
  IsGroupoidResolution ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} C).symm
    (SSet.HomotopyCategory.objEquiv X).val)

/-- Full subcategory `GpdRes(C) ⊆ Res(C)` of `simplicialResolutions C` spanned by the groupoid
resolutions. -/
def groupoidResolutions (C : SSet.{v}) :
    (simplicialResolutions C : SSet.{v}).Subcomplex :=
  fullSubcategory (simplicialResolutions C : SSet.{v}) (groupoidResolutionProperty C)

/-- A vertex of `simplicialResolutions C` lies in `groupoidResolutions C` if and only if its
underlying augmented simplicial diagram is a groupoid resolution. -/
theorem mem_groupoidResolutions_obj_zero_iff {C : SSet.{v}}
    (x : (simplicialResolutions C : SSet.{v}) _⦋0⦌) :
    x ∈ (groupoidResolutions C).obj (op ⦋0⦌) ↔
      IsGroupoidResolution
        ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} C).symm x.val) := by
  rw [groupoidResolutions, mem_fullSubcategory_obj_zero]
  rfl

private theorem forgetMap_vertex_eq {C : SSet.{v}} (V : AugmentedSimplicialObjectIn C) :
    (forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) =
      functionSpaceVertexEquiv _ C V.forget := by
  change ((pre simplicialObjectAugmentationInclusion).app C).app (op ⦋0⦌) _ = _
  rw [functionSpaceVertexEquiv_pre, AugmentedSimplicialObjectIn.forget_eq]

/-- A vertex `x` of `Res(C)` satisfies `groupoidResolutionProperty C` if and only if its image
under `simplicialResolutionsForget C` satisfies `groupoidObjectProperty C`. -/
theorem groupoidResolutionProperty_mk_iff_forget {C : SSet.{v}}
    (x : (simplicialResolutions C : SSet.{v}) _⦋0⦌) :
    groupoidResolutionProperty C (SSet.HomotopyCategory.mk x) ↔
      groupoidObjectProperty C
        (SSet.HomotopyCategory.mk ((simplicialResolutionsForget C).app (op ⦋0⦌) x)) := by
  let V : AugmentedSimplicialObjectIn C :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} C).symm x.val
  have hRes : IsResolution V := (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hForget : (simplicialResolutionsForget C).app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ C V.forget := by
    change (forgetMap C).app (op ⦋0⦌) x.val = _
    have hx : x.val = functionSpaceVertexEquiv _ C V := (Equiv.apply_symm_apply _ _).symm
    rw [hx, forgetMap_vertex_eq]
  change IsGroupoidResolution V ↔ _
  rw [hForget, groupoidObjectProperty_mk_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRes, h⟩⟩

/-- `groupoidResolutionProperty C` is the inverse image of `groupoidObjectProperty C` along
`mapHomotopyCategory (simplicialResolutionsForget C)`. -/
theorem groupoidResolutionProperty_eq_preimage (C : SSet.{v}) :
    groupoidResolutionProperty C = fun X ↦
      groupoidObjectProperty C
        ((SSet.mapHomotopyCategory (simplicialResolutionsForget C)).obj X) := by
  funext X
  induction X using SSet.HomotopyCategory.rec with | mk x =>
  rw [SSet.mapHomotopyCategory_obj_mk]
  exact propext (groupoidResolutionProperty_mk_iff_forget x)

/-- Restriction of `simplicialResolutionsForget C` to groupoid resolutions
`GpdRes(C) ⟶ Gpd(C)`. -/
def groupoidResolutionsForget (C : SSet.{v}) :
    (groupoidResolutions C : SSet.{v}) ⟶ (groupoidObjects C : SSet.{v}) :=
  fullSubcategoryMap (simplicialResolutionsForget C)
    (groupoidResolutionProperty C) (groupoidObjectProperty C)
    fun x hx ↦ (groupoidResolutionProperty_mk_iff_forget x).1 hx

@[reassoc]
theorem groupoidResolutionsForget_ι (C : SSet.{v}) :
    groupoidResolutionsForget C ≫ (groupoidObjects C).ι =
      (groupoidResolutions C).ι ≫ simplicialResolutionsForget C :=
  fullSubcategoryMap_ι ..

/-- When `C` admits geometric realizations of simplicial objects, the restricted forgetful map
`groupoidResolutionsForget C : GpdRes(C) ⟶ Gpd(C)` is also a trivial Kan fibration. -/
theorem trivialKanFibrations_groupoidResolutionsForget {C : SSet.{v}} [C.Quasicategory]
    (hReal : HasSimplicialRealizations C) :
    trivialKanFibrations (groupoidResolutionsForget C) :=
  trivialKanFibrations_fullSubcategory_of_iff
    (trivialKanFibrations_simplicialResolutionsForget hReal)
    (groupoidResolutionProperty C) (groupoidObjectProperty C)
    groupoidResolutionProperty_mk_iff_forget

private theorem yonedaEquiv_δ_comp_app_zero {Y : SSet.{v}}
    (F : (Δ[1] : SSet.{v}) ⟶ Y) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- An edge `f` of `simplicialResolutions C` is a `groupoidResolutionProperty C`-localization
morphism (`IsLocalizationMorphism`, HTT 5.2.7.6) precisely when its composite with the inclusion
into `augmentedSimplicialObjectCategory C` satisfies `ExhibitsGroupoidResolution`. -/
theorem isLocalizationMorphism_groupoidResolutionProperty_iff {C : SSet.{v}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{v}) ⟶ (simplicialResolutions C : SSet.{v})) :
    IsLocalizationMorphism (groupoidResolutionProperty C) f ↔
      ExhibitsGroupoidResolution (f ≫ (simplicialResolutions C).ι) := by
  let : (simplicialResolutions C : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  let ι := (simplicialResolutions C).ι
  rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy]
  have hSrc : IsResolution (endpointDiagram (f ≫ ι) 1) := by
    have hmem : IsResolution ((functionSpaceVertexEquiv _ C).symm
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val) :=
      (mem_fullSubcategory_obj_zero _ _).1
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).property
    have hEq : (f ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val := rfl
    change IsResolution ((functionSpaceVertexEquiv _ C).symm
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (f ≫ ι))))
    rw [yonedaEquiv_δ_comp_app_zero (f ≫ ι) 1, show Fin.rev (1 : Fin 2) = 0 from rfl]
    change IsResolution ((functionSpaceVertexEquiv _ C).symm
      ((f ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    rw [hEq]
    exact hmem
  have hTgtEq : endpointDiagram (f ≫ ι) 0 =
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} C).symm (edgeTarget f).val := by
    change (functionSpaceVertexEquiv _ C).symm
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (f ≫ ι))) = _
    rw [yonedaEquiv_δ_comp_app_zero (f ≫ ι) 0]
    rfl
  constructor
  · rintro ⟨hTgt, hUniv⟩
    refine ⟨hSrc, ?_, fun W hW ↦ ?_⟩
    · rw [hTgtEq]
      exact hTgt
    · let w : (simplicialResolutions C : SSet.{v}) _⦋0⦌ :=
        ⟨functionSpaceVertexEquiv _ C W, (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm
            (functionSpaceVertexEquiv _ C W))
          rw [Equiv.symm_apply_apply]
          exact hW.1)⟩
      have hw : groupoidResolutionProperty C (SSet.HomotopyCategory.mk w) := by
        change IsGroupoidResolution ((functionSpaceVertexEquiv _ C).symm
          (functionSpaceVertexEquiv _ C W))
        rw [Equiv.symm_apply_apply]
        exact hW
      have hIso : IsIso (precomposition f w) := by
        rw [isIso_precomposition_iff_isIso_nativePrecomposition,
          LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
        exact hUniv w hw
      exact (precomposition_isIso_iff_in_resolutionCategory f w).1 hIso
  · intro hf
    refine ⟨?_, fun w hw ↦ ?_⟩
    · change IsGroupoidResolution
        ((functionSpaceVertexEquiv _ C).symm (edgeTarget f).val)
      rw [← hTgtEq]
      exact hf.target
    · rw [← LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge,
        ← isIso_precomposition_iff_isIso_nativePrecomposition]
      apply (precomposition_isIso_iff_in_resolutionCategory f w).2
      let W : AugmentedSimplicialObjectIn C := (functionSpaceVertexEquiv _ C).symm w.val
      have hwEq : (fullSubcategory _ (resolutionObjects C)).ι.app (op ⦋0⦌) w =
          functionSpaceVertexEquiv _ C W :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hwEq]
      exact hf.universal W hw

/-- Existence of `GpdRes(C)`-localization morphisms inside `Res(C)` for every simplicial
resolution of `C` (HTT Proposition 5.2.7.8(2) on `simplicialResolutions C`). -/
def HasGroupoidResolutionLocalizations (C : SSet.{v}) : Prop :=
  ∀ u : (simplicialResolutions C : SSet.{v}) _⦋0⦌,
    ∃ f : (Δ[1] : SSet.{v}) ⟶ (simplicialResolutions C : SSet.{v}),
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = u ∧
        IsLocalizationMorphism (groupoidResolutionProperty C) f

/-- Reflectivity of `GpdRes(C) ⊆ Res(C)` is equivalent to `HasGroupoidResolutionLocalizations C`
(HTT Proposition 5.2.7.8). -/
theorem isReflectiveSubcategory_groupoidResolutionProperty_iff
    {C : SSet.{v}} [C.Quasicategory] :
    IsReflectiveSubcategory (groupoidResolutionProperty C) ↔
      HasGroupoidResolutionLocalizations C := by
  let : (simplicialResolutions C : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  exact isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism
    (groupoidResolutionProperty C)

/-- `GeneratesGroupoidResolutions C` holds if and only if `GpdRes(C) ⊆ Res(C)` is a reflective
subcategory, with no colimit assumption on `C`. -/
theorem generatesGroupoidResolutions_iff_isReflectiveSubcategory_groupoidResolutionProperty
    {C : SSet.{v}} [C.Quasicategory] :
    GeneratesGroupoidResolutions C ↔
      IsReflectiveSubcategory (groupoidResolutionProperty C) := by
  rw [isReflectiveSubcategory_groupoidResolutionProperty_iff]
  constructor
  · intro hGen u
    let U : AugmentedSimplicialObjectIn C := (functionSpaceVertexEquiv _ C).symm u.val
    have hU : IsResolution U := (mem_fullSubcategory_obj_zero _ _).1 u.property
    obtain ⟨g, hg₁, hg⟩ := hGen U hU
    have hg_le : Subcomplex.range g ≤ simplicialResolutions C := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · have h₀ : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) :=
          (yonedaEquiv_δ_comp_app_zero g 1).symm
        change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm
          (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        rw [h₀]
        exact hg.source
      · have h₁ : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) :=
          (yonedaEquiv_δ_comp_app_zero g 0).symm
        change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm
          (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        rw [h₁]
        exact hg.target.1
    let f : (Δ[1] : SSet.{v}) ⟶ (simplicialResolutions C : SSet.{v}) :=
      Subcomplex.lift g hg_le
    have hfι : f ≫ (simplicialResolutions C).ι = g := Subcomplex.lift_ι g hg_le
    refine ⟨f, ?_, (isLocalizationMorphism_groupoidResolutionProperty_iff f).2 (hfι.symm ▸ hg)⟩
    apply Subtype.ext
    change (f ≫ (simplicialResolutions C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = u.val
    rw [hfι, show (0 : Fin 2) = Fin.rev 1 from rfl, ← yonedaEquiv_δ_comp_app_zero g 1]
    have hUval : functionSpaceVertexEquiv _ C U = u.val := Equiv.apply_symm_apply _ _
    rw [← hUval, ← hg₁]
    exact (Equiv.apply_symm_apply _ _).symm
  · intro hLoc U hU
    let u : (simplicialResolutions C : SSet.{v}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ C U, (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm
          (functionSpaceVertexEquiv _ C U))
        rw [Equiv.symm_apply_apply]
        exact hU)⟩
    obtain ⟨f, hf₀, hfLoc⟩ := hLoc u
    refine ⟨f ≫ (simplicialResolutions C).ι, ?_,
      (isLocalizationMorphism_groupoidResolutionProperty_iff f).1 hfLoc⟩
    change (functionSpaceVertexEquiv _ C).symm
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (f ≫ (simplicialResolutions C).ι))) = U
    rw [yonedaEquiv_δ_comp_app_zero (f ≫ (simplicialResolutions C).ι) 1,
      show Fin.rev (1 : Fin 2) = 0 from rfl]
    have hval : (f ≫ (simplicialResolutions C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        functionSpaceVertexEquiv _ C U :=
      congrArg Subtype.val hf₀
    rw [hval, Equiv.symm_apply_apply]

/-- Explicit transport along the trivial Kan fibration
`simplicialResolutionsForget C : Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)` via HTT Corollary 5.2.7.11:
reflectivity of `Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` pulls back directly to reflectivity of
`GpdRes(C) ⊆ Res(C)`. -/
theorem isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty
    {C : SSet.{v}} [C.Quasicategory] (hReal : HasSimplicialRealizations C)
    (hRefl : IsReflectiveSubcategory (groupoidObjectProperty C)) :
    IsReflectiveSubcategory (groupoidResolutionProperty C) := by
  let : (simplicialResolutions C : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hTriv : trivialKanFibrations (simplicialResolutionsForget C) :=
    trivialKanFibrations_simplicialResolutionsForget hReal
  have hCocart : IsCocartesianFibration (simplicialResolutionsForget C) :=
    (isLeftFibration_of_fibration (fibration_of_trivialKanFibrations hTriv)).isCocartesianFibration
  rw [groupoidResolutionProperty_eq_preimage]
  exact hCocart.isReflectiveSubcategory_preimage (groupoidObjectProperty C) hRefl

/-- Under `HasSimplicialRealizations C`, `GpdRes(C) ⊆ Res(C)` is reflective if and only if
`Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` is reflective. -/
theorem isReflectiveSubcategory_groupoidResolutionProperty_iff_groupoidObjectProperty
    {C : SSet.{v}} [C.Quasicategory] (hReal : HasSimplicialRealizations C) :
    IsReflectiveSubcategory (groupoidResolutionProperty C) ↔
      IsReflectiveSubcategory (groupoidObjectProperty C) :=
  ⟨fun h ↦ (generatesGroupoidResolutions_iff_isReflectiveSubcategory hReal).1
    (generatesGroupoidResolutions_iff_isReflectiveSubcategory_groupoidResolutionProperty.2 h),
   isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty hReal⟩

private theorem categoricalEquivalences_symm_of_trivialKanFibrations
    {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y}
    (hp : trivialKanFibrations p) :
    ∃ q : Y ⟶ X, SSet.categoricalEquivalences q := by
  have hrlp : (monomorphisms SSet.{v}).rlp p := by rwa [SSet.rlp_monomorphisms]
  have hcat : SSet.categoricalEquivalences p := categoricalEquivalence_of_rlp_monomorphisms hrlp
  obtain ⟨q, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse p).1 hcat
  exact ⟨q, (categoricalEquivalences_iff_exists_inverse q).2 ⟨p, h₂, h₁⟩⟩

/-- Presentability of `Res(C) = simplicialResolutions C` in an arbitrary ambient universe
`max (w + 1) a`, transported along the trivial Kan fibration `Res(C) ⟶ Fun(N(Δ)ᵒᵖ, C)`. -/
theorem isPresentableQuasicategory_simplicialResolutions_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    IsPresentableQuasicategory.{w, max (w + 1) a}
      (simplicialResolutions C : SSet.{max (w + 1) a}) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  let : (simplicialResolutions C : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨q, hq⟩ := categoricalEquivalences_symm_of_trivialKanFibrations
    (trivialKanFibrations_simplicialResolutionsForget_of_isPresentable hC)
  exact IsPresentableQuasicategory.of_categoricalEquivalences hq hFun

/-- Strong reflectivity of `GpdRes(C) ⊆ Res(C)` in an arbitrary ambient universe `max (w + 1) a`,
assuming presentability of `C` and of `Fun(N(Δ)ᵒᵖ, C)`. -/
theorem isStronglyReflective_groupoidResolutionProperty_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    IsStronglyReflectiveSubcategory.{w, max (w + 1) a} (groupoidResolutionProperty C) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  let : (simplicialResolutions C : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  let : (groupoidResolutions C : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory (groupoidResolutionProperty C)
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (groupoidObjects C : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory (groupoidObjectProperty C)
  obtain ⟨hReflGpd, hRepleteGpd, hPresGpd⟩ :=
    isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects hC hFun
  have hReflRes : IsReflectiveSubcategory (groupoidResolutionProperty C) :=
    isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty
      (hasSimplicialRealizations_of_isPresentable hC) hReflGpd
  have hRepleteRes : (groupoidResolutionProperty C).IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} i hX ↦ by
        rw [groupoidResolutionProperty_eq_preimage] at hX ⊢
        exact hRepleteGpd.of_iso
          ((SSet.mapHomotopyCategory (simplicialResolutionsForget C)).mapIso i) hX }
  obtain ⟨q, hq⟩ := categoricalEquivalences_symm_of_trivialKanFibrations
    (trivialKanFibrations_groupoidResolutionsForget (hasSimplicialRealizations_of_isPresentable hC))
  exact ⟨hReflRes, hRepleteRes,
    IsPresentableQuasicategory.of_categoricalEquivalences hq hPresGpd⟩

/-- For every presentable quasicategory `C : SSet.{u + 1}`, the quasicategory
`simplicialResolutions C` of simplicial resolutions is presentable. -/
theorem isPresentableQuasicategory_simplicialResolutions {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableQuasicategory.{u, u + 1} (simplicialResolutions C : SSet.{u + 1}) :=
  isPresentableQuasicategory_simplicialResolutions_of_presentable_simplicialObjects.{u, u} hC
    (isPresentableQuasicategory_simplicialObjectCategory hC)

/-- For every presentable quasicategory `C : SSet.{u + 1}`, the full subcategory
`groupoidResolutions C ⊆ simplicialResolutions C` is strongly reflective. -/
theorem isStronglyReflectiveSubcategory_groupoidResolutionProperty {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidResolutionProperty C) :=
  isStronglyReflective_groupoidResolutionProperty_of_presentable_simplicialObjects.{u, u} hC
    (isPresentableQuasicategory_simplicialObjectCategory hC)

/-- For every presentable quasicategory `C : SSet.{u + 1}`, `groupoidResolutions C ⊆
simplicialResolutions C` is a reflective subcategory. -/
theorem isReflectiveSubcategory_groupoidResolutionProperty_of_isPresentable {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsReflectiveSubcategory (groupoidResolutionProperty C) :=
  (isStronglyReflectiveSubcategory_groupoidResolutionProperty hC).1

/-- For every presentable quasicategory `C : SSet.{u + 1}`, every vertex of
`simplicialResolutions C` admits a `groupoidResolutionProperty C`-localization morphism. -/
theorem hasGroupoidResolutionLocalizations_of_isPresentable {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    HasGroupoidResolutionLocalizations C := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact isReflectiveSubcategory_groupoidResolutionProperty_iff.1
    (isReflectiveSubcategory_groupoidResolutionProperty_of_isPresentable hC)

end

end HigherToposTheory
