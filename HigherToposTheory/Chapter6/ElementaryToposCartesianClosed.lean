module

public import HigherToposTheory.Chapter2.NerveCartesianFibrations
public import HigherToposTheory.Chapter5.DiagramSliceAdjunctionResult
public import HigherToposTheory.Chapter5.PresheafColimitAdjunction
public import HigherToposTheory.Chapter5.RightAdjointUniqueness
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SliceProjectionAdjoint
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter7.InfinityToposPoints

import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter1.SliceNerve
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all HigherToposTheory.Chapter5.DiagramSliceAdjunction
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Local Cartesian Closedness and Cartesian Closedness (HTT Remark 6.1.3.11)

Formalization of [HTT Remark 6.1.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=567)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 549, PDF p. 567):

- **Definitions**:
  - `IsLocallyCartesianClosed X`: `X` admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`)
    and every pullback functor `f^* : X^{/Y} ⟶ X^{/X}` along an edge `f : X → Y` admits a right
    adjoint `f_*`. Equivalent to the join-model overcategory form `X_{/Y} ⟶ X_{/X}`
    (`isLocallyCartesianClosed_iff_slicePullback`).
  - `IsProductWithFunctor x P`, `IsExponentiable x`, and `IsCartesianClosed X`: `X` has a final
    object and for every vertex `x : X _⦋0⦌`, the product functor `x × (-) : X ⟶ X` (canonically
    `π_x^* ≫ π_x` where `π_x ⊣ π_x^*` for the slice projection `π_x : X_{/x} ⟶ X`) admits a right
    adjoint `(-)^x : X ⟶ X`.
- **General implications (any quasicategory `X : SSet.{u}`)**:
  - `IsLocallyCartesianClosed.hasUniversalColimits` and
    `IsLocallyCartesianClosed.hasSmallUniversalColimits`: every locally Cartesian closed
    ∞-category has universal colimits of every shape (since left adjoints preserve all colimits).
  - `hasRightAdjoint_slicePullback_to_isFinal_iff_isExponentiable`: in any ∞-category with
    pullbacks and a final object `t`, for any morphism `f : x → t`, the pullback functor
    `f^* : X_{/t} ⟶ X_{/x}` admits a right adjoint **if and only if** `x` is exponentiable
    (i.e. `x × (-)` admits a right adjoint `(-)^x`).
  - `IsLocallyCartesianClosed.isCartesianClosed`: every locally Cartesian closed ∞-category with
    a final object is Cartesian closed.
- **∞-Topoi and spaces**:
  - `isLocallyCartesianClosed_of_isInfinityTopos` and `isCartesianClosed_of_isInfinityTopos`: every
    ∞-topos (and in particular `spaces.{u}`) is locally Cartesian closed and Cartesian closed.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.ElementaryToposCartesianClosed

noncomputable section

/-! ### Section 1: Locally Cartesian closed and Cartesian closed ∞-categories -/

/-- An ∞-category `X` is **locally Cartesian closed** (HTT Remark 6.1.3.11) if it admits pullbacks
(`IsCartesianFibration (arrowEndpoint X 1)`) and every pullback functor `f^* : X^{/Y} ⟶ X^{/X}`
along an edge `f : Δ[1] ⟶ X` admits a right adjoint `f_*`. -/
@[expose] def IsLocallyCartesianClosed (X : SSet.{u}) : Prop :=
  IsCartesianFibration (arrowEndpoint X 1) ∧
    ∀ (f : (Δ[1] : SSet.{u}) ⟶ X)
      (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
        fixedTargetArrowFiber (edgeEndpointPoint f 0)),
      (arrowPullbackCorrespondence f).IsAssociatedRight g →
      ∃ h : fixedTargetArrowFiber (edgeEndpointPoint f 0) ⟶
        fixedTargetArrowFiber (edgeEndpointPoint f 1),
        IsQuasicategoryLeftAdjoint g h

/-- A functor `P : X ⟶ X` represents the binary product functor `x × (-)` at `x : X _⦋0⦌` if it is
homotopic to `g ≫ π_x`, where `π_x : X_{/x} ⟶ X` is the slice projection and `g : X ⟶ X_{/x}` is
right adjoint to `π_x` (sending `y` to `x × y → x`). -/
@[expose] def IsProductWithFunctor {X : SSet.{u}} (x : X _⦋0⦌) (P : X ⟶ X) : Prop :=
  ∃ g : X ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
    IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) g ∧
    AreHomotopic P
      (g ≫ simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))

/-- An object `x` of `X` is **exponentiable** if the product functor `x × (-) : X ⟶ X` exists and
admits a right adjoint `(-)^x : X ⟶ X` (so every object `Z` admits an exponential `Z^x`). -/
@[expose] def IsExponentiable {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  ∃ (P E : X ⟶ X), IsProductWithFunctor x P ∧ IsQuasicategoryLeftAdjoint P E

/-- An ∞-category `X` is **Cartesian closed** if it admits a final object and every object `x` of
`X` is exponentiable. -/
@[expose] def IsCartesianClosed (X : SSet.{u}) : Prop :=
  (∃ t : X _⦋0⦌, IsFinal X t) ∧ ∀ x : X _⦋0⦌, IsExponentiable x

/-! ### Section 2: Equivalent formulations of local Cartesian closedness -/

private theorem exists_homotopyInverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    ∃ g : B ⟶ A, AreHomotopic (f ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, h1, h2⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2⟩

private theorem arrowPullback_areHomotopic {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (f : (Δ[1] : SSet.{u}) ⟶ X)
    {g₁ g₂ : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint f 0)}
    (hg₁ : (arrowPullbackCorrespondence f).IsAssociatedRight g₁)
    (hg₂ : (arrowPullbackCorrespondence f).IsAssociatedRight g₂) :
    AreHomotopic g₁ g₂ := by
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
  let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
  let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hp f
  let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
  have h1 := areHomotopic_slicePullback_arrowPullback hp f g hg g₁ hg₁
  have h2 := areHomotopic_slicePullback_arrowPullback hp f g hg g₂ hg₂
  have h12 : AreHomotopic (u₁ ≫ g₁) (u₁ ≫ g₂) := h1.symm.trans h2
  obtain ⟨v₁, _, hv₁'⟩ := exists_homotopyInverse
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1))
  have ha : AreHomotopic g₁ ((v₁ ≫ u₁) ≫ g₁) := by
    simpa only [Category.id_comp] using (hv₁'.symm.comp_right g₁)
  have hb : AreHomotopic ((v₁ ≫ u₁) ≫ g₁) ((v₁ ≫ u₁) ≫ g₂) := by
    simpa only [Category.assoc] using h12.comp_left v₁
  have hc : AreHomotopic ((v₁ ≫ u₁) ≫ g₂) g₂ := by
    simpa only [Category.id_comp] using (hv₁'.comp_right g₂)
  exact (ha.trans hb).trans hc

/-- Existential arrow-fiber characterization of `IsLocallyCartesianClosed`. -/
theorem isLocallyCartesianClosed_iff_exists_arrowPullback {X : SSet.{u}} [X.Quasicategory] :
    IsLocallyCartesianClosed X ↔
      IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ X),
          ∃ (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
              fixedTargetArrowFiber (edgeEndpointPoint f 0))
            (h : fixedTargetArrowFiber (edgeEndpointPoint f 0) ⟶
              fixedTargetArrowFiber (edgeEndpointPoint f 1)),
            (arrowPullbackCorrespondence f).IsAssociatedRight g ∧
              IsQuasicategoryLeftAdjoint g h := by
  constructor
  · rintro ⟨hp, hAdj⟩
    refine ⟨hp, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_arrowPullbackFunctor hp f
    obtain ⟨h, hgh⟩ := hAdj f g hg
    exact ⟨g, h, hg, hgh⟩
  · rintro ⟨hp, hEx⟩
    refine ⟨hp, fun f g hg ↦ ?_⟩
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
    obtain ⟨g', h, hg', hgh⟩ := hEx f
    exact ⟨h, hgh.of_areHomotopic_left (arrowPullback_areHomotopic hp f hg' hg)⟩

/-- Join-model overcategory characterization of `IsLocallyCartesianClosed`: `X` is locally
Cartesian closed iff it admits pullbacks and every slice pullback functor `f^* : X_{/Y} ⟶ X_{/X}`
admits a right adjoint `f_* : X_{/X} ⟶ X_{/Y}`. -/
theorem isLocallyCartesianClosed_iff_slicePullback {X : SSet.{u}} [X.Quasicategory] :
    IsLocallyCartesianClosed X ↔
      IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ X)
          (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
            simplicialOvercategory (edgeEndpointPoint f 0)),
          (slicePullbackCorrespondence f).IsAssociatedRight g →
          ∃ h : simplicialOvercategory (edgeEndpointPoint f 0) ⟶
            simplicialOvercategory (edgeEndpointPoint f 1),
            IsQuasicategoryLeftAdjoint g h := by
  constructor
  · rintro ⟨hp, hAdj⟩
    refine ⟨hp, fun f g hg ↦ ?_⟩
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
    let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨g', hg'⟩ := exists_arrowPullbackFunctor hp f
    obtain ⟨h', hh'⟩ := hAdj f g' hg'
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
    have hu₀ : categoricalEquivalences u₀ :=
      categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
    have hu₁ : categoricalEquivalences u₁ :=
      categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
    obtain ⟨v₁, hv₁u₁, hu₁v₁⟩ := exists_homotopyInverse hu₁
    have hHom := areHomotopic_slicePullback_arrowPullback hp f g hg g' hg'
    refine ⟨u₀ ≫ h' ≫ v₁, hh'.of_categoricalEquivalences hu₁ hu₀ hHom ?_⟩
    have h1 : AreHomotopic ((u₀ ≫ h' ≫ v₁) ≫ u₁) (u₀ ≫ h' ≫ (v₁ ≫ u₁)) := by
      simp only [Category.assoc]; exact .refl _
    have h2 : AreHomotopic (u₀ ≫ h' ≫ (v₁ ≫ u₁)) (u₀ ≫ h') := by
      simpa only [Category.assoc, Category.comp_id] using (hu₁v₁.comp_left (u₀ ≫ h'))
    exact h1.trans h2
  · rintro ⟨hp, hAdj⟩
    refine ⟨hp, fun f g' hg' ↦ ?_⟩
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
    let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hp f
    obtain ⟨h, hh⟩ := hAdj f g hg
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
    have hu₀ : categoricalEquivalences u₀ :=
      categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
    have hu₁ : categoricalEquivalences u₁ :=
      categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
    obtain ⟨v₀, hv₀u₀, hu₀v₀⟩ := exists_homotopyInverse hu₀
    obtain ⟨v₁, hv₁u₁, hu₁v₁⟩ := exists_homotopyInverse hu₁
    have hv₀ : categoricalEquivalences v₀ := (categoricalEquivalences_iff_exists_inverse v₀).2
      ⟨u₀, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hu₀v₀,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hv₀u₀⟩
    have hv₁ : categoricalEquivalences v₁ := (categoricalEquivalences_iff_exists_inverse v₁).2
      ⟨u₁, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hu₁v₁,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hv₁u₁⟩
    have hHom := areHomotopic_slicePullback_arrowPullback hp f g hg g' hg'
    have hfg : AreHomotopic (g' ≫ v₀) (v₁ ≫ g) := by
      have h1 : AreHomotopic ((v₁ ≫ u₁) ≫ g' ≫ v₀) (g' ≫ v₀) := by
        simpa only [Category.id_comp] using hu₁v₁.comp_right (g' ≫ v₀)
      have h2 : AreHomotopic (v₁ ≫ (g ≫ u₀) ≫ v₀) (v₁ ≫ (u₁ ≫ g') ≫ v₀) :=
        (hHom.comp_right v₀).comp_left v₁
      have h3 : AreHomotopic (v₁ ≫ g ≫ (u₀ ≫ v₀)) (v₁ ≫ g) := by
        simpa only [Category.assoc, Category.comp_id] using hv₀u₀.comp_left (v₁ ≫ g)
      have h2' : AreHomotopic (v₁ ≫ g ≫ (u₀ ≫ v₀)) ((v₁ ≫ u₁) ≫ g' ≫ v₀) := by
        simpa only [Category.assoc] using h2
      exact (h2'.trans h1).symm.trans h3
    refine ⟨v₀ ≫ h ≫ u₁, hh.of_categoricalEquivalences hv₁ hv₀ hfg ?_⟩
    have h1 : AreHomotopic ((v₀ ≫ h ≫ u₁) ≫ v₁) (v₀ ≫ h ≫ (u₁ ≫ v₁)) := by
      simp only [Category.assoc]; exact .refl _
    have h2 : AreHomotopic (v₀ ≫ h ≫ (u₁ ≫ v₁)) (v₀ ≫ h) := by
      simpa only [Category.assoc, Category.comp_id] using hv₁u₁.comp_left (v₀ ≫ h)
    exact h1.trans h2

/-- Existential join-model characterization of `IsLocallyCartesianClosed`. -/
theorem isLocallyCartesianClosed_iff_exists_slicePullback {X : SSet.{u}} [X.Quasicategory] :
    IsLocallyCartesianClosed X ↔
      IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ X),
          ∃ (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
              simplicialOvercategory (edgeEndpointPoint f 0))
            (h : simplicialOvercategory (edgeEndpointPoint f 0) ⟶
              simplicialOvercategory (edgeEndpointPoint f 1)),
            (slicePullbackCorrespondence f).IsAssociatedRight g ∧
              IsQuasicategoryLeftAdjoint g h := by
  rw [isLocallyCartesianClosed_iff_slicePullback]
  constructor
  · rintro ⟨hp, hAdj⟩
    refine ⟨hp, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hp f
    obtain ⟨h, hgh⟩ := hAdj f g hg
    exact ⟨g, h, hg, hgh⟩
  · rintro ⟨hp, hEx⟩
    refine ⟨hp, fun f g hg ↦ ?_⟩
    obtain ⟨g', h, hg', hgh⟩ := hEx f
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
    let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨ga, hga⟩ := exists_arrowPullbackFunctor hp f
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    have h1 := areHomotopic_slicePullback_arrowPullback hp f g' hg' ga hga
    have h2 := areHomotopic_slicePullback_arrowPullback hp f g hg ga hga
    have h12 : AreHomotopic (g' ≫ u₀) (g ≫ u₀) := h1.trans h2.symm
    obtain ⟨v₀, hv₀, _⟩ := exists_homotopyInverse
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0))
    have hgg' : AreHomotopic g' g := by
      have ha : AreHomotopic g' (g' ≫ u₀ ≫ v₀) := by
        simpa only [Category.comp_id] using (hv₀.symm.comp_left g')
      have hb : AreHomotopic (g' ≫ u₀ ≫ v₀) (g ≫ u₀ ≫ v₀) := by
        simpa only [Category.assoc] using h12.comp_right v₀
      have hc : AreHomotopic (g ≫ u₀ ≫ v₀) g := by
        simpa only [Category.comp_id] using hv₀.comp_left g
      exact (ha.trans hb).trans hc
    exact ⟨h, hgh.of_areHomotopic_left hgg'⟩

/-! ### Section 3: Product functors and exponentiability -/

/-- In any quasicategory with pullbacks and a final object, every object admits a binary product
functor `x × (-) : X ⟶ X`. -/
theorem exists_isProductWithFunctor {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (ht : ∃ t, IsFinal X t) (x : X _⦋0⦌) :
    ∃ P : X ⟶ X, IsProductWithFunctor x P := by
  obtain ⟨g, hg, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection hp ht x
  exact ⟨g ≫ simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
    g, hg, .refl _⟩

/-- Any two representatives of the binary product functor `x × (-)` are homotopic. -/
theorem IsProductWithFunctor.areHomotopic {X : SSet.{u}} [X.Quasicategory] {x : X _⦋0⦌}
    {P₁ P₂ : X ⟶ X} (h₁ : IsProductWithFunctor x P₁) (h₂ : IsProductWithFunctor x P₂) :
    AreHomotopic P₁ P₂ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨g₁, hg₁, hP₁⟩ := h₁
  obtain ⟨g₂, hg₂, hP₂⟩ := h₂
  have hgg : AreHomotopic g₁ g₂ := hg₁.areHomotopic_rightAdjoint hg₂
  exact (hP₁.trans (hgg.comp_right _)).trans hP₂.symm

/-- If `x` is exponentiable, then EVERY representative `P` of `x × (-)` admits a right adjoint. -/
theorem IsExponentiable.exists_rightAdjoint {X : SSet.{u}} [X.Quasicategory] {x : X _⦋0⦌}
    (hx : IsExponentiable x) {P : X ⟶ X} (hP : IsProductWithFunctor x P) :
    ∃ E : X ⟶ X, IsQuasicategoryLeftAdjoint P E := by
  obtain ⟨P₀, E, hP₀, hAdj⟩ := hx
  exact ⟨E, hAdj.of_areHomotopic_left (hP₀.areHomotopic hP)⟩

/-! ### Section 4: General directions of HTT Remark 6.1.3.11 -/

/-- **HTT Remark 6.1.3.11 (local Cartesian closedness ⇒ universality of colimits).**
In any ∞-category `X`, if every pullback functor `f^*` admits a right adjoint `f_*`, then every
pullback functor preserves all colimits of every shape `K : SSet.{u}`. -/
theorem IsLocallyCartesianClosed.hasUniversalColimits {X : SSet.{u}} [X.Quasicategory]
    (hX : IsLocallyCartesianClosed X) : HasUniversalColimits X := by
  intro K
  refine ⟨hX.1, fun f g hg q hq ↦ ?_⟩
  obtain ⟨h, hgh⟩ := hX.2 f g hg
  exact hgh.isColimitDiagram_comp q hq

/-- Small-shape corollary of `IsLocallyCartesianClosed.hasUniversalColimits`. -/
theorem IsLocallyCartesianClosed.hasSmallUniversalColimits {X : SSet.{u}} [X.Quasicategory]
    (hX : IsLocallyCartesianClosed X) : HasSmallUniversalColimits.{u, w} X :=
  fun K _ ↦ hX.hasUniversalColimits K

private theorem hasDiagramLimits_point (X : SSet.{u}) [X.Quasicategory] :
    DiagramSliceAdjunction.HasDiagramLimits (Δ[0] : SSet.{u}) X := by
  intro p
  let x : X _⦋0⦌ := SSet.yonedaEquiv p
  refine ⟨SSet.const x, ?_, ?_⟩
  · rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  · exact isLimitDiagram_const_of_isWeaklyContractible (K := (Δ[0] : SSet.{u}))
      (isWeaklyContractible_stdSimplex ⦋0⦌) x

private def reflHomotopy {K X : SSet.{u}} (p : K ⟶ X) : SSet.Homotopy p p where
  h := CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ p
  h₀ := by
    change SSet.ι₀ ≫ CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ p = p
    rw [← Category.assoc]
    have h0 : SSet.ι₀ ≫ CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) = 𝟙 K := by
      simp [SSet.ι₀]
    rw [h0, Category.id_comp]
  h₁ := by
    change SSet.ι₁ ≫ CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ p = p
    rw [← Category.assoc]
    have h1 : SSet.ι₁ ≫ CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) = 𝟙 K := by
      simp [SSet.ι₁]
    rw [h1, Category.id_comp]
  rel := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem simplicialOvercategoryRestrict_comp_id {A B X : SSet.{u}}
    {p : A ⟶ X} {q : B ⟶ X} (i : A ⟶ B) (j : B ⟶ A) (hi : i ≫ q = p) (hj : j ≫ p = q)
    (hij : i ≫ j = 𝟙 A) :
    simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi = 𝟙 _ := by
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict j hj),
    simplicialOvercategoryHomEquiv_restrict]
  change simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, hij]
  change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private def reflPostcomposition {K X : SSet.{u}} (p : K ⟶ X) :
    DiagramSliceAdjunction.Postcomposition (reflHomotopy p) where
  sectionMap := simplicialOvercategoryRestrict
    (p := p) (r := (reflHomotopy p).h) (CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u})) rfl
  section_source :=
    simplicialOvercategoryRestrict_comp_id
      (IntervalCorrespondence.intervalFace K 0)
      (CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}))
      (reflHomotopy p).h₀ rfl (by simp [IntervalCorrespondence.intervalFace])

private theorem reflPostcomposition_functor {K X : SSet.{u}} (p : K ⟶ X) :
    (reflPostcomposition p).functor = 𝟙 (simplicialOvercategory p) :=
  simplicialOvercategoryRestrict_comp_id
    (IntervalCorrespondence.intervalFace K 1)
    (CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}))
    (reflHomotopy p).h₁ rfl (by simp [IntervalCorrespondence.intervalFace])

/-- **HTT Remark 6.1.3.11 (specialization to a final target `Y = 1`).**
Let `X` be an ∞-category with pullbacks, let `t : X _⦋0⦌` be a final object, and let
`f : Δ[1] ⟶ X` be a morphism with target `t` and source `x`. Then the pullback functor
`f^* : X_{/t} ⟶ X_{/x}` admits a right adjoint **if and only if** `x` is exponentiable
(i.e. the binary product functor `x × (-) : X ⟶ X` admits a right adjoint `(-)^x`). -/
theorem hasRightAdjoint_slicePullback_to_isFinal_iff_isExponentiable
    {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (f : (Δ[1] : SSet.{u}) ⟶ X) (ht : IsFinal X (edgeVertex f 1)) :
    (∀ g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
        simplicialOvercategory (edgeEndpointPoint f 0),
      (slicePullbackCorrespondence f).IsAssociatedRight g →
      ∃ h : simplicialOvercategory (edgeEndpointPoint f 0) ⟶
        simplicialOvercategory (edgeEndpointPoint f 1),
        IsQuasicategoryLeftAdjoint g h) ↔
    IsExponentiable (edgeVertex f 0) := by
  let x : X _⦋0⦌ := edgeVertex f 0
  let t : X _⦋0⦌ := edgeVertex f 1
  let p₀ := simplicialOvercategoryProjection (edgeEndpointPoint f 0)
  let p₁ := simplicialOvercategoryProjection (edgeEndpointPoint f 1)
  let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hp₁ : categoricalEquivalences p₁ :=
    categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal ht
  obtain ⟨s₁, hs₁p₁, hp₁s₁⟩ := exists_homotopyInverse hp₁
  have hs₁ : categoricalEquivalences s₁ := (categoricalEquivalences_iff_exists_inverse s₁).2
    ⟨p₁, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hp₁s₁,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁p₁⟩
  -- Build a right adjoint `g'` to `p₀` from a pullback functor `g` along `f : x → t`.
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hp f
  -- First show `s₁ ≫ g` is right adjoint to `p₀` (following `SliceProjectionAdjoint`).
  have hπg : IsQuasicategoryLeftAdjoint p₀ (s₁ ≫ g) := by
    let M := slicePullbackCorrespondence f
    have hMcart : IsCartesianFibration M.projection :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp
    have hMcocart : IsCocartesianFibration M.projection :=
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCocartesianFibration_arrowEndpoint_one X)
    let a := overEdgeToSource f
    let fTo := overEdgeToTarget f
    have hap : a ≫ p₀ = fTo ≫ p₁ :=
      (simplicialOvercategoryRestrict_projection _ _).trans
        (simplicialOvercategoryRestrict_projection _ _).symm
    have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource f
    have hb : categoricalEquivalences (𝟙 (simplicialOvercategory (edgeEndpointPoint f 1))) :=
      categoricalEquivalences.id_mem _
    let : (simplicialOvercategory f).Quasicategory := quasicategory_simplicialOvercategory f
    let N := M.rechart a (𝟙 _) ha hb
    have hfTo : N.IsAssociatedLeft fTo :=
      isAssociatedLeft_rechart_of_overEdge f (𝟙 _) a (𝟙 _) ha hb fTo (Category.id_comp _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    have hN : IsCartesianFibration N.projection := hMcart
    have : InnerFibration N.projection := hN.innerFibration
    obtain ⟨r, hr⟩ := N.exists_isAssociatedRight hN
    have hfr : IsQuasicategoryLeftAdjoint fTo r :=
      ⟨{ toIntervalCorrespondence := N
         sourceQuasicategory := inferInstance
         targetQuasicategory := inferInstance
         cartesian := hN
         cocartesian := hMcocart }, hfTo, hr⟩
    have hrg : AreHomotopic (r ≫ a) g := by
      have h := M.areHomotopic_rechart_right hMcart ha hb hg hr
      rwa [Category.id_comp] at h
    obtain ⟨s, h_as, h_sa⟩ := exists_homotopyInverse ha
    have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2
      ⟨a, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h_sa,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h_as⟩
    have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hfr
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁p₁ hp₁s₁)
    have hAdj1 : IsQuasicategoryLeftAdjoint p₀ (s₁ ≫ r ≫ a) := by
      refine adj.of_categoricalEquivalences hs (categoricalEquivalences.id_mem _) ?_ ?_
      · rw [← hap, ← Category.assoc]
        exact (h_sa.comp_right p₀).symm
      · have h2 := h_as.comp_left (s₁ ≫ r)
        simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h2
    exact hAdj1.of_areHomotopic_right (hrg.comp_left s₁)
  -- Helper: any two pullback functors along `f` are homotopic.
  have hUniq : ∀ g₁ g₂,
      (slicePullbackCorrespondence f).IsAssociatedRight g₁ →
      (slicePullbackCorrespondence f).IsAssociatedRight g₂ → AreHomotopic g₁ g₂ := by
    intro g₁ g₂ hg₁ hg₂
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 0))
    let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) (edgeEndpointPoint f 1))
    obtain ⟨ga, hga⟩ := exists_arrowPullbackFunctor hp f
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    have h1 := areHomotopic_slicePullback_arrowPullback hp f g₁ hg₁ ga hga
    have h2 := areHomotopic_slicePullback_arrowPullback hp f g₂ hg₂ ga hga
    obtain ⟨v₀, hv₀, _⟩ := exists_homotopyInverse
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0))
    have ha : AreHomotopic g₁ (g₁ ≫ u₀ ≫ v₀) := by
      simpa only [Category.comp_id] using (hv₀.symm.comp_left g₁)
    have hb : AreHomotopic (g₁ ≫ u₀ ≫ v₀) (g₂ ≫ u₀ ≫ v₀) := by
      simpa only [Category.assoc] using (h1.trans h2.symm).comp_right v₀
    have hc : AreHomotopic (g₂ ≫ u₀ ≫ v₀) g₂ := by
      simpa only [Category.comp_id] using hv₀.comp_left g₂
    exact (ha.trans hb).trans hc
  constructor
  · -- (→) If `f^*` has a right adjoint `h`, then `x × (-) = (s₁ ≫ g) ≫ p₀` has right adjoint
    -- `(s₁ ≫ g) ≫ (h ≫ p₁)`.
    intro hRight
    obtain ⟨h, hgh⟩ := hRight g hg
    have hsg : IsQuasicategoryLeftAdjoint (s₁ ≫ g) (h ≫ p₁) :=
      isQuasicategoryLeftAdjoint_comp s₁ g p₁ h
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id hp₁s₁ hs₁p₁) hgh
    have hProd : IsProductWithFunctor x ((s₁ ≫ g) ≫ p₀) :=
      ⟨s₁ ≫ g, hπg, .refl _⟩
    have hExp : IsQuasicategoryLeftAdjoint ((s₁ ≫ g) ≫ p₀) ((s₁ ≫ g) ≫ (h ≫ p₁)) :=
      isQuasicategoryLeftAdjoint_comp (s₁ ≫ g) p₀ (h ≫ p₁) (s₁ ≫ g) hsg hπg
    exact ⟨(s₁ ≫ g) ≫ p₀, (s₁ ≫ g) ≫ (h ≫ p₁), hProd, hExp⟩
  · -- (←) If `x` is exponentiable, apply HTT Lemma 5.2.5.2 to `F = (s₁ ≫ g) ≫ p₀ ⊣ E` at `t`.
    intro hx g₁ hg₁
    let g' : X ⟶ simplicialOvercategory (edgeEndpointPoint f 0) := s₁ ≫ g
    let F : X ⟶ X := g' ≫ p₀
    have hProd : IsProductWithFunctor x F := ⟨g', hπg, .refl _⟩
    obtain ⟨E, hFE⟩ := hx.exists_rightAdjoint hProd
    -- Slice `F` at `p_t := const t`: `simplicialOvercategoryPostcomp p_t F` has a right adjoint.
    have hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c :=
      isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
    let pt : (Δ[0] : SSet.{u}) ⟶ X := edgeEndpointPoint f 1
    obtain ⟨_, _, _, B, hPostAdj⟩ := DiagramSliceAdjunction.exists_rightAdjoint_postcomposition
      (p₀ := pt) (p₁ := pt ≫ F) (h := reflHomotopy (pt ≫ F)) hFE hPB
      (hasDiagramLimits_point X) (reflPostcomposition (pt ≫ F))
    rw [reflPostcomposition_functor, Category.comp_id] at hPostAdj
    -- Factor `simplicialOvercategoryPostcomp pt F` as `postcomp g' ≫ postcomp p₀`.
    let v : (simplicialOvercategory (edgeEndpointPoint f 0)) _⦋0⦌ := g'.app (op ⦋0⦌) t
    have hvFinal : IsFinal (simplicialOvercategory (edgeEndpointPoint f 0)) v :=
      hπg.isFinal_map ht
    have hptg' : pt ≫ g' = SSet.const v := by
      change SSet.const t ≫ g' = SSet.const (g'.app (op ⦋0⦌) t)
      exact SSet.const_comp t g'
    let : (simplicialOvercategory (pt ≫ g')).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (pt ≫ F)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    -- `postcomp p₀ : (X_{/x})_{/v} ⟶ X_{/p₀(v)}` is a trivial Kan fibration because `p₀` is a
    -- right fibration.
    have hRightFib : IsRightFibration p₀ := isRightFibration_simplicialOvercategoryProjection _
    have hTrivPost : trivialKanFibrations (simplicialOvercategoryPostcomp (pt ≫ g') p₀) := by
      have h1 := hRightFib.trivialKanFibrations_simplicialOvercategoryPostcomp_point (SSet.const v)
      have hAux : ∀ {a b : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (edgeEndpointPoint f 0)}
          (hab : a = b), trivialKanFibrations (simplicialOvercategoryPostcomp b p₀) →
            trivialKanFibrations (simplicialOvercategoryPostcomp a p₀) := by
        rintro a _ rfl h; exact h
      exact hAux hptg' h1
    have hEqPost : categoricalEquivalences (simplicialOvercategoryPostcomp (pt ≫ g') p₀) :=
      categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivPost)
    -- `simplicialOvercategoryPostcomp pt F = postcomp g' ≫ postcomp p₀ ≫ eqToHom`.
    have hComp : simplicialOvercategoryPostcomp pt F =
        simplicialOvercategoryPostcomp pt g' ≫
          simplicialOvercategoryPostcomp (pt ≫ g') p₀ ≫
            eqToHom (congrArg simplicialOvercategory (Category.assoc pt g' p₀)) := by
      apply (simplicialOvercategoryHomEquiv (pt ≫ F) _).injective
      apply Subtype.ext
      rw [← Category.id_comp (simplicialOvercategoryPostcomp pt F),
        simplicialOvercategoryHomEquiv_postcomp]
      have hcast : ∀ {a b : (Δ[0] : SSet.{u}) ⟶ X} (hab : a = b) {A : SSet.{u}}
          (k : A ⟶ simplicialOvercategory a),
          (simplicialOvercategoryHomEquiv b A (k ≫ eqToHom (congrArg simplicialOvercategory hab))).val =
            (simplicialOvercategoryHomEquiv a A k).val := by
        rintro a _ rfl A k; simp
      rw [← Category.assoc (simplicialOvercategoryPostcomp pt g'), hcast (Category.assoc pt g' p₀),
        simplicialOvercategoryHomEquiv_postcomp,
        ← Category.id_comp (simplicialOvercategoryPostcomp pt g'),
        simplicialOvercategoryHomEquiv_postcomp, Category.assoc]
    -- Also `q_v : (X_{/x})_{/(pt ≫ g')} ⟶ X_{/x}` is a categorical equivalence since `v` is final.
    let q_v := simplicialOvercategoryProjection (pt ≫ g')
    have hqv : categoricalEquivalences q_v := by
      have h1 : categoricalEquivalences
          (simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)) :=
        categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal hvFinal
      have hAux : ∀ {a b : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (edgeEndpointPoint f 0)}
          (hab : a = b), categoricalEquivalences (simplicialOvercategoryProjection b) →
            categoricalEquivalences (simplicialOvercategoryProjection a) := by
        rintro a _ rfl h; exact h
      exact hAux hptg' h1
    -- Combine: `b := postcomp p₀ ≫ eqToHom` and `q_v` are categorical equivalences, so we transport
    -- `hPostAdj` along `id : X_{/t} ⟶ X_{/t}` and `b_inv ≫ q_v : X_{/F(t)} ⟶ X_{/x}` to get a
    -- right adjoint to `p₁ ≫ g'`, which is homotopic to `g₁`!
    let b : simplicialOvercategory (pt ≫ g') ⟶ simplicialOvercategory (pt ≫ F) :=
      simplicialOvercategoryPostcomp (pt ≫ g') p₀ ≫
        eqToHom (congrArg simplicialOvercategory (Category.assoc pt g' p₀))
    have hb : categoricalEquivalences b :=
      categoricalEquivalences.comp_mem _ _ hEqPost (categoricalEquivalences.of_isIso _)
    obtain ⟨q_vInv, hqv1, hqv2⟩ := exists_homotopyInverse hqv
    have hqvInv : categoricalEquivalences q_vInv :=
      (categoricalEquivalences_iff_exists_inverse q_vInv).2
        ⟨q_v, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hqv2,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hqv1⟩
    let c : simplicialOvercategory (edgeEndpointPoint f 0) ⟶ simplicialOvercategory (pt ≫ F) :=
      q_vInv ≫ b
    have hc : categoricalEquivalences c := categoricalEquivalences.comp_mem _ _ hqvInv hb
    have hPostProj : simplicialOvercategoryPostcomp pt g' ≫ q_v = p₁ ≫ g' :=
      simplicialOvercategoryPostcomp_projection pt g'
    have hSquare : AreHomotopic ((p₁ ≫ g') ≫ c) (𝟙 _ ≫ simplicialOvercategoryPostcomp pt F) := by
      rw [Category.id_comp, hComp]
      have h0 : AreHomotopic ((p₁ ≫ g') ≫ q_vInv ≫ b)
          (((simplicialOvercategoryPostcomp pt g' ≫ q_v) ≫ q_vInv) ≫ b) := by
        rw [hPostProj, Category.assoc]
        exact .refl _
      have h1 : AreHomotopic (simplicialOvercategoryPostcomp pt g' ≫ (q_v ≫ q_vInv))
          (simplicialOvercategoryPostcomp pt g') := by
        simpa only [Category.comp_id] using hqv1.comp_left (simplicialOvercategoryPostcomp pt g')
      have h2 : AreHomotopic (((simplicialOvercategoryPostcomp pt g' ≫ q_v) ≫ q_vInv) ≫ b)
          (simplicialOvercategoryPostcomp pt g' ≫ b) := by
        simpa only [Category.assoc] using h1.comp_right b
      exact h0.trans h2
    have hR : IsQuasicategoryLeftAdjoint (p₁ ≫ g')
        (c ≫ simplicialOvercategoryPostcomp (pt ≫ F) E ≫ B.functor) :=
      hPostAdj.of_categoricalEquivalences (categoricalEquivalences.id_mem _) hc hSquare
        (by rw [Category.comp_id]; exact .refl _)
    have hpg₁ : AreHomotopic (p₁ ≫ g') g₁ := by
      have h1 : AreHomotopic ((p₁ ≫ s₁) ≫ g) g := by
        simpa only [Category.id_comp] using hs₁p₁.comp_right g
      exact (show AreHomotopic (p₁ ≫ s₁ ≫ g) ((p₁ ≫ s₁) ≫ g) by
        rw [Category.assoc]; exact .refl _).trans (h1.trans (hUniq g g₁ hg hg₁))
    exact ⟨c ≫ simplicialOvercategoryPostcomp (pt ≫ F) E ≫ B.functor,
      hR.of_areHomotopic_left hpg₁⟩

/-- **HTT Remark 6.1.3.11 (local Cartesian closedness ⇒ Cartesian closedness).**
Every locally Cartesian closed ∞-category with a final object is Cartesian closed. -/
theorem IsLocallyCartesianClosed.isCartesianClosed {X : SSet.{u}} [X.Quasicategory]
    (hX : IsLocallyCartesianClosed X) (ht : ∃ t, IsFinal X t) :
    IsCartesianClosed X := by
  refine ⟨ht, fun x ↦ ?_⟩
  obtain ⟨t, htf⟩ := ht
  obtain ⟨e, he₀, he₁⟩ := htf.exists_hom x
  let f : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e
  have hf₀ : edgeVertex f 0 = x := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, he₀]
  have hf₁ : edgeVertex f 1 = t := by
    rw [← edge_δ_zero, Equiv.apply_symm_apply, he₁]
  rw [← hf₀]
  exact (hasRightAdjoint_slicePullback_to_isFinal_iff_isExponentiable hX.1 f (hf₁ ▸ htf)).1
    (fun g hg ↦ (isLocallyCartesianClosed_iff_slicePullback.1 hX).2 f g hg)

/-! ### Section 5: ∞-Topoi and spaces are locally Cartesian closed and Cartesian closed -/

/-- Every ∞-topos is locally Cartesian closed (HTT Remark 6.1.3.11 / Proposition 6.3.5.1). -/
theorem isLocallyCartesianClosed_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsLocallyCartesianClosed X := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have hp : IsCartesianFibration (arrowEndpoint X 1) := hX.connectivityAmbient.isCartesianFibration
  rw [isLocallyCartesianClosed_iff_slicePullback]
  refine ⟨hp, fun f g hg ↦ ?_⟩
  have h1 : IsInfinityTopos.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint f 1)) :=
    isInfinityTopos_simplicialOvercategory hX (edgeVertex f 1)
  have h0 : IsInfinityTopos.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint f 0)) :=
    isInfinityTopos_simplicialOvercategory hX (edgeVertex f 0)
  have hPres : PresheafAmbient.PreservesSmallColimits.{u} g := fun {K} _ q hq ↦
    (hasUniversalColimitsOfShape_iff_slicePullback.1 (hX.hasSmallUniversalColimits K)).2 f g hg q hq
  exact h1.exists_rightAdjoint h0 (@hPres)

/-- Every ∞-topos is Cartesian closed. -/
theorem isCartesianClosed_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsCartesianClosed X := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact (isLocallyCartesianClosed_of_isInfinityTopos hX).isCartesianClosed
    hX.connectivityAmbient.exists_isFinal

/-- The ∞-category of spaces `spaces.{u}` is locally Cartesian closed. -/
theorem spaces_isLocallyCartesianClosed : IsLocallyCartesianClosed spaces.{u} :=
  isLocallyCartesianClosed_of_isInfinityTopos isInfinityTopos_spaces

/-- The ∞-category of spaces `spaces.{u}` is Cartesian closed. -/
theorem spaces_isCartesianClosed : IsCartesianClosed spaces.{u} :=
  isCartesianClosed_of_isInfinityTopos isInfinityTopos_spaces

/-! ### Section 6: Presentable localization, small limits, and Adjoint Functor Theorem -/

private theorem isFullyFaithful_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  unfold SimplicialMap.IsFullyFaithful SimplicialFunctor.IsFullyFaithful at *
  rw [Functor.map_comp]
  intro x y
  have := hf x y
  have := hg ((coherentRealization.map f).obj x) ((coherentRealization.map f).obj y)
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫ (coherentRealization.map g).map _ _))
  rw [Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful functor reflects colimit diagrams. -/
private theorem isColimitDiagram_of_fullyFaithful {K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram (q ≫ f)) :
    IsColimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hq' : IsLimitDiagram (oppositeCoconeDiagram q ≫ opFunctor.map f) := by
    rw [← oppositeCoconeDiagram_postcomp]
    exact (isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ f)).1 hq
  exact (isColimitDiagram_iff_isLimitDiagram_opposite q).2
    (isLimitDiagram_of_fullyFaithful (SimplicialMap.isFullyFaithful_op hf) _ hq')

/-- An endomorphism `u : X ⟶ X` whose left-precomposition on `X ⟶ X` is bijective is an
isomorphism. -/
private theorem isIso_of_bijective_comp_left {C : Type*} [Category* C] {X : C} (u : X ⟶ X)
    (hu : Function.Bijective (fun g : X ⟶ X ↦ u ≫ g)) : IsIso u := by
  obtain ⟨v, hv⟩ := hu.2 (𝟙 X)
  change u ≫ v = 𝟙 X at hv
  have hvu : v ≫ u = 𝟙 X := hu.1 (by
    change u ≫ (v ≫ u) = u ≫ 𝟙 X
    rw [← Category.assoc, hv, Category.id_comp, Category.comp_id])
  exact ⟨v, hv, hvu⟩

private theorem areHomotopic_op {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  let : coherentIso.{u}.op.KanComplex := inferInstance
  have hWC : IsWeaklyContractible coherentIso.{u}.op :=
    (isWeaklyContractible_op_iff coherentIso.{u}).2 coherentIso_isWeaklyContractible
  have hne : (opObjEquiv.symm SSet.coherentIso.x₀ : coherentIso.{u}.op _⦋0⦌) ≠
      opObjEquiv.symm SSet.coherentIso.x₁ :=
    fun e ↦ coherentIso_x₀_ne_x₁ (opObjEquiv.symm.injective e)
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom hWC hne _ _).2
  let pIso := CartesianMonoidalCategory.prodComparisonIso opFunctor.{u} A coherentIso.{u}
  have hpf : pIso.hom ≫ CartesianMonoidalCategory.fst _ _ =
      opFunctor.map (CartesianMonoidalCategory.fst A coherentIso.{u}) :=
    CartesianMonoidalCategory.prodComparison_fst opFunctor A coherentIso.{u}
  have hps : pIso.hom ≫ CartesianMonoidalCategory.snd _ _ =
      opFunctor.map (CartesianMonoidalCategory.snd A coherentIso.{u}) :=
    CartesianMonoidalCategory.prodComparison_snd opFunctor A coherentIso.{u}
  refine ⟨pIso.inv ≫ opFunctor.map H, ?_, ?_⟩
  · have hEnd : CartesianMonoidalCategory.lift (𝟙 A.op)
        (SSet.const (opObjEquiv.symm SSet.coherentIso.x₀)) ≫ pIso.inv =
        opFunctor.map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) := by
      rw [Iso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, hpf, ← Functor.map_comp]
        simp
      · rw [Category.assoc, hps, ← Functor.map_comp,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        ext n s; rfl
    rw [← Category.assoc, hEnd, ← Functor.map_comp, h₀]
  · have hEnd : CartesianMonoidalCategory.lift (𝟙 A.op)
        (SSet.const (opObjEquiv.symm SSet.coherentIso.x₁)) ≫ pIso.inv =
        opFunctor.map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) := by
      rw [Iso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, hpf, ← Functor.map_comp]
        simp
      · rw [Category.assoc, hps, ← Functor.map_comp,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        ext n s; rfl
    rw [← Category.assoc, hEnd, ← Functor.map_comp, h₁]

private theorem isIso_homMk_opEdge_iff {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    IsIso (HomotopyCategory.homMk (opEdge e)) ↔ IsIso (HomotopyCategory.homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  constructor
  · rintro ⟨invData⟩
    let inverse : X.Edge y x := Edge.mk (SSet.opObjEquiv invData.inv.edge)
      (by simp [SSet.δ_opObjEquiv, invData.inv.tgt_eq])
      (by simp [SSet.δ_opObjEquiv, invData.inv.src_eq])
    have hi : opEdge inverse = invData.inv := Edge.ext (Equiv.symm_apply_apply _ _)
    exact ⟨⟨inverse, unopTriangle (by simpa only [hi, opEdge_id] using invData.invHomId),
      unopTriangle (by simpa only [hi, opEdge_id] using invData.homInvId)⟩⟩
  · rintro ⟨invData⟩
    exact ⟨⟨opEdge invData.inv,
      by simpa only [opEdge_id] using opTriangle invData.invHomId,
      by simpa only [opEdge_id] using opTriangle invData.homInvId⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `presheavesValueLift` with respect to precomposition along `k.op`. -/
private theorem presheavesValueLift_pre {A B : SSet.{u + 1}} (k : A ⟶ B) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((pre (opFunctor.map k)).app spaces.{u}) ≫
        presheavesValueLift A =
      presheavesValueLift B ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (opFunctor.map k))).app spaces.{u + 1} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  unfold presheavesValueLift
  have h1 : U.map ((pre (opFunctor.map k)).app spaces.{u}) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.op spaces.{u} =
      simplicialULiftExpComparison.{u + 1, u + 2} B.op spaces.{u} ≫
        (pre (U.map (opFunctor.map k))).app (U.obj spaces.{u}) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_pre_app, simplicialULiftExpComparison,
      simplicialULiftExpComparison, uncurry_curry, uncurry_curry]
    have hμ : (U.obj A.op ◁ U.map ((pre (opFunctor.map k)).app spaces.{u})) ≫
        Functor.LaxMonoidal.μ U A.op ((ihom A.op).obj spaces.{u}) =
        Functor.LaxMonoidal.μ U A.op ((ihom B.op).obj spaces.{u}) ≫
          U.map (A.op ◁ (pre (opFunctor.map k)).app spaces.{u}) := by
      simp
    have hμL : (U.map (opFunctor.map k) ▷ U.obj ((ihom B.op).obj spaces.{u})) ≫
        Functor.LaxMonoidal.μ U B.op ((ihom B.op).obj spaces.{u}) =
        Functor.LaxMonoidal.μ U A.op ((ihom B.op).obj spaces.{u}) ≫
          U.map (opFunctor.map k ▷ (ihom B.op).obj spaces.{u}) := by
      simp
    rw [← Category.assoc, hμ, Category.assoc, ← U.map_comp, ← Category.assoc, hμL, Category.assoc,
      ← U.map_comp]
    congr 2
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg (simplicialULiftExpComparison.{u + 1, u + 2} B.op spaces.{u} ≫ ·)
    ((pre (U.map (opFunctor.map k))).naturality spacesValueUniverseLift.{u}).symm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `presheavesValueLift` with `evalAtVertex`. -/
private theorem presheavesValueLift_evalAtVertex {B : SSet.{u + 1}} (x : B _⦋0⦌) :
    presheavesValueLift B ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1} =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (evalAtVertex (opObjEquiv.symm x) spaces.{u}) ≫ spacesValueUniverseLift.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  unfold presheavesValueLift
  rw [Category.assoc]
  have hnat : (ihom (U.obj B.op)).map spacesValueUniverseLift.{u} ≫
      evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1} =
      evalAtVertex (printedYonedaEvaluationVertex x) (U.obj spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
    rw [comp_evalAtVertex, uncurry_eq, ihom.ev_naturality, ← Category.assoc]
    rfl
  rw [hnat, ← Category.assoc]
  congr 1
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  have hLift : CartesianMonoidalCategory.lift (SSet.const (printedYonedaEvaluationVertex x))
      (𝟙 (U.obj ((ihom B.op).obj spaces.{u}))) ≫
      Functor.LaxMonoidal.μ U B.op ((ihom B.op).obj spaces.{u}) =
      U.map (CartesianMonoidalCategory.lift (SSet.const (opObjEquiv.symm x))
        (𝟙 ((ihom B.op).obj spaces.{u}))) := by
    symm
    rw [← IsIso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · have hfst : inv (Functor.LaxMonoidal.μ U B.op ((ihom B.op).obj spaces.{u})) ≫
          CartesianMonoidalCategory.fst _ _ = U.map (CartesianMonoidalCategory.fst _ _) := by
        rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
      rw [Category.assoc, hfst, ← U.map_comp, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
    · have hsnd : inv (Functor.LaxMonoidal.μ U B.op ((ihom B.op).obj spaces.{u})) ≫
          CartesianMonoidalCategory.snd _ _ = U.map (CartesianMonoidalCategory.snd _ _) := by
        rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
      rw [Category.assoc, hsnd, ← U.map_comp, CartesianMonoidalCategory.lift_snd,
        U.map_id, CartesianMonoidalCategory.lift_snd]
  rw [← Category.assoc, hLift, ← U.map_comp]
  exact congrArg U.map
    ((comp_evalAtVertex (opObjEquiv.symm x) (𝟙 ((ihom B.op).obj spaces.{u}))).symm.trans
      (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `locallySmallYonedaEmbedding X hLocal` at a `κ`-compact object `x₀` preserves all
`u`-small `κ`-filtered colimits. -/
private theorem locallySmallYoneda_eval_preserves_kappaFiltered
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hLocal : IsLocallySmallQuasicategory.{u, u + 1} X)
    {κ : Cardinal.{u}} {x₀ : X _⦋0⦌} (hx₀ : IsKappaCompactObject.{u + 1, u, u} κ x₀)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ locallySmallYonedaEmbedding X hLocal ≫
      evalAtVertex (opObjEquiv.symm x₀) spaces.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let jX := locallySmallYonedaEmbedding X hLocal
  let ev₀ := evalAtVertex (opObjEquiv.symm x₀) spaces.{u}
  let f := printedYonedaEmbedding X ≫
    evalAtVertex (printedYonedaEvaluationVertex x₀) spaces.{u + 1}
  let : (U.obj X).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X).2 inferInstance
  let : (U.obj spaces.{u}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff spaces.{u}).2 inferInstance
  -- Step 1: `IndAmbient.liftCone c ≫ f` is a colimit diagram in `spaces.{u + 1}`.
  have hGeomUnder : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection
        (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) c) (simplicialRightConeDiagram.app K)) :=
    (isKappaCompactObject_iff_geometric x₀).1 hx₀ |>.2 hK c hc
  have hGeomFixed : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (LeanFormalizations.Quasicategories.fixedSourceArrowsTarget x₀) c)
        (simplicialRightConeDiagram.app K)) :=
    ((compactPullbackZigzag (fixedSource_zigzag_pointUnder x₀) c).geometric_restriction_iff
      (simplicialRightConeDiagram.app K)).2 hGeomUnder
  have hGeomLift : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (LeanFormalizations.Quasicategories.fixedSourceArrowsTarget (ULift.up x₀))
        (IndAmbient.liftCone.{u + 1, u + 2} c)) (simplicialRightConeDiagram.app (U.obj K))) :=
    (geometric_fixedSource_liftCone_iff x₀ c).2 hGeomFixed
  let : FunctorToTypes.Small.{u + 1} (U.obj K) :=
    fun d ↦ Small.mk' (Equiv.ulift.{u + 2, u + 1} (α := K.obj d))
  have hColimF : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ f) :=
    (fixedSource_comp_colimit_iff (IndAmbient.liftCone.{u + 1, u + 2} c) (ULift.up x₀) f
      (evalAtVertex_classifiedBy_fixedSource x₀)).2 hGeomLift
  -- Step 2: By homotopy `U.map jX ≫ presheavesValueLift X ≃ printedYonedaEmbedding X`,
  -- `IndAmbient.liftCone (c ≫ jX ≫ ev₀) ≫ spacesValueUniverseLift` is a colimit diagram.
  have hHom : AreHomotopic
      (U.map (jX ≫ ev₀) ≫ spacesValueUniverseLift.{u}) f := by
    have h1 := (isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hLocal).comp_right
      (evalAtVertex (printedYonedaEvaluationVertex x₀) spaces.{u + 1})
    rw [Category.assoc, presheavesValueLift_evalAtVertex x₀, ← Category.assoc, ← U.map_comp] at h1
    exact h1
  have hColimLift : IsColimitDiagram
      (IndAmbient.liftCone.{u + 1, u + 2} (c ≫ jX ≫ ev₀) ≫ spacesValueUniverseLift.{u}) := by
    have hEq : IndAmbient.liftCone.{u + 1, u + 2} (c ≫ jX ≫ ev₀) ≫ spacesValueUniverseLift.{u} =
        IndAmbient.liftCone.{u + 1, u + 2} c ≫ (U.map (jX ≫ ev₀) ≫ spacesValueUniverseLift.{u}) := by
      unfold IndAmbient.liftCone
      rw [Category.assoc, Category.assoc, U.map_comp]
      rfl
    rw [hEq]
    exact (isColimitDiagram_comp_iff_of_areHomotopic hHom _).2 hColimF
  -- Step 3: Reflect along fully faithful `spacesValueUniverseLift.{u}` and descend along `U`.
  have hColimU : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} (c ≫ jX ≫ ev₀)) :=
    isColimitDiagram_of_fullyFaithful spacesValueUniverseLift_isFullyFaithful _ hColimLift
  exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).1 hColimU

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Theorem 5.5.1.1 (1) ⇒ (5), without the accessibility of the localization.** Every
presentable ∞-category `X : SSet.{u + 1}` is a reflective localization of `printedPresheaves A`
for a small quasicategory `A : SSet.{u}` (with `L ⊣ R`, `R` fully faithful, and `L` preserving
`u`-small colimits; accessibility/continuity of `R` is not asserted here). -/
theorem exists_presheafLocalization_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (L : printedPresheaves A ⟶ X) (R : X ⟶ printedPresheaves A),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧
        PresheafAmbient.PreservesSmallColimits.{u} L := by
  have hLocalX : IsLocallySmallQuasicategory.{u, u + 1} X := hX.1.1
  obtain ⟨κ, hAcc⟩ := hX.1.2
  have hColimX : PresheafUniversalProperty.AdmitsSmallColimits.{u} X := hX.2
  obtain ⟨_, B, _, _, f, hf, hComp, hGen⟩ := hAcc
  -- Step 1: Small model `A : SSet.{u}` with `(SSet.uliftFunctor.{u + 1, u}).obj A ≅ B`.
  obtain ⟨A, _, ⟨eAmb⟩⟩ := exists_smallModel_quasicategory.{u, 0} B
  let L₀ := SSet.uliftFunctor.{u + 1, u}
  let eSelf : L₀.obj A ≅ PresheafAmbient.ambientLift.{u, 0}.obj (L₀.obj A) :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) (by intro _ _ _; rfl)
  let eB : L₀.obj A ≅ B := eSelf ≪≫ eAmb
  let f₀ : L₀.obj A ⟶ X := eB.hom ≫ f
  let : (L₀.obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hf₀ : SimplicialMap.IsFullyFaithful f₀ := by
    have hIso : SimplicialMap.IsFullyFaithful eB.hom :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eB.hom)).1
    exact isFullyFaithful_comp hIso hf
  have hComp₀ (a : (L₀.obj A) _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (f₀.app (op ⦋0⦌) a) :=
    hComp (eB.hom.app (op ⦋0⦌) a)
  -- Step 2: Extend `f₀` to a small-colimit-preserving functor `L : printedPresheaves A ⟶ X`.
  have hYonRes : categoricalEquivalences (PresheafUniversalProperty.yonedaRestriction A X) :=
    PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A hColimX
  have hEss := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hYonRes) |>.2
  obtain ⟨v, ⟨isoV⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (L₀.obj A) X f₀))
  let L : printedPresheaves A ⟶ X :=
    (SSet.functionSpaceVertexEquiv (printedPresheaves A) X).symm (HomotopyCategory.objEquiv v).val
  have hL : PresheafUniversalProperty.PreservesSmallColimits.{u} L := by
    intro K _ q hq
    exact (mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv v).property q hq
  have hLf₀ : AreHomotopic (printedYonedaEmbedding A ≫ L) f₀ := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have hvEq : (mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A X)).obj v =
        HomotopyCategory.mk
          (SSet.functionSpaceVertexEquiv (L₀.obj A) X (printedYonedaEmbedding A ≫ L)) := by
      have h1 : v = HomotopyCategory.mk (HomotopyCategory.objEquiv v) :=
        (HomotopyCategory.objEquiv.symm_apply_apply v).symm
      rw [h1, SSet.mapHomotopyCategory_obj_mk]
      apply congrArg HomotopyCategory.mk
      change ((pre (printedYonedaEmbedding A)).app X).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv v).val = _
      rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv (printedPresheaves A) X)
        (HomotopyCategory.objEquiv v).val]
      exact functionSpaceVertexEquiv_pre (printedYonedaEmbedding A) L
    exact ⟨eqToIso hvEq.symm ≪≫ isoV⟩
  -- Step 3: Right adjoint `R : X ⟶ printedPresheaves A` via HTT Corollary 5.2.6.5.
  let k : L₀.obj A ⟶ X := printedYonedaEmbedding A ≫ L
  let jX := locallySmallYonedaEmbedding X hLocalX
  let R : X ⟶ printedPresheaves A := jX ≫ (pre (opFunctor.map k)).app spaces.{u}
  have adjLR : IsQuasicategoryLeftAdjoint L R :=
    (presheafColimitAdjunction_locallySmallYonedaEmbedding hLocalX L hL).1
  have hkFF : SimplicialMap.IsFullyFaithful k := isFullyFaithful_of_areHomotopic hLf₀.symm hf₀
  -- Step 4: `printedYonedaEmbedding A ≃ k ≫ R`.
  have hYonKR : AreHomotopic (printedYonedaEmbedding A) (k ≫ R) := by
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    apply areHomotopic_of_uliftFunctor_map
    apply areHomotopic_of_comp_presheavesValueLift (L₀.obj A)
    have h1 : AreHomotopic (printedYonedaEmbedding (L₀.obj A))
        (U.map (printedYonedaEmbedding A) ≫ presheavesValueLift (L₀.obj A)) :=
      areHomotopic_printedYonedaEmbedding_ulift A
    have h2 : AreHomotopic (printedYonedaEmbedding (L₀.obj A))
        (U.map k ≫ printedYonedaEmbedding X ≫
          (pre (U.map (opFunctor.map k))).app spaces.{u + 1}) :=
      areHomotopic_printedYonedaEmbedding_of_isFullyFaithful hkFF
    have h3 : AreHomotopic
        (U.map k ≫ (U.map jX ≫ presheavesValueLift X) ≫
          (pre (U.map (opFunctor.map k))).app spaces.{u + 1})
        (U.map k ≫ printedYonedaEmbedding X ≫
          (pre (U.map (opFunctor.map k))).app spaces.{u + 1}) :=
      ((isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hLocalX).comp_right _).comp_left _
    have h4 : U.map (k ≫ R) ≫ presheavesValueLift (L₀.obj A) =
        U.map k ≫ (U.map jX ≫ presheavesValueLift X) ≫
          (pre (U.map (opFunctor.map k))).app spaces.{u + 1} := by
      let preK : ((ihom X.op).obj spaces.{u}) ⟶ ((ihom (L₀.obj A).op).obj spaces.{u}) :=
        (pre (opFunctor.map k)).app spaces.{u}
      have hKR : k ≫ R = k ≫ jX ≫ preK := rfl
      calc
        U.map (k ≫ R) ≫ presheavesValueLift (L₀.obj A)
            = U.map (k ≫ jX ≫ preK) ≫ presheavesValueLift (L₀.obj A) := by rw [hKR]
        _ = U.map k ≫ U.map jX ≫ U.map preK ≫ presheavesValueLift (L₀.obj A) := by
              simp only [U.map_comp, Category.assoc]
        _ = U.map k ≫ U.map jX ≫ presheavesValueLift X ≫
              (pre (U.map (opFunctor.map k))).app spaces.{u + 1} := by
              rw [presheavesValueLift_pre k]
        _ = U.map k ≫ (U.map jX ≫ presheavesValueLift X) ≫
              (pre (U.map (opFunctor.map k))).app spaces.{u + 1} := by
              simp only [Category.assoc]
    rw [h4]
    exact h1.symm.trans (h2.trans h3.symm)
  -- Step 5: `R` preserves `u`-small `κ`-filtered colimits.
  have hR_filt : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K κ → ∀ (c : simplicialRightCone K ⟶ X),
      IsColimitDiagram c → IsColimitDiagram (c ≫ R) := by
    intro K _ hK c hc
    apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ R)
      (fun _ ↦ exists_colimitDiagram_spaces _)).2
    intro s
    have hEval : R ≫ evalAtVertex s spaces.{u} =
        jX ≫ evalAtVertex (opObjEquiv.symm (k.app (op ⦋0⦌) (opObjEquiv s))) spaces.{u} := by
      dsimp only [R]
      rw [Category.assoc]
      congr 1
      let s' : (L₀.obj A).op _⦋0⦌ := s
      have hs : (opFunctor.map k).app (op ⦋0⦌) s' = opObjEquiv.symm (k.app (op ⦋0⦌) (opObjEquiv s)) := by
        apply opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [← hs]
      change (pre (opFunctor.map k)).app spaces.{u} ≫ evalAtVertex s' spaces.{u} = _
      have hpre := uncurry_pre_app (opFunctor.map k) (𝟙 ((ihom X.op).obj spaces.{u}))
      rw [Category.id_comp] at hpre
      rw [comp_evalAtVertex, hpre]
      have hLift : CartesianMonoidalCategory.lift (SSet.const s') (𝟙 ((ihom X.op).obj spaces.{u})) ≫
          (opFunctor.map k ▷ (ihom X.op).obj spaces.{u}) =
          CartesianMonoidalCategory.lift (SSet.const ((opFunctor.map k).app (op ⦋0⦌) s'))
            (𝟙 ((ihom X.op).obj spaces.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]
        · simp
      rw [← Category.assoc, hLift]
      exact (comp_evalAtVertex ((opFunctor.map k).app (op ⦋0⦌) s') (𝟙 _)).symm.trans
        (Category.id_comp _)
    rw [Category.assoc, hEval]
    obtain ⟨isoK⟩ := hLf₀.nonempty_iso_app (opObjEquiv s)
    have hCompK : IsKappaCompactObject.{u + 1, u, u} κ (k.app (op ⦋0⦌) (opObjEquiv s)) :=
      IsKappaCompactObject.of_retract
        ⟨isoK.hom, isoK.inv, isoK.hom_inv_id⟩ (hComp₀ (opObjEquiv s))
    exact locallySmallYoneda_eval_preserves_kappaFiltered hLocalX hCompK hK c hc
  -- Step 6: Show the unit of `R.op ⊣ L.op` is an isomorphism at every `op (k a)`.
  let : X.op.Quasicategory := quasicategory_op
  let : (printedPresheaves A).op.Quasicategory := quasicategory_op
  have adjOp : IsQuasicategoryLeftAdjoint (opFunctor.map R) (opFunctor.map L) := adjLR.op
  obtain ⟨ηOp, hηOp⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (opFunctor.map R) (opFunctor.map L)).1 adjOp
  let adjHoOp : mapHomotopyCategory (opFunctor.map R) ⊣ mapHomotopyCategory (opFunctor.map L) :=
    ordinaryAdjunction ηOp hηOp
  have hηOpIso_k (a : (L₀.obj A) _⦋0⦌) :
      IsIso (HomotopyCategory.homMk (ηOp.component (opObjEquiv.symm (k.app (op ⦋0⦌) a)))) := by
    rw [← ordinaryAdjunction_unit_app ηOp hηOp]
    let jaOp : (printedPresheaves A).op _⦋0⦌ :=
      (opFunctor.map (printedYonedaEmbedding A)).app (op ⦋0⦌) (opObjEquiv.symm a)
    have hCounitIso : IsIso (adjHoOp.counit.app (HomotopyCategory.mk jaOp)) := by
      have hYonOp : AreHomotopic (opFunctor.map (printedYonedaEmbedding A))
          (opFunctor.map k ≫ opFunctor.map R) := by
        simpa only [Functor.map_comp] using areHomotopic_op hYonKR
      obtain ⟨isoKR⟩ := hYonOp.nonempty_iso_app (opObjEquiv.symm a)
      have hLja : (mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp) =
          HomotopyCategory.mk ((opFunctor.map k).app (op ⦋0⦌) (opObjEquiv.symm a)) := by
        rw [SSet.mapHomotopyCategory_obj_mk]
        apply congrArg HomotopyCategory.mk
        change (opFunctor.map (printedYonedaEmbedding A) ≫ opFunctor.map L).app (op ⦋0⦌)
          (opObjEquiv.symm a) = _
        rw [← Functor.map_comp]
      have hRLja : (mapHomotopyCategory (opFunctor.map R)).obj
            ((mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp)) =
          HomotopyCategory.mk ((opFunctor.map k ≫ opFunctor.map R).app (op ⦋0⦌) (opObjEquiv.symm a)) := by
        rw [hLja, SSet.mapHomotopyCategory_obj_mk]
        rfl
      let i : HomotopyCategory.mk jaOp ≅
          (mapHomotopyCategory (opFunctor.map R)).obj
            ((mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp)) :=
        isoKR ≪≫ eqToIso hRLja.symm
      let u : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp :=
        i.hom ≫ adjHoOp.counit.app (HomotopyCategory.mk jaOp)
      obtain ⟨ffJOp⟩ := (SimplicialMap.isFullyFaithful_op (printedYonedaEmbedding_isFullyFaithful A)).ordinary
      obtain ⟨ffKOp⟩ := (SimplicialMap.isFullyFaithful_op hkFF).ordinary
      have hBijLOp : Function.Bijective
          (fun g : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp ↦
            (mapHomotopyCategory (opFunctor.map L)).map g) := by
        have hcomp : mapHomotopyCategory (opFunctor.map k) =
            mapHomotopyCategory (opFunctor.map (printedYonedaEmbedding A)) ⋙
              mapHomotopyCategory (opFunctor.map L) := by
          have hk' : opFunctor.map k =
              opFunctor.map (printedYonedaEmbedding A) ≫ opFunctor.map L :=
            Functor.map_comp opFunctor (printedYonedaEmbedding A) L
          rw [hk']
          exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
        let e1 : (HomotopyCategory.mk (opObjEquiv.symm a) ⟶ HomotopyCategory.mk (opObjEquiv.symm a)) ≃
            (HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp) :=
          ffJOp.homEquiv
        let e2 : (HomotopyCategory.mk (opObjEquiv.symm a) ⟶ HomotopyCategory.mk (opObjEquiv.symm a)) ≃
            ((mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp) ⟶
              (mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp)) :=
          ffKOp.homEquiv
        have hMapEq : ∀ g, (mapHomotopyCategory (opFunctor.map L)).map (e1 g) = e2 g := by
          intro g
          change (mapHomotopyCategory (opFunctor.map L)).map
              ((mapHomotopyCategory (opFunctor.map (printedYonedaEmbedding A))).map g) =
            (mapHomotopyCategory (opFunctor.map k)).map g
          have hc := Functor.congr_hom hcomp g
          simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] at hc
          exact hc.symm
        have hFun : (fun g ↦ (mapHomotopyCategory (opFunctor.map L)).map g) = e2 ∘ e1.symm := by
          funext g
          have h := hMapEq (e1.symm g)
          simpa using h
        rw [hFun]
        exact e2.bijective.comp e1.symm.bijective
      have hBijCounit : Function.Bijective
          (fun g : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp ↦
            adjHoOp.counit.app (HomotopyCategory.mk jaOp) ≫ g) := by
        have hEq : (fun g : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp ↦
              adjHoOp.counit.app (HomotopyCategory.mk jaOp) ≫ g) =
            (fun m ↦ (adjHoOp.homEquiv _ (HomotopyCategory.mk jaOp)).symm m) ∘
              (fun g ↦ (mapHomotopyCategory (opFunctor.map L)).map g) := by
          funext g
          dsimp only [Function.comp_apply]
          rw [Adjunction.homEquiv_symm_apply]
          exact (adjHoOp.counit.naturality g).symm
        rw [hEq]
        exact (adjHoOp.homEquiv _ _).symm.bijective.comp hBijLOp
      have hBijU : Function.Bijective
          (fun g : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp ↦ u ≫ g) := by
        have hEq : (fun g : HomotopyCategory.mk jaOp ⟶ HomotopyCategory.mk jaOp ↦ u ≫ g) =
            (Iso.homCongr i.symm (Iso.refl _)) ∘
              (fun g ↦ adjHoOp.counit.app (HomotopyCategory.mk jaOp) ≫ g) := by
          funext g; simp [u, Category.assoc]
        rw [hEq]
        exact (Iso.homCongr i.symm (Iso.refl _)).bijective.comp hBijCounit
      have : IsIso u := isIso_of_bijective_comp_left u hBijU
      exact IsIso.of_isIso_comp_left i.hom (adjHoOp.counit.app (HomotopyCategory.mk jaOp))
    have hTri := adjHoOp.right_triangle_components (HomotopyCategory.mk jaOp)
    have : IsIso (adjHoOp.counit.app (HomotopyCategory.mk jaOp)) := hCounitIso
    have hUnitIso : IsIso (adjHoOp.unit.app ((mapHomotopyCategory (opFunctor.map L)).obj
        (HomotopyCategory.mk jaOp))) := by
      have : IsIso (adjHoOp.unit.app ((mapHomotopyCategory (opFunctor.map L)).obj
          (HomotopyCategory.mk jaOp)) ≫
          (mapHomotopyCategory (opFunctor.map L)).map
            (adjHoOp.counit.app (HomotopyCategory.mk jaOp))) := by
        rw [hTri]; exact CategoryTheory.IsIso.id _
      exact IsIso.of_isIso_comp_right _ ((mapHomotopyCategory (opFunctor.map L)).map
        (adjHoOp.counit.app (HomotopyCategory.mk jaOp)))
    have hObjEq : (mapHomotopyCategory (opFunctor.map L)).obj (HomotopyCategory.mk jaOp) =
        HomotopyCategory.mk (opObjEquiv.symm (k.app (op ⦋0⦌) a)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      apply congrArg HomotopyCategory.mk
      change (opFunctor.map (printedYonedaEmbedding A) ≫ opFunctor.map L).app (op ⦋0⦌)
        (opObjEquiv.symm a) = _
      rw [← Functor.map_comp]
      rfl
    have hTransport : ∀ {u v : X.op.HomotopyCategory}, u = v →
        IsIso (adjHoOp.unit.app u) → IsIso (adjHoOp.unit.app v) := by
      rintro u _ rfl h; exact h
    exact hTransport hObjEq hUnitIso
  -- Step 7: Show `ηOp.component` is an isomorphism at every vertex of `X.op` via `hGen` and
  -- `isIso_apex_of_isColimitDiagram`.
  have hηOpIso_of_iso {y₁ y₂ : X _⦋0⦌}
      (hIso : Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂))
      (h1 : IsIso (HomotopyCategory.homMk (ηOp.component (opObjEquiv.symm y₁)))) :
      IsIso (HomotopyCategory.homMk (ηOp.component (opObjEquiv.symm y₂))) := by
    obtain ⟨i⟩ := hIso
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    have : IsIso (HomotopyCategory.homMk e) := he ▸ inferInstance
    have hOpIso : IsIso (HomotopyCategory.homMk (opEdge e)) := (isIso_homMk_opEdge_iff e).2 this
    let j : HomotopyCategory.mk (opObjEquiv.symm y₂) ≅ HomotopyCategory.mk (opObjEquiv.symm y₁) :=
      asIso (HomotopyCategory.homMk (opEdge e))
    rw [← ordinaryAdjunction_unit_app ηOp hηOp] at h1 ⊢
    have hNat := adjHoOp.unit.naturality j.hom
    simp only [Functor.id_map] at hNat
    have h1' : IsIso (j.hom ≫ adjHoOp.unit.app (HomotopyCategory.mk (opObjEquiv.symm y₁))) :=
      inferInstance
    rw [hNat] at h1'
    exact IsIso.of_isIso_comp_right (adjHoOp.unit.app (HomotopyCategory.mk (opObjEquiv.symm y₂)))
      ((mapHomotopyCategory (opFunctor.map R) ⋙ mapHomotopyCategory (opFunctor.map L)).map j.hom)
  have hηOpAll : ∀ z : X.op _⦋0⦌, IsIso (HomotopyCategory.homMk (ηOp.component z)) := by
    intro z
    let x : X _⦋0⦌ := opObjEquiv z
    have hz : z = opObjEquiv.symm x := (Equiv.symm_apply_apply opObjEquiv z).symm
    rw [hz]
    obtain ⟨K, _, hK, d, c, hcd, hcColim, ⟨isoApex⟩⟩ := hGen x
    let H : X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X := ηOp.opCounit.h
    let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
        (c ▷ Δ[1]) ≫ H)
    have hH0 : SSet.ι₀ ≫ H = R ≫ L := ηOp.opCounit.h₀
    have hH1 : SSet.ι₁ ≫ H = 𝟙 X := ηOp.opCounit.h₁
    have hHEdge_eq (y : X _⦋0⦌) :
        (opEdge (SliceClassification.homEdge ηOp.opCounit y)).edge =
          (ηOp.component (opObjEquiv.symm y)).edge :=
      SliceClassification.opEdge_homEdge_opCounit ηOp y
    have hHEdge_iff (y : X _⦋0⦌) :
        IsIso (HomotopyCategory.homMk (SliceClassification.homEdge ηOp.opCounit y)) ↔
        IsIso (HomotopyCategory.homMk (ηOp.component (opObjEquiv.symm y))) := by
      rw [← isIso_homMk_opEdge_iff]
      exact ⟨fun h ↦ isIso_homMk_of_edge_eq _ _ (hHEdge_eq y) h,
        fun h ↦ isIso_homMk_of_edge_eq _ _ (hHEdge_eq y).symm h⟩
    have hα0 : α ≫ arrowEndpoint X 0 = c ≫ R ≫ L := by
      dsimp only [α]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      have hPair : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (simplicialRightCone K) ≫
          (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1]) = c ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.ι₀, SSet.comp_const]
      calc
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (simplicialRightCone K) ≫
            (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1]) ≫ H
            = (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (simplicialRightCone K) ≫
                (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1])) ≫ H := by
                simp only [Category.assoc]
        _ = (c ≫ SSet.ι₀) ≫ H := by rw [hPair]
        _ = c ≫ R ≫ L := by rw [Category.assoc, hH0]
    have hα1 : α ≫ arrowEndpoint X 1 = c := by
      dsimp only [α]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      have hPair : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (simplicialRightCone K) ≫
          (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1]) = c ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.ι₁, SSet.comp_const]
      calc
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (simplicialRightCone K) ≫
            (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1]) ≫ H
            = (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (simplicialRightCone K) ≫
                (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫ (c ▷ Δ[1])) ≫ H := by
                simp only [Category.assoc]
        _ = (c ≫ SSet.ι₁) ≫ H := by rw [hPair]
        _ = c := by rw [Category.assoc, hH1, Category.comp_id]
    have hαCol0 : IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
      rw [hα0, ← Category.assoc]
      exact hL (c ≫ R) (hR_filt hK c hcColim)
    have hαCol1 : IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
      rw [hα1]; exact hcColim
    have hαVertex (w : (simplicialRightCone K) _⦋0⦌) :
        (arrowVertexEdge (α.app (op ⦋0⦌) w)).edge =
          (SliceClassification.homEdge ηOp.opCounit (c.app (op ⦋0⦌) w)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1])
        (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) w)))) = _
      rw [Equiv.symm_apply_apply]
      have hw : SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) w) = SSet.const w ≫ α := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rw [hw, uncurry_natural_left]
      dsimp only [α, H]
      rw [uncurry_curry]
      have hMid : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ SSet.const w) ≫
          (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
          (c ▷ (Δ[1] : SSet.{u + 1})) =
          CartesianMonoidalCategory.lift (SSet.const (c.app (op ⦋0⦌) w)) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]
        · simp
      calc
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
              (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            ((Δ[1] : SSet.{u + 1}) ◁ SSet.const w) ≫
            (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
            (c ▷ (Δ[1] : SSet.{u + 1})) ≫ ηOp.opCounit.h
            = (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
                  (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
                ((Δ[1] : SSet.{u + 1}) ◁ SSet.const w) ≫
                (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
                (c ▷ (Δ[1] : SSet.{u + 1}))) ≫ ηOp.opCounit.h := by
                simp only [Category.assoc]
        _ = CartesianMonoidalCategory.lift (SSet.const (c.app (op ⦋0⦌) w)) (𝟙 Δ[1]) ≫
              ηOp.opCounit.h := by rw [hMid]
    have hApexIso := isIso_apex_of_isColimitDiagram α hαCol0 hαCol1 fun k₀ ↦ by
      show IsIso (HomotopyCategory.homMk
        (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ α).app (op ⦋0⦌) k₀)))
      have h1 := hαVertex ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k₀)
      refine isIso_homMk_of_edge_eq _ _ h1.symm ((hHEdge_iff _).2 ?_)
      have hck : c.app (op ⦋0⦌) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k₀) =
          f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀) :=
        congrArg (fun m : K ⟶ X ↦ m.app (op ⦋0⦌) k₀) hcd
      let a₀ : (L₀.obj A) _⦋0⦌ := eB.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀)
      have hf₀a : f₀.app (op ⦋0⦌) a₀ = f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀) := by
        dsimp only [f₀, a₀]
        change f.app (op ⦋0⦌) ((eB.inv ≫ eB.hom).app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀)) = _
        rw [Iso.inv_hom_id]
        rfl
      rw [hck, ← hf₀a]
      exact hηOpIso_of_iso (hLf₀.nonempty_iso_app a₀) (hηOpIso_k a₀)
    have hApexEq : (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α))).edge =
        (SliceClassification.homEdge ηOp.opCounit
          (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).edge := by
      have hv : SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α) =
          α.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hv]
      exact hαVertex (simplicialRightConeVertex K)
    have hApexη : IsIso (HomotopyCategory.homMk
        (ηOp.component (opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))))) :=
      (hHEdge_iff _).1 (isIso_homMk_of_edge_eq _ _ hApexEq hApexIso)
    exact hηOpIso_of_iso ⟨isoApex⟩ hApexη
  -- Step 8: Conclude `SimplicialMap.IsFullyFaithful R`!
  have hROpFF : SimplicialMap.IsFullyFaithful (opFunctor.map R) :=
    (ηOp.isFullyFaithful_iff_isIso_component hηOp).2 hηOpAll
  have hRFF : SimplicialMap.IsFullyFaithful R := by
    have h2 := SimplicialMap.isFullyFaithful_op hROpFF
    have hEq : R = (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (opFunctor.map R) ≫
        (opFunctorCompOpFunctorIso.app (printedPresheaves A)).hom := by
      have hn := opFunctorCompOpFunctorIso.hom.naturality R
      change opFunctor.map (opFunctor.map R) ≫
          (opFunctorCompOpFunctorIso.app (printedPresheaves A)).hom =
        (opFunctorCompOpFunctorIso.app X).hom ≫ R at hn
      rw [hn, Iso.inv_hom_id_assoc]
    rw [hEq]
    have hIso1 : SimplicialMap.IsFullyFaithful (opFunctorCompOpFunctorIso.app X).inv :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    have hIso2 : SimplicialMap.IsFullyFaithful
        (opFunctorCompOpFunctorIso.app (printedPresheaves A)).hom :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    exact isFullyFaithful_comp hIso1 (isFullyFaithful_comp h2 hIso2)
  exact ⟨A, inferInstance, L, R, adjLR, hRFF, hL⟩

/-- **HTT Corollary 5.5.2.4.** Every presentable ∞-category admits all `u`-small limits. -/
theorem admitsSmallLimits_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (d : K ⟶ X) :
    ∃ q : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨A, _, L, R, adjLR, hRFF, -⟩ := exists_presheafLocalization_of_isPresentable hX
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact ReflectiveTargetLimits.exists_target_limit adjLR hRFF
    (fun b ↦ (exists_limitAndColimitDiagrams_presheaves b).1) d

/-- Every presentable ∞-category admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`). -/
theorem isCartesianFibration_arrowTarget_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun d ↦ by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  obtain ⟨q, hq, hlim⟩ := admitsSmallLimits_of_isPresentable hX p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  simpa only [c, Equiv.apply_symm_apply] using hlim

/-- Every presentable ∞-category admits a final object. -/
theorem exists_isFinal_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    ∃ t : X _⦋0⦌, IsFinal X t := by
  obtain ⟨A, _, L, R, adjLR, hRFF, -⟩ := exists_presheafLocalization_of_isPresentable hX
  exact adjLR.exists_isFinal hRFF (exists_isFinal_presheaves A)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.5.2.9(1) & Remark 5.5.2.10 (Adjoint Functor Theorem for presentable
∞-categories).** Let `X, Y : SSet.{u + 1}` be quasicategories with `X` presentable and `Y` locally
`u`-small. Then every functor `F : X ⟶ Y` preserving `u`-small colimits admits a right adjoint
`G : Y ⟶ X`. -/
theorem exists_rightAdjoint_of_isPresentable
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hY : IsLocallySmallQuasicategory.{u, u + 1} Y)
    {F : X ⟶ Y} (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ∃ G : Y ⟶ X, IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨A, _, L, R, adjLR, hRFF, hL⟩ := exists_presheafLocalization_of_isPresentable hX
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLF : PresheafUniversalProperty.PreservesSmallColimits.{u} (L ≫ F) := by
    intro K _ q hq
    exact isColimitDiagram_of_eq (Category.assoc q L F) (hF (q ≫ L) (hL q hq))
  let G₀ : Y ⟶ printedPresheaves A := locallySmallYonedaEmbedding Y hY ≫
    (pre (opFunctor.map (printedYonedaEmbedding A ≫ L ≫ F))).app spaces.{u}
  have adjLF : IsQuasicategoryLeftAdjoint (L ≫ F) G₀ :=
    (presheafColimitAdjunction_locallySmallYonedaEmbedding hY (L ≫ F) hLF).1
  let G : Y ⟶ X := G₀ ≫ L
  -- Show `G₀` is homotopic to `G ≫ R = G₀ ≫ (L ≫ R)` via the unit of `L ⊣ R`.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 adjLR
  let A₁ : mapHomotopyCategory L ⊣ mapHomotopyCategory R := ordinaryAdjunction η hη
  obtain ⟨A₂⟩ := adjLF.nonempty_adjunction
  have hCounitIso : IsIso A₁.counit := by
    obtain ⟨ffR⟩ := hRFF.ordinary
    let := ffR.full
    let := ffR.faithful
    infer_instance
  have hHomG : AreHomotopic G₀ (G ≫ R) := by
    refine areHomotopic_of_pointwise_isIso ((G₀ ▷ Δ[1]) ≫ η.h)
      (by
        have h0 : SSet.ι₀ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1})) = G₀ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
        calc
          SSet.ι₀ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
              = (SSet.ι₀ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫ η.h := (Category.assoc _ _ _).symm
          _ = G₀ ≫ (SSet.ι₀ ≫ η.h) := by rw [h0, Category.assoc]
          _ = G₀ := by rw [η.h₀, Category.comp_id])
      (by
        have h1 : SSet.ι₁ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1})) = G₀ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
        calc
          SSet.ι₁ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
              = (SSet.ι₁ ≫ (G₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫ η.h := (Category.assoc _ _ _).symm
          _ = G₀ ≫ (SSet.ι₁ ≫ η.h) := by rw [h1, Category.assoc]
          _ = G ≫ R := by rw [η.h₁, ← Category.assoc])
      fun y ↦ ?_
    -- Show `η.component (G₀ y)` is an isomorphism in `Ho(printedPresheaves A)`.
    have hEdgeEq : (Edge.mk' (SSet.yonedaEquiv
        (IntervalCorrespondence.intervalEdge y ≫ (G₀ ▷ Δ[1]) ≫ η.h))).edge =
        (η.component (G₀.app (op ⦋0⦌) y)).edge := by
      rw [Edge.mk'_edge]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      rw [η.component_yoneda (G₀.app (op ⦋0⦌) y), ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    refine isIso_homMk_of_edge_eq _ _ hEdgeEq.symm ?_
    rw [← ordinaryAdjunction_unit_app η hη]
    let py := HomotopyCategory.mk (G₀.app (op ⦋0⦌) y)
    have hpy : py = (mapHomotopyCategory G₀).obj (HomotopyCategory.mk y) :=
      (SSet.mapHomotopyCategory_obj_mk G₀ y).symm
    have hLFcomp : mapHomotopyCategory (L ≫ F) = mapHomotopyCategory L ⋙ mapHomotopyCategory F :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp L F)
    let eLF : mapHomotopyCategory (L ≫ F) ≅ mapHomotopyCategory L ⋙ mapHomotopyCategory F :=
      eqToIso hLFcomp
    let m : (mapHomotopyCategory (L ≫ F)).obj ((mapHomotopyCategory R).obj ((mapHomotopyCategory L).obj py)) ⟶
        HomotopyCategory.mk y :=
      eLF.hom.app _ ≫ (mapHomotopyCategory F).map (A₁.counit.app ((mapHomotopyCategory L).obj py)) ≫
        eLF.inv.app py ≫ (mapHomotopyCategory (L ≫ F)).map (eqToHom hpy) ≫
        A₂.counit.app (HomotopyCategory.mk y)
    let r : (mapHomotopyCategory R).obj ((mapHomotopyCategory L).obj py) ⟶ py :=
      A₂.homEquiv _ (HomotopyCategory.mk y) m ≫ eqToHom hpy.symm
    have hLeft : A₁.unit.app py ≫ r = 𝟙 py := by
      apply (cancel_mono (eqToHom hpy)).1
      simp only [Category.assoc]
      apply (A₂.homEquiv py (HomotopyCategory.mk y)).symm.injective
      rw [show r ≫ eqToHom hpy = A₂.homEquiv _ (HomotopyCategory.mk y) m by simp [r],
        Adjunction.homEquiv_naturality_left_symm]
      dsimp only [Functor.comp_obj]
      rw [Equiv.symm_apply_apply]
      dsimp only [m]
      have hNatLF := eLF.hom.naturality (A₁.unit.app py)
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hNatLF
      rw [← Category.assoc, hNatLF, Category.assoc]
      have hTri := A₁.left_triangle_components py
      have hF : (mapHomotopyCategory F).map ((mapHomotopyCategory L).map (A₁.unit.app py)) ≫
          (mapHomotopyCategory F).map (A₁.counit.app ((mapHomotopyCategory L).obj py)) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, hTri]
        exact CategoryTheory.Functor.map_id _ _
      have hF_assoc : ∀ {W : Y.HomotopyCategory}
            (q : (mapHomotopyCategory F).obj ((mapHomotopyCategory L).obj py) ⟶ W),
            (mapHomotopyCategory F).map ((mapHomotopyCategory L).map (A₁.unit.app py)) ≫
            (mapHomotopyCategory F).map (A₁.counit.app ((mapHomotopyCategory L).obj py)) ≫ q = q := by
        intro W q
        rw [← Category.assoc, hF, Category.id_comp]
      rw [hF_assoc, Iso.hom_inv_id_app_assoc, Adjunction.homEquiv_counit]
      simp
    have hRight : r ≫ A₁.unit.app py = 𝟙 _ := by
      apply (A₁.homEquiv _ _).symm.injective
      have hLunitIso : IsIso ((mapHomotopyCategory L).map (A₁.unit.app py)) := by
        have : IsIso ((mapHomotopyCategory L).map (A₁.unit.app py) ≫
            A₁.counit.app ((mapHomotopyCategory L).obj py)) := by
          rw [A₁.left_triangle_components py]; exact CategoryTheory.IsIso.id _
        exact IsIso.of_isIso_comp_right _ (A₁.counit.app ((mapHomotopyCategory L).obj py))
      rw [← cancel_epi ((mapHomotopyCategory L).map (A₁.unit.app py)),
        Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
        ← Functor.map_comp_assoc, ← Category.assoc, hLeft]
      simp
    exact ⟨r, hLeft, hRight⟩
  -- Restrict `adjLF' : (L ≫ F) ⊣ (G ≫ R)` along `R` via `essentialImageSubcategory R`.
  have adjLF' : IsQuasicategoryLeftAdjoint (L ≫ F) (G ≫ R) :=
    adjLF.of_areHomotopic_right hHomG
  let E := essentialImageSubcategory R
  let : (E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let T : Y.Subcomplex := fullSubcategory Y (fun _ ↦ True)
  let : (T : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hT_iso : IsIso T.ι := by
    have htop : T = ⊤ := by
      apply top_le_iff.mp
      intro d x _
      exact (mem_fullSubcategory_obj _ x).2 fun _ ↦ trivial
    rw [htop]; infer_instance
  let toT : Y ⟶ (T : SSet.{u + 1}) := inv T.ι
  have htoT : toT ≫ T.ι = 𝟙 Y := IsIso.inv_hom_id T.ι
  have hResAdj : IsQuasicategoryLeftAdjoint (E.ι ≫ (L ≫ F) ≫ toT) (T.ι ≫ G ≫ toEssentialImage R) :=
    adjLF'.restrict_fullSubcategories
      (by rw [Category.assoc, Category.assoc, htoT, Category.comp_id])
      (by rw [Category.assoc, Category.assoc, toEssentialImage_ι])
  have hRtoE : categoricalEquivalences (toEssentialImage R) :=
    categoricalEquivalences_toEssentialImage hRFF
  have hT_eq : categoricalEquivalences toT := categoricalEquivalences.of_isIso toT
  -- Show `AreHomotopic (R ≫ L) (𝟙 X)` from `SimplicialMap.IsFullyFaithful R`!
  have hRL_id : AreHomotopic (R ≫ L) (𝟙 X) := by
    let : X.op.Quasicategory := quasicategory_op
    let : (printedPresheaves A).op.Quasicategory := quasicategory_op
    let : X.op.op.Quasicategory := quasicategory_op
    have hOp := adjLR.op.areHomotopic_id_of_isFullyFaithful (SimplicialMap.isFullyFaithful_op hRFF)
    have h2 := areHomotopic_op hOp
    have hNat : (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (opFunctor.map (R ≫ L)) ≫
        (opFunctorCompOpFunctorIso.app X).hom = R ≫ L := by
      have hn := opFunctorCompOpFunctorIso.hom.naturality (R ≫ L)
      change opFunctor.map (opFunctor.map (R ≫ L)) ≫ (opFunctorCompOpFunctorIso.app X).hom =
        (opFunctorCompOpFunctorIso.app X).hom ≫ (R ≫ L) at hn
      rw [hn, Iso.inv_hom_id_assoc]
    have hId : (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (𝟙 X.op) ≫
        (opFunctorCompOpFunctorIso.app X).hom = 𝟙 X := by
      simp
    rw [← hNat, ← hId]
    have h2' : AreHomotopic (opFunctor.map (opFunctor.map (R ≫ L))) (opFunctor.map (𝟙 X.op)) := by
      simpa only [Functor.map_comp] using h2
    exact (h2'.comp_right _).comp_left _
  refine ⟨G, hResAdj.of_categoricalEquivalences hRtoE hT_eq ?_ ?_⟩
  · -- `F ≫ toT ≃ toEssentialImage R ≫ (E.ι ≫ (L ≫ F) ≫ toT)`.
    have h1 : toEssentialImage R ≫ (E.ι ≫ (L ≫ F) ≫ toT) = ((R ≫ L) ≫ F) ≫ toT := by
      rw [← Category.assoc, toEssentialImage_ι, Category.assoc, Category.assoc, Category.assoc]
    rw [h1]
    have h2 : AreHomotopic F ((R ≫ L) ≫ F) := by
      simpa only [Category.id_comp] using hRL_id.symm.comp_right F
    exact h2.comp_right toT
  · -- `G ≫ toEssentialImage R ≃ toT ≫ (T.ι ≫ G ≫ toEssentialImage R)`.
    rw [← Category.assoc, htoT, Category.id_comp]
    exact .refl _

/-! ### Section 7: Full equivalence of HTT Remark 6.1.3.11 for presentable ∞-categories -/

/-- **HTT Remark 6.1.3.11 (equivalence for presentable ∞-categories).**
Let `X : SSet.{u + 1}` be a presentable ∞-category (`IsPresentableQuasicategory.{u, u + 1} X`).
Then small colimits in `X` are universal (`HasSmallUniversalColimits.{u + 1, u} X`) **if and only
if** `X` is locally Cartesian closed (`IsLocallyCartesianClosed X`, i.e., for every morphism
`f : X₀ → Y₀`, the pullback functor `f^* : X_{/Y₀} ⟶ X_{/X₀}` admits a right adjoint `f_*`). -/
theorem hasSmallUniversalColimits_iff_isLocallyCartesianClosed_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    HasSmallUniversalColimits.{u + 1, u} X ↔ IsLocallyCartesianClosed X := by
  constructor
  · intro hUniv
    rw [isLocallyCartesianClosed_iff_slicePullback]
    refine ⟨isCartesianFibration_arrowTarget_of_isPresentable hX, fun f g hg ↦ ?_⟩
    let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have h1 : IsPresentableQuasicategory.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint f 1)) :=
      hX.simplicialOvercategory (edgeEndpointPoint f 1)
    have h0 : IsPresentableQuasicategory.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint f 0)) :=
      hX.simplicialOvercategory (edgeEndpointPoint f 0)
    have hPres : PresheafAmbient.PreservesSmallColimits.{u} g := fun {K} _ q hq ↦
      (hasUniversalColimitsOfShape_iff_slicePullback.1 (hUniv K)).2 f g hg q hq
    exact exists_rightAdjoint_of_isPresentable h1 h0.1.1 (@hPres)
  · exact IsLocallyCartesianClosed.hasSmallUniversalColimits

/-- **HTT Remark 6.1.3.11 (Cartesian closedness corollary).** Every presentable ∞-category with
universal small colimits is Cartesian closed (every object `Z` admits an exponential `Z^X`). -/
theorem isCartesianClosed_of_isPresentable_hasSmallUniversalColimits
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    IsCartesianClosed X :=
  ((hasSmallUniversalColimits_iff_isLocallyCartesianClosed_of_isPresentable hX).1
    hUniv).isCartesianClosed (exists_isFinal_of_isPresentable hX)

/-! ### Section 8: Ordinary 1-category and complete-lattice bridges -/

section OrdinaryCategoryBridge

variable {C : Type u} [Category.{u} C]

/-- Equivalence between `IsExponentiable x` and the existence of a right adjoint to any specified
product-with-`x` functor `P`. -/
private theorem isExponentiable_iff_of_isProductWithFunctor {X : SSet.{u}} [X.Quasicategory]
    {x : X _⦋0⦌} {P : X ⟶ X} (hP : IsProductWithFunctor x P) :
    IsExponentiable x ↔ ∃ E : X ⟶ X, IsQuasicategoryLeftAdjoint P E :=
  ⟨fun hx ↦ hx.exists_rightAdjoint hP, fun ⟨E, hE⟩ ↦ ⟨P, E, hP, hE⟩⟩

private noncomputable def nervePreimage {A B : Type u} [Category.{u} A] [Category.{u} B]
    (g : nerve A ⟶ nerve B) : A ⥤ B :=
  (nerveFunctor.{u, u}.preimage (X := Cat.of A) (Y := Cat.of B) g).toFunctor

private theorem nerveMap_nervePreimage {A B : Type u} [Category.{u} A] [Category.{u} B]
    (g : nerve A ⟶ nerve B) : nerveMap (nervePreimage g) = g :=
  nerveFunctor.{u, u}.map_preimage (X := Cat.of A) (Y := Cat.of B) g

private abbrev nervePt {C : Type u} [Category.{u} C] (x : C) : (nerve C) _⦋0⦌ :=
  nerveEquiv.symm x

private theorem nerveMap_injective {A B : Type u} [Category.{u} A] [Category.{u} B]
    {F G : A ⥤ B} (h : nerveMap F = nerveMap G) : F = G :=
  congrArg Cat.Hom.toFunctor
    (nerveFunctor.{u, u}.map_injective (X := Cat.of A) (Y := Cat.of B)
      (a₁ := Cat.Hom.ofFunctor (C := Cat.of A) (D := Cat.of B) F)
      (a₂ := Cat.Hom.ofFunctor (C := Cat.of A) (D := Cat.of B) G) h)

private theorem arrow_eqToHom_left {f g : Arrow C} (h : f = g) :
    (eqToHom h).left = eqToHom (congrArg Arrow.left h) := by
  cases h; rfl

private theorem arrow_eqToHom_right {f g : Arrow C} (h : f = g) :
    (eqToHom h).right = eqToHom (congrArg Arrow.right h) := by
  cases h; rfl

private theorem over_eqToHom_left {x : C} {a b : Over x} (h : a = b) :
    (eqToHom h).left = eqToHom (congrArg Over.left h) := by
  cases h; rfl

/-- Evaluation functor `ULift (Fin (1 + 1)) × Arrow C ⥤ C` sending `(0, f) ↦ f.left`,
`(1, f) ↦ f.right`, and the non-identity morphism `(0 ≤ 1, α)` to `α.left ≫ g.hom`. -/
private def arrowEvalFunctor (C : Type u) [Category.{u} C] :
    ULift.{u} (Fin (1 + 1)) × Arrow C ⥤ C where
  obj p := match p.1.down with
    | ⟨0, _⟩ => p.2.left
    | ⟨1, _⟩ => p.2.right
  map {p q} φ :=
    match p, q, φ with
    | (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), (_, α) => α.left
    | (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, g), (_, α) => α.left ≫ g.hom
    | (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), (hij, _) => absurd (leOfHom hij) (Nat.not_succ_le_zero 0)
    | (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (_, α) => α.right
  map_id p :=
    match p with
    | (⟨⟨0, _⟩⟩, _) => rfl
    | (⟨⟨1, _⟩⟩, _) => rfl
  map_comp {p q r} φ ψ :=
    match p, q, r, φ, ψ with
    | (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), (_, _), (_, _) => rfl
    | (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (_, _), (_, _) => by simp [Category.assoc]
    | (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (_, _), (_, _) => by simp [Category.assoc]
    | (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (_, _), (_, _) => rfl
    | (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), _, (hjk, _) =>
        absurd (leOfHom hjk) (Nat.not_succ_le_zero 0)
    | (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), _, (hij, _), _ =>
        absurd (leOfHom hij) (Nat.not_succ_le_zero 0)
    | (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), _, (hjk, _) =>
        absurd (leOfHom hjk) (Nat.not_succ_le_zero 0)

/-- Auxiliary `n`-simplex of `nerve (Arrow C)` extracted from a functor
`F : ULift (Fin (1 + 1)) × ULift (Fin (n + 1)) ⥤ C`. -/
private def uncurryToComposableArrows {n : ℕ}
    (F : ULift.{u} (Fin (1 + 1)) × ULift.{u} (Fin (n + 1)) ⥤ C) :
    ComposableArrows (Arrow C) n where
  obj i := CategoryTheory.Arrow.mk (F.map (X := (⟨0⟩, ⟨i⟩)) (Y := (⟨1⟩, ⟨i⟩))
    (homOfLE (show (⟨(0 : Fin (1 + 1))⟩ : ULift.{u} (Fin (1 + 1))) ≤ ⟨1⟩ from Nat.zero_le 1), 𝟙 _))
  map {i j} hij :=
    { left := F.map (X := (⟨0⟩, ⟨i⟩)) (Y := (⟨0⟩, ⟨j⟩))
        (𝟙 _, homOfLE (ULift.up_le.2 (leOfHom hij)))
      right := F.map (X := (⟨1⟩, ⟨i⟩)) (Y := (⟨1⟩, ⟨j⟩))
        (𝟙 _, homOfLE (ULift.up_le.2 (leOfHom hij)))
      w := by
        change F.map (X := (⟨0⟩, ⟨i⟩)) (Y := (⟨0⟩, ⟨j⟩))
            (𝟙 _, homOfLE (ULift.up_le.2 (leOfHom hij))) ≫
          F.map (X := (⟨0⟩, ⟨j⟩)) (Y := (⟨1⟩, ⟨j⟩))
            (homOfLE (show (⟨(0 : Fin (1 + 1))⟩ : ULift.{u} (Fin (1 + 1))) ≤ ⟨1⟩ from Nat.zero_le 1),
              𝟙 _) =
          F.map (X := (⟨0⟩, ⟨i⟩)) (Y := (⟨1⟩, ⟨i⟩))
            (homOfLE (show (⟨(0 : Fin (1 + 1))⟩ : ULift.{u} (Fin (1 + 1))) ≤ ⟨1⟩ from Nat.zero_le 1),
              𝟙 _) ≫
          F.map (X := (⟨1⟩, ⟨i⟩)) (Y := (⟨1⟩, ⟨j⟩))
            (𝟙 _, homOfLE (ULift.up_le.2 (leOfHom hij)))
        rw [← F.map_comp, ← F.map_comp]
        congr 1 }
  map_id i := by
    ext <;> exact F.map_id _
  map_comp {i j k} f g := by
    ext <;> exact F.map_comp _ _

/-- The canonical isomorphism `nerve (Arrow C) ≅ (ihom Δ[1]).obj (nerve C)` for a small-hom
category `C : Type u` `[Category.{u} C]`. -/
private def nerveArrowToIhom (C : Type u) [Category.{u} C] :
    nerve (Arrow C) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve C) :=
  curry (((stdSimplex.isoNerve.{u} 1).hom ▷ nerve (Arrow C)) ≫
    (nerveProdIso (ULift.{u} (Fin (1 + 1))) (Arrow C)).inv ≫ nerveMap (arrowEvalFunctor C))

private theorem nerveProdIso_hom_fst (A B : Type u) [Category.{u} A] [Category.{u} B] :
    (nerveProdIso A B).hom ≫ CartesianMonoidalCategory.fst (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.fst A B) := rfl

private theorem nerveProdIso_hom_snd (A B : Type u) [Category.{u} A] [Category.{u} B] :
    (nerveProdIso A B).hom ≫ CartesianMonoidalCategory.snd (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.snd A B) := rfl

private theorem nerveArrowToIhom_target (C : Type u) [Category.{u} C] :
    nerveArrowToIhom C ≫ arrowEndpoint (nerve C) 1 = nerveMap (Arrow.rightFunc : Arrow C ⥤ C) := by
  rw [nerveArrowToIhom, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (nerve (Arrow C)) ≫
      ((stdSimplex.isoNerve.{u} 1).hom ▷ nerve (Arrow C)) ≫
      (nerveProdIso (ULift.{u} (Fin (1 + 1))) (Arrow C)).inv =
      nerveMap (Functor.prod' ((Functor.const (Arrow C)).obj ⟨(1 : Fin (1 + 1))⟩) (𝟭 (Arrow C))) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, nerveProdIso_hom_fst,
        CartesianMonoidalCategory.whiskerRight_fst]
      apply SSet.hom_ext; intro d; obtain ⟨⟨n⟩⟩ := d
      apply ConcreteCategory.hom_ext; intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    · simp only [Category.assoc, nerveProdIso_hom_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
      change LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (nerve (Arrow C)) ≫
        CartesianMonoidalCategory.snd _ _ = nerveMap (𝟭 (Arrow C))
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      rfl
  rw [← Category.assoc, ← Category.assoc]
  rw [Category.assoc (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 _), h1]
  change nerveMap ((Functor.prod' ((Functor.const (Arrow C)).obj ⟨(1 : Fin (1 + 1))⟩)
    (𝟭 (Arrow C))) ⋙ arrowEvalFunctor C) = nerveMap Arrow.rightFunc
  congr 1

private def uliftFinEquiv (D : Type u) [Category.{u} D] (n : ℕ) :
    ULift.{u} (Fin (n + 1)) ⥤ D ≃ ComposableArrows D n where
  toFun G :=
    { obj := fun i ↦ G.obj ⟨i⟩
      map := fun f ↦ G.map (homOfLE (ULift.up_le.2 (leOfHom f)))
      map_id := fun i ↦ G.map_id ⟨i⟩
      map_comp := fun f g ↦ G.map_comp
        (homOfLE (ULift.up_le.2 (leOfHom f)))
        (homOfLE (ULift.up_le.2 (leOfHom g))) }
  invFun s :=
    { obj := fun i ↦ s.obj i.down
      map := fun f ↦ s.map (homOfLE (ULift.up_le.1 (leOfHom f)))
      map_id := fun i ↦ s.map_id i.down
      map_comp := fun f g ↦ s.map_comp
        (homOfLE (ULift.up_le.1 (leOfHom f)))
        (homOfLE (ULift.up_le.1 (leOfHom g))) }
  left_inv _ := rfl
  right_inv _ := rfl

private theorem yonedaEquiv_symm_eq_isoNerve_comp {D : Type u} [Category.{u} D] {n : ℕ}
    (s : (nerve D) _⦋n⦌) :
    SSet.yonedaEquiv.symm s =
      (stdSimplex.isoNerve.{u} n).hom ≫ nerveMap ((uliftFinEquiv D n).symm s) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change s.map (homOfLE _) = 𝟙 _ ≫ s.map (homOfLE _) ≫ 𝟙 _
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_nerveArrowToIhom (C : Type u) [Category.{u} C] :
    IsIso (nerveArrowToIhom C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  obtain ⟨⟨n⟩⟩ := d
  rw [isIso_iff_bijective]
  let e1 : (Δ[n] : SSet.{u}) ≅ nerve (ULift.{u} (Fin (n + 1))) := stdSimplex.isoNerve.{u} n
  let e2 : (Δ[1] : SSet.{u}) ⊗ Δ[n] ≅
      nerve (ULift.{u} (Fin (1 + 1)) × ULift.{u} (Fin (n + 1))) :=
    (stdSimplex.isoNerve.{u} 1 ⊗ᵢ e1) ≪≫ (nerveProdIso _ _).symm
  have hProdAux : ∀ (G : ULift.{u} (Fin (n + 1)) ⥤ Arrow C),
      e2.inv ≫ ((Δ[1] : SSet.{u}) ◁ ((stdSimplex.isoNerve.{u} n).hom ≫ nerveMap G)) ≫
        ((stdSimplex.isoNerve.{u} 1).hom ▷ nerve (Arrow C)) ≫
        (nerveProdIso (ULift.{u} (Fin (1 + 1))) (Arrow C)).inv =
        nerveMap (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1)))) G) := by
    intro G
    rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, nerveProdIso_hom_fst,
        CartesianMonoidalCategory.whiskerRight_fst]
      dsimp only [e2, e1]
      simp [Category.assoc, nerveProdIso_hom_fst]
      rfl
    · simp only [Category.assoc, nerveProdIso_hom_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
      dsimp only [e2, e1]
      simp [Category.assoc]
      rfl
  let invFn : ((ihom (Δ[1] : SSet.{u})).obj (nerve C)) _⦋n⦌ → (nerve (Arrow C)) _⦋n⦌ := fun y ↦
    uncurryToComposableArrows (nervePreimage (e2.inv ≫ uncurry (SSet.yonedaEquiv.symm y)))
  refine Function.bijective_iff_has_inverse.2 ⟨invFn, ?_, ?_⟩
  · intro s
    dsimp only [invFn]
    have hpre : nervePreimage (e2.inv ≫ uncurry
          (SSet.yonedaEquiv.symm ((nerveArrowToIhom C).app (op ⦋n⦌) s))) =
        Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1)))) ((uliftFinEquiv (Arrow C) n).symm s) ⋙
          arrowEvalFunctor C := by
      apply nerveMap_injective
      rw [nerveMap_nervePreimage]
      have hYon : SSet.yonedaEquiv.symm ((nerveArrowToIhom C).app (op ⦋n⦌) s) =
          SSet.yonedaEquiv.symm s ≫ nerveArrowToIhom C :=
        (SSet.yonedaEquiv_symm_comp s (nerveArrowToIhom C)).symm
      rw [hYon, uncurry_natural_left, nerveArrowToIhom, uncurry_curry,
        yonedaEquiv_symm_eq_isoNerve_comp s]
      have hpa := congrArg (· ≫ nerveMap (arrowEvalFunctor C))
        (hProdAux ((uliftFinEquiv (Arrow C) n).symm s))
      change _ = nerveMap (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1))))
          ((uliftFinEquiv (Arrow C) n).symm s)) ≫ nerveMap (arrowEvalFunctor C)
      simpa only [Category.assoc] using hpa
    rw [hpre]
    let s' : ComposableArrows (Arrow C) n := s
    change uncurryToComposableArrows
        (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1)))) ((uliftFinEquiv (Arrow C) n).symm s') ⋙
          arrowEvalFunctor C) = s'
    have hobj : ∀ i : Fin (n + 1),
        (uncurryToComposableArrows
          (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1)))) ((uliftFinEquiv (Arrow C) n).symm s') ⋙
            arrowEvalFunctor C)).obj i = s'.obj i := by
      intro i
      change CategoryTheory.Arrow.mk ((s'.map (𝟙 i)).left ≫ (s'.obj i).hom) = s'.obj i
      rw [s'.map_id i]
      change CategoryTheory.Arrow.mk (𝟙 (s'.obj i).left ≫ (s'.obj i).hom) = s'.obj i
      rw [Category.id_comp]
      cases s'.obj i; rfl
    refine ComposableArrows.ext hobj (fun i hi ↦ ?_)
    ext
    · rw [CategoryTheory.Arrow.comp_left, CategoryTheory.Arrow.comp_left,
        arrow_eqToHom_left, arrow_eqToHom_left]
      simp [uncurryToComposableArrows, arrowEvalFunctor, uliftFinEquiv]
    · rw [CategoryTheory.Arrow.comp_right, CategoryTheory.Arrow.comp_right,
        arrow_eqToHom_right, arrow_eqToHom_right]
      simp [uncurryToComposableArrows, arrowEvalFunctor, uliftFinEquiv]
  · intro y
    dsimp only [invFn]
    set g : nerve (ULift.{u} (Fin (1 + 1)) × ULift.{u} (Fin (n + 1))) ⟶ nerve C :=
      e2.inv ≫ uncurry (SSet.yonedaEquiv.symm y)
    set F : ULift.{u} (Fin (1 + 1)) × ULift.{u} (Fin (n + 1)) ⥤ C := nervePreimage g
    set s : (nerve (Arrow C)) _⦋n⦌ := uncurryToComposableArrows F
    have hFg : nerveMap F = g := nerveMap_nervePreimage g
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have hYon : SSet.yonedaEquiv.symm ((nerveArrowToIhom C).app (op ⦋n⦌) s) =
        SSet.yonedaEquiv.symm s ≫ nerveArrowToIhom C :=
      (SSet.yonedaEquiv_symm_comp s (nerveArrowToIhom C)).symm
    rw [hYon, uncurry_natural_left, nerveArrowToIhom, uncurry_curry,
      yonedaEquiv_symm_eq_isoNerve_comp s]
    have hProd' : ((Δ[1] : SSet.{u}) ◁ ((stdSimplex.isoNerve.{u} n).hom ≫
          nerveMap ((uliftFinEquiv (Arrow C) n).symm s))) ≫
        ((stdSimplex.isoNerve.{u} 1).hom ▷ nerve (Arrow C)) ≫
        (nerveProdIso (ULift.{u} (Fin (1 + 1))) (Arrow C)).inv =
        e2.hom ≫ nerveMap (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1))))
          ((uliftFinEquiv (Arrow C) n).symm s)) := by
      rw [← Iso.inv_comp_eq, hProdAux]
    have hProd'' := congrArg (· ≫ nerveMap (arrowEvalFunctor C)) hProd'
    have hL : (((Δ[1] : SSet.{u}) ◁ ((stdSimplex.isoNerve.{u} n).hom ≫
          nerveMap ((uliftFinEquiv (Arrow C) n).symm s))) ≫
        ((stdSimplex.isoNerve.{u} 1).hom ▷ nerve (Arrow C)) ≫
        (nerveProdIso (ULift.{u} (Fin (1 + 1))) (Arrow C)).inv ≫
        nerveMap (arrowEvalFunctor C)) =
        e2.hom ≫ nerveMap (Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1))))
          ((uliftFinEquiv (Arrow C) n).symm s)) ≫ nerveMap (arrowEvalFunctor C) := by
      simpa only [Category.assoc] using hProd''
    rw [hL]
    have hFEq : Functor.prod (𝟭 (ULift.{u} (Fin (1 + 1))))
          ((uliftFinEquiv (Arrow C) n).symm s) ⋙ arrowEvalFunctor C = F := by
      refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun {p q} φ ↦ ?_)
      · rcases p with ⟨⟨⟨i, hi⟩⟩, ⟨j⟩⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      · rcases p with ⟨⟨⟨i, hi⟩⟩, ⟨j⟩⟩
        rcases q with ⟨⟨⟨i', hi'⟩⟩, ⟨j'⟩⟩
        rcases φ with ⟨hii', hjj'⟩
        match i, hi, i', hi' with
        | 0, _, 0, _ =>
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            change F.map (X := (⟨0⟩, ⟨j⟩)) (Y := (⟨0⟩, ⟨j'⟩)) (𝟙 _, _) =
              F.map (X := (⟨0⟩, ⟨j⟩)) (Y := (⟨0⟩, ⟨j'⟩)) (hii', hjj')
            exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        | 0, _, 1, _ =>
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            change F.map (X := (⟨0⟩, ⟨j⟩)) (Y := (⟨0⟩, ⟨j'⟩)) (𝟙 _, _) ≫
                F.map (X := (⟨0⟩, ⟨j'⟩)) (Y := (⟨1⟩, ⟨j'⟩)) (_, 𝟙 _) =
              F.map (X := (⟨0⟩, ⟨j⟩)) (Y := (⟨1⟩, ⟨j'⟩)) (hii', hjj')
            rw [← F.map_comp]
            exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        | 1, _, 0, _ =>
            exact absurd (leOfHom hii') (Nat.not_succ_le_zero 0)
        | 1, _, 1, _ =>
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            change F.map (X := (⟨1⟩, ⟨j⟩)) (Y := (⟨1⟩, ⟨j'⟩)) (𝟙 _, _) =
              F.map (X := (⟨1⟩, ⟨j⟩)) (Y := (⟨1⟩, ⟨j'⟩)) (hii', hjj')
            exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    change e2.hom ≫ nerveMap (Functor.prod (𝟭 _) ((uliftFinEquiv (Arrow C) n).symm s) ⋙
      arrowEvalFunctor C) = _
    rw [hFEq, hFg]
    dsimp only [g]
    rw [Iso.hom_inv_id_assoc]

/-- For any ordinary category `C : Type u` `[Category.{u} C]`, if the codomain functor
`Arrow.rightFunc : Arrow C ⥤ C` is a Grothendieck fibration (e.g., when `C` has pullbacks), then
`nerve C` admits pullbacks (`IsCartesianFibration (arrowEndpoint (nerve C) 1)`). -/
theorem isCartesianFibration_arrowTarget_nerve_of_isFibered
    (C : Type u) [Category.{u} C] [(Arrow.rightFunc : Arrow C ⥤ C).IsFibered] :
    IsCartesianFibration (arrowEndpoint (nerve C) 1) := by
  have : IsIso (nerveArrowToIhom C) := isIso_nerveArrowToIhom C
  have hFib : IsCartesianFibration (nerveMap (Arrow.rightFunc : Arrow C ⥤ C)) :=
    isCartesianFibration_nerveMap (Arrow.rightFunc : Arrow C ⥤ C)
  have hEq : arrowEndpoint (nerve C) 1 =
      inv (nerveArrowToIhom C) ≫ nerveMap (Arrow.rightFunc : Arrow C ⥤ C) := by
    rw [IsIso.eq_inv_comp]
    exact nerveArrowToIhom_target C
  rw [hEq]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) hFib

/-- Under `nerveOvercategoryIso C x`, the slice projection `π_x : (nerve C)_{/x} ⟶ nerve C`
matches `nerveMap (Over.forget x)`. -/
private theorem nerveOvercategoryIso_hom_forget (C : Type u) [Category.{u} C] (x : C) :
    (nerveOvercategoryIso C x).hom ≫ nerveMap (Over.forget x) =
      simplicialOvercategoryProjection (nervePoint x) := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro s
  change ((nerveOvercategoryIso C x).hom.app (op ⦋n⦌) s : ComposableArrows (Over x) n) ⋙
    Over.forget x = _
  let g := (simplicialOvercategorySimplexEquiv (nervePoint x) ⦋n⦌ s).val
  have h := nerveOvercategoryIso_hom_app_forget x n s
  have hπ := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv (nervePoint x) (SSet.yonedaEquiv.symm s))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at hπ
  change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ g) at hπ
  rw [h, hπ, SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem simplicialOvercategoryHomEquiv_eqToIso {K X T : SSet.{u}} {p q : K ⟶ X}
    (h : p = q) (f : T ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv q T (f ≫ (eqToIso (congrArg simplicialOvercategory h)).hom)).val =
      (simplicialOvercategoryHomEquiv p T f).val := by
  cases h
  simp

private theorem simplicialOvercategoryProjection_eqToIso {K X : SSet.{u}} {p q : K ⟶ X}
    (h : p = q) :
    (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection p := by
  cases h
  simp

/-- A terminal object of an ordinary category `C` is a final object of `nerve C`. -/
theorem isFinal_nerve_of_isTerminal {C : Type u} [Category.{u} C] {t : C}
    (ht : Limits.IsTerminal t) :
    IsFinal (nerve C) (nerveEquiv.symm t) := by
  let invF : C ⥤ Over t :=
    { obj := fun x ↦ Over.mk (ht.from x)
      map := fun f ↦ Over.homMk f (ht.hom_ext _ _) }
  let e : nerve (Over t) ≅ nerve C :=
    { hom := nerveMap (Over.forget t)
      inv := nerveMap invF
      hom_inv_id := by
        change nerveMap (Over.forget t ⋙ invF) = nerveMap (𝟭 (Over t))
        have h1 : Over.forget t ⋙ invF = 𝟭 (Over t) := by
          refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun {a b} f ↦ ?_)
          · cases a with | mk left right hom =>
            change Over.mk (ht.from left) = Over.mk hom
            congr 1; exact ht.hom_ext _ _
          · ext; simp [invF]
        rw [h1]
      inv_hom_id := rfl }
  have : IsIso e.hom := Iso.isIso_hom e
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (nervePt t)
  have hPt : nervePoint t = pt := SSet.yonedaEquiv_symm_zero (X := nerve C) (nervePt t)
  have : IsIso (simplicialOvercategoryProjection pt) := by
    rw [← hPt, ← nerveOvercategoryIso_hom_forget C t]
    exact inferInstance
  exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection
    (C := nerve C) (nervePt t)).2
    (by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      intro _ _ _ _; infer_instance)

/-- An ordinary right adjoint `R : C ⥤ Over x` to `Over.forget x` (the binary product `x × (-)`)
induces `IsProductWithFunctor (nerveEquiv.symm x) (nerveMap (R ⋙ Over.forget x))` on `nerve C`. -/
theorem isProductWithFunctor_nerve_of_adjunction {C : Type u} [Category.{u} C] {x : C}
    {R : C ⥤ Over x} (adj : Over.forget x ⊣ R) :
    IsProductWithFunctor (X := nerve C) (nerveEquiv.symm x) (nerveMap (R ⋙ Over.forget x)) := by
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (nerveEquiv.symm x : (nerve C) _⦋0⦌)
  have hPt : nervePoint x = pt := SSet.yonedaEquiv_symm_zero (X := nerve C) (nerveEquiv.symm x)
  let eSlice : simplicialOvercategory pt ≅ nerve (Over x) :=
    (eqToIso (congrArg simplicialOvercategory hPt.symm)) ≪≫ nerveOvercategoryIso C x
  have hSliceProj : eSlice.hom ≫ nerveMap (Over.forget x) =
      simplicialOvercategoryProjection pt := by
    dsimp only [eSlice]
    rw [Iso.trans_hom, Category.assoc, nerveOvercategoryIso_hom_forget C x,
      simplicialOvercategoryProjection_eqToIso hPt.symm]
  let g : nerve C ⟶ simplicialOvercategory pt := nerveMap R ≫ eSlice.inv
  have hadj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection pt) g := by
    have h1 := isQuasicategoryLeftAdjoint_nerveMap adj
    exact h1.of_endpointIso eSlice (Iso.refl _)
      (by simpa using hSliceProj)
      (by simp [g])
  refine ⟨g, hadj, ?_⟩
  have hEq : g ≫ simplicialOvercategoryProjection pt = nerveMap (R ⋙ Over.forget x) := by
    rw [← hSliceProj]
    dsimp only [g]
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  rw [hEq]
  exact .refl _

/-- An ordinary category `C : Type u` `[Category.{u} C]` with a terminal object, binary products
(`Over.forget x ⊣ R x`), and exponentials (`(R x ⋙ Over.forget x) ⊣ E x`) has a Cartesian closed
nerve `IsCartesianClosed (nerve C)`. -/
theorem isCartesianClosed_nerve_of_adjunctions {C : Type u} [Category.{u} C]
    {t : C} (ht : Limits.IsTerminal t)
    (R : ∀ x : C, C ⥤ Over x) (adjR : ∀ x : C, Over.forget x ⊣ R x)
    (E : C → (C ⥤ C)) (adjE : ∀ x : C, R x ⋙ Over.forget x ⊣ E x) :
    IsCartesianClosed (nerve C) := by
  refine ⟨⟨nerveEquiv.symm t, isFinal_nerve_of_isTerminal ht⟩, fun x₀ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x₀
  exact (isExponentiable_iff_of_isProductWithFunctor
    (isProductWithFunctor_nerve_of_adjunction (adjR x))).2
    ⟨nerveMap (E x), isQuasicategoryLeftAdjoint_nerveMap (adjE x)⟩

/-- Canonical cone functor `Join (Over x) (ULift (Fin (0 + 1))) ⥤ C`. -/
private def overJoinConeFunctor {C : Type u} [Category.{u} C] (x : C) :
    Join (Over x) (ULift.{u} (Fin (0 + 1))) ⥤ C :=
  Join.mkFunctor (Over.forget x) ((Functor.const _).obj x)
    { app := fun p ↦ p.1.hom
      naturality := by
        rintro ⟨a, ⟨i⟩⟩ ⟨b, ⟨j⟩⟩ ⟨α, _⟩
        simp }

private theorem nerveJoinIso_inr' (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInr (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

set_option backward.isDefEq.respectTransparency false in
/-- Canonical join-cone morphism
`nerve (Over x) ⟶ simplicialOvercategory (SSet.const (nerveEquiv.symm x))`
defined directly via `nerveJoinIso` and `Join.mkFunctor`. -/
private def nerveOverToSlice {C : Type u} [Category.{u} C] (x : C) :
    nerve (Over x) ⟶
      simplicialOvercategory (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x)) :=
  let jMap : simplicialJoin (nerve (Over x)) (Δ[0] : SSet.{u}) ⟶ nerve C :=
    simplicialJoinBifunctor.map (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso (Over x) (ULift.{u} (Fin (0 + 1)))).inv ≫ nerveMap (overJoinConeFunctor x)
  have hjR : simplicialJoinInr (nerve (Over x)) (Δ[0] : SSet.{u}) ≫ jMap =
      SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x) := by
    dsimp only [jMap]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc _ (nerveJoinIso _ _).inv, nerveJoinIso_inr']
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    apply ComposableArrows.ext₀
    rfl
  (simplicialOvercategoryHomEquiv
    (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x))
    (nerve (Over x))).symm ⟨jMap, hjR⟩

private theorem nerveJoinIso_inv_naturality {A B A' B' : Type u}
    [Category.{u} A] [Category.{u} B] [Category.{u} A'] [Category.{u} B']
    (f : A ⥤ A') (g : B ⥤ B') :
    simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap g) ≫ (nerveJoinIso A' B').inv =
      (nerveJoinIso A B).inv ≫ nerveMap (Join.mapPair f g) := by
  have h := LeanFormalizations.Quasicategories.nerveJoinIso_naturality f g
  apply (cancel_epi (nerveJoinIso A B).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc]
  have h' : (nerveJoinIso A B).hom ≫ simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap g) =
      nerveMap (Join.mapPair f g) ≫ (nerveJoinIso A' B').hom := h.symm
  rw [h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_nerveOverToSlice {C : Type u} [Category.{u} C] (x : C) :
    IsIso (nerveOverToSlice x) := by
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve C :=
    SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x)
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  obtain ⟨⟨n⟩⟩ := d
  rw [isIso_iff_bijective]
  let e1 : (Δ[n] : SSet.{u}) ≅ nerve (ULift.{u} (Fin (n + 1))) := stdSimplex.isoNerve.{u} n
  let e0 : (Δ[0] : SSet.{u}) ≅ nerve (ULift.{u} (Fin (0 + 1))) := stdSimplex.isoNerve.{u} 0
  let eJ : simplicialJoin (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≅
      nerve (Join (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (0 + 1)))) :=
    simplicialJoinBifunctor.mapIso (e1.prod e0) ≪≫ (nerveJoinIso _ _).symm
  have hPtF : e0.hom ≫ nerveMap ((Functor.const (ULift.{u} (Fin (0 + 1)))).obj x) = pt := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change _ = (nerveEquiv.symm x : (nerve C) _⦋0⦌)
    apply ComposableArrows.ext₀
    rfl
  have hRight : ∀ (y : (simplicialOvercategory pt) _⦋n⦌),
      let j := (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm y)).val
      let G := nervePreimage (eJ.inv ≫ j)
      Join.inclRight (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (0 + 1))) ⋙ G =
        (Functor.const (ULift.{u} (Fin (0 + 1)))).obj x := by
    intro y
    dsimp only
    let j := (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm y)).val
    have hjR : simplicialJoinInr (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ j = pt :=
      (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm y)).property
    apply nerveMap_injective
    change nerveMap (Join.inclRight _ _) ≫ nerveMap (nervePreimage (eJ.inv ≫ j)) = _
    rw [nerveMap_nervePreimage, ← nerveJoinIso_inr']
    apply (cancel_epi e0.hom).mp
    rw [hPtF]
    have hInr : e0.hom ≫ simplicialJoinInr (nerve (ULift.{u} (Fin (n + 1))))
          (nerve (ULift.{u} (Fin (0 + 1)))) ≫ (nerveJoinIso _ _).inv ≫ eJ.inv =
        simplicialJoinInr (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      simp only [eJ, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← simplicialJoinInr_naturality (e1.hom) (e0.hom), Category.assoc]
      change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (e1.hom ×ₘ e0.hom) ≫
        simplicialJoinBifunctor.map (e1.inv ×ₘ e0.inv) = _
      rw [← simplicialJoinBifunctor.map_comp]
      have hid : (e1.hom ×ₘ e0.hom) ≫ (e1.inv ×ₘ e0.inv) = 𝟙 _ := by
        ext; simp
      rw [hid, simplicialJoinBifunctor.map_id, Category.comp_id]
    have hInrJ := congrArg (· ≫ j) hInr
    simpa only [Category.assoc, hjR] using hInrJ
  let toOver : ∀ (G : Join (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (0 + 1))) ⥤ C),
      G.obj (Join.right ⟨0⟩) = x → ComposableArrows (Over x) n := fun G hObj ↦
    { obj := fun i ↦ Over.mk (G.map
        (Join.edge (C := ULift.{u} (Fin (n + 1))) (D := ULift.{u} (Fin (0 + 1))) ⟨i⟩ ⟨0⟩) ≫
        eqToHom hObj)
      map := fun {i j} hij ↦ Over.homMk
        (G.map ((Join.inclLeft _ _).map (homOfLE (ULift.up_le.2 (leOfHom hij)))))
        (by
          change G.map ((Join.inclLeft _ _).map (homOfLE (ULift.up_le.2 (leOfHom hij)))) ≫
              G.map (Join.edge (C := ULift.{u} (Fin (n + 1)))
                (D := ULift.{u} (Fin (0 + 1))) ⟨j⟩ ⟨0⟩) ≫ eqToHom hObj =
            G.map (Join.edge (C := ULift.{u} (Fin (n + 1)))
              (D := ULift.{u} (Fin (0 + 1))) ⟨i⟩ ⟨0⟩) ≫ eqToHom hObj
          rw [← Category.assoc, ← G.map_comp]
          congr 2)
      map_id := fun i ↦ by
        ext
        exact G.map_id (Join.left ⟨i⟩)
      map_comp := fun {i j k} f g ↦ by
        ext
        exact G.map_comp
          ((Join.inclLeft _ _).map (homOfLE (ULift.up_le.2 (leOfHom f))))
          ((Join.inclLeft _ _).map (homOfLE (ULift.up_le.2 (leOfHom g)))) }
  let invFn : (simplicialOvercategory pt) _⦋n⦌ → (nerve (Over x)) _⦋n⦌ := fun y ↦
    let j := (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm y)).val
    toOver (nervePreimage (eJ.inv ≫ j)) (CategoryTheory.Functor.congr_obj (hRight y) ⟨0⟩)
  have hJoinEval : ∀ (s : (nerve (Over x)) _⦋n⦌),
      (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u})
        (SSet.yonedaEquiv.symm ((nerveOverToSlice x).app (op ⦋n⦌) s))).val =
        eJ.hom ≫ nerveMap (Join.mapPair ((uliftFinEquiv (Over x) n).symm s)
          (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor x) := by
    intro s
    have hYon : SSet.yonedaEquiv.symm ((nerveOverToSlice x).app (op ⦋n⦌) s) =
        SSet.yonedaEquiv.symm s ≫ nerveOverToSlice x :=
      (SSet.yonedaEquiv_symm_comp s (nerveOverToSlice x)).symm
    rw [hYon, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [nerveOverToSlice]
    rw [Equiv.apply_symm_apply, yonedaEquiv_symm_eq_isoNerve_comp s, ← Category.assoc,
      ← simplicialJoinBifunctor.map_comp]
    have hprod : ((e1.hom ≫ nerveMap ((uliftFinEquiv (Over x) n).symm s)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (nerve (Over x)) ×ₘ e0.hom) =
        (e1.hom ×ₘ e0.hom) ≫
        (nerveMap ((uliftFinEquiv (Over x) n).symm s) ×ₘ nerveMap (𝟭 (ULift.{u} (Fin (0 + 1))))) := by
      ext <;> simp [show nerveMap (𝟭 (ULift.{u} (Fin (0 + 1)))) = 𝟙 _ from rfl]
    rw [hprod, simplicialJoinBifunctor.map_comp, Category.assoc,
      ← Category.assoc _ (nerveJoinIso _ _).inv, nerveJoinIso_inv_naturality, Category.assoc]
    rfl
  refine Function.bijective_iff_has_inverse.2 ⟨invFn, ?_, ?_⟩
  · intro s
    dsimp only [invFn]
    have hG : nervePreimage (eJ.inv ≫
          (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u})
            (SSet.yonedaEquiv.symm ((nerveOverToSlice x).app (op ⦋n⦌) s))).val) =
        Join.mapPair ((uliftFinEquiv (Over x) n).symm s)
          (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor x := by
      apply nerveMap_injective
      rw [nerveMap_nervePreimage, hJoinEval s, Iso.inv_hom_id_assoc]
    let s' : ComposableArrows (Over x) n := s
    have hEqOver : ∀ (G : Join (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (0 + 1))) ⥤ C)
        (hEq : G = Join.mapPair ((uliftFinEquiv (Over x) n).symm s')
          (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor x)
        (hO : G.obj (Join.right ⟨0⟩) = x), toOver G hO = s' := by
      intro G hEq hO
      subst hEq
      have hObj' : ∀ i : Fin (n + 1), (toOver _ hO).obj i = s'.obj i := by
        intro i
        change CategoryTheory.Over.mk ((s'.obj i).hom ≫ 𝟙 x) = s'.obj i
        rw [Category.comp_id]
        cases s'.obj i; rfl
      refine ComposableArrows.ext hObj' (fun i hi ↦ ?_)
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, over_eqToHom_left, over_eqToHom_left]
      simp [toOver, overJoinConeFunctor, uliftFinEquiv]
    exact hEqOver _ hG _
  · intro y
    dsimp only [invFn]
    set j := (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm y)).val
    set G := nervePreimage (eJ.inv ≫ j)
    have hObj : G.obj (Join.right ⟨0⟩) = x := CategoryTheory.Functor.congr_obj (hRight y) ⟨0⟩
    let s' : ComposableArrows (Over x) n := toOver G hObj
    let s : (nerve (Over x)) _⦋n⦌ := s'
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv pt (Δ[n] : SSet.{u})).injective
    apply Subtype.ext
    rw [hJoinEval s]
    have hFEq : Join.mapPair ((uliftFinEquiv (Over x) n).symm s')
          (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor x = G := by
      have ho : ∀ p, (Join.mapPair ((uliftFinEquiv (Over x) n).symm s')
            (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor x).obj p = G.obj p := by
        rintro (⟨i⟩ | ⟨⟨j₀, hj₀⟩⟩)
        · rfl
        · have hj0 : j₀ = 0 := Nat.lt_one_iff.1 hj₀
          subst hj0
          exact hObj.symm
      refine CategoryTheory.Functor.ext ho (fun {p q} φ ↦ ?_)
      induction φ using Join.homInduction with
      | left a b g =>
          rcases a with ⟨i⟩; rcases b with ⟨k⟩
          simp [s', toOver, uliftFinEquiv, overJoinConeFunctor]
          rfl
      | right a b g =>
          rcases a with ⟨⟨i, hi⟩⟩; rcases b with ⟨⟨k, hk⟩⟩
          have hi0 : i = 0 := Nat.lt_one_iff.1 hi
          have hk0 : k = 0 := Nat.lt_one_iff.1 hk
          subst hi0; subst hk0
          have hg : g = 𝟙 _ := Subsingleton.elim _ _
          subst hg
          rw [(Join.inclRight (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (0 + 1)))).map_id,
            CategoryTheory.Functor.map_id, G.map_id]
          simp
      | edge a b =>
          rcases a with ⟨i⟩; rcases b with ⟨⟨k, hk⟩⟩
          have hk0 : k = 0 := Nat.lt_one_iff.1 hk
          subst hk0
          change G.map (Join.edge (C := ULift.{u} (Fin (n + 1)))
              (D := ULift.{u} (Fin (0 + 1))) ⟨i⟩ ⟨0⟩) ≫ eqToHom hObj =
            eqToHom rfl ≫ G.map (Join.edge (C := ULift.{u} (Fin (n + 1)))
              (D := ULift.{u} (Fin (0 + 1))) ⟨i⟩ ⟨0⟩) ≫ eqToHom hObj
          simp
    rw [hFEq, nerveMap_nervePreimage, Iso.hom_inv_id_assoc]

/-- For any morphism `f : x ⟶ y` in an ordinary category `C : Type u` `[Category.{u} C]`,
the slice pullback correspondence along `nerve.edgeMk f` has associated left functor
`nerveMap (Over.map f)` under the canonical slice isomorphisms `nerveOverToSlice`. -/
private theorem isAssociatedLeft_slicePullback_nerve {C : Type u} [Category.{u} C]
    {x y : C} (f : x ⟶ y) :
    let e : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
    ∃ (he0 : edgeEndpointPoint e 0 =
        SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x))
      (he1 : edgeEndpointPoint e 1 =
        SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt y)),
      let a : nerve (Over x) ⟶ simplicialOvercategory (edgeEndpointPoint e 0) :=
        nerveOverToSlice x ≫ (eqToIso (congrArg simplicialOvercategory he0.symm)).hom
      let b : nerve (Over y) ⟶ simplicialOvercategory (edgeEndpointPoint e 1) :=
        nerveOverToSlice y ≫ (eqToIso (congrArg simplicialOvercategory he1.symm)).hom
      ∃ (_ : IsIso a) (_ : IsIso b),
        ((slicePullbackCorrespondence e).rechart a b
          (categoricalEquivalences.of_isIso a) (categoricalEquivalences.of_isIso b)).IsAssociatedLeft
            (nerveMap (Over.map f)) := by
  let e : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  let edgeF : ULift.{u} (Fin (1 + 1)) ⥤ C :=
    { obj := fun i ↦ match i.down with
        | ⟨0, _⟩ => x
        | ⟨1, _⟩ => y
      map := fun {i j} h ↦
        match i, j, h with
        | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 x
        | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => f
        | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => absurd (leOfHom h) (Nat.not_succ_le_zero 0)
        | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 y
      map_id := fun i ↦
        match i with
        | ⟨⟨0, _⟩⟩ => rfl
        | ⟨⟨1, _⟩⟩ => rfl
      map_comp := fun {i j k} h₁ h₂ ↦
        match i, j, k, h₁, h₂ with
        | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => (Category.id_comp _).symm
        | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => (Category.id_comp _).symm
        | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => (Category.comp_id _).symm
        | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => (Category.id_comp _).symm
        | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, h₂ => absurd (leOfHom h₂) (Nat.not_succ_le_zero 0)
        | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, h₁, _ => absurd (leOfHom h₁) (Nat.not_succ_le_zero 0)
        | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, h₂ => absurd (leOfHom h₂) (Nat.not_succ_le_zero 0) }
  let coneF : Join (Over x) (ULift.{u} (Fin (1 + 1))) ⥤ C :=
    Join.mkFunctor (Over.forget x) edgeF
      { app := fun p ↦ match p with
          | (a, ⟨⟨0, _⟩⟩) => a.hom
          | (a, ⟨⟨1, _⟩⟩) => a.hom ≫ f
        naturality := fun {p q} φ ↦
          match p, q, φ with
          | (_, ⟨⟨0, _⟩⟩), (_, ⟨⟨0, _⟩⟩), (_, _) => by simp [edgeF]
          | (_, ⟨⟨0, _⟩⟩), (_, ⟨⟨1, _⟩⟩), (_, _) => by simp [edgeF]
          | (_, ⟨⟨1, _⟩⟩), (_, ⟨⟨0, _⟩⟩), (_, hij) => absurd (leOfHom hij) (Nat.not_succ_le_zero 0)
          | (_, ⟨⟨1, _⟩⟩), (_, ⟨⟨1, _⟩⟩), (α, _) => by
              change α.left ≫ _ ≫ f = (_ ≫ f) ≫ 𝟙 y
              rw [Category.comp_id, ← Category.assoc, CategoryTheory.Over.w α] }
  have hEdgeMap : (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap edgeF = e := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
    change i < 1 at hi
    have hi0 : i = 0 := Nat.lt_one_iff.1 hi
    subst hi0
    change f = 𝟙 x ≫ f ≫ 𝟙 y
    simp
  let joinMap : simplicialJoin (nerve (Over x)) (Δ[1] : SSet.{u}) ⟶ nerve C :=
    simplicialJoinBifunctor.map (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
      (nerveJoinIso (Over x) (ULift.{u} (Fin (1 + 1)))).inv ≫ nerveMap coneF
  have hJoinR : simplicialJoinInr (nerve (Over x)) (Δ[1] : SSet.{u}) ≫ joinMap = e := by
    dsimp only [joinMap]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc _ (nerveJoinIso _ _).inv, nerveJoinIso_inr']
    change (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap (Join.inclRight _ _ ⋙ coneF) = e
    exact hEdgeMap
  let k : nerve (Over x) ⟶ simplicialOvercategory e :=
    (simplicialOvercategoryHomEquiv e (nerve (Over x))).symm ⟨joinMap, hJoinR⟩
  have he0 : edgeEndpointPoint e 0 =
      SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt x) := by
    apply SSet.yonedaEquiv.injective
    rw [edgeEndpointPoint_zero, SSet.yonedaEquiv_const]
    exact congrArg SSet.yonedaEquiv (nerve.edgeMk f).δ_one_yonedaEquiv_symm
  have he1 : edgeEndpointPoint e 1 =
      SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C) (nervePt y) := by
    apply SSet.yonedaEquiv.injective
    rw [edgeEndpointPoint_one, SSet.yonedaEquiv_const]
    exact congrArg SSet.yonedaEquiv (nerve.edgeMk f).δ_zero_yonedaEquiv_symm
  let a : nerve (Over x) ⟶ simplicialOvercategory (edgeEndpointPoint e 0) :=
    nerveOverToSlice x ≫ (eqToIso (congrArg simplicialOvercategory he0.symm)).hom
  let b : nerve (Over y) ⟶ simplicialOvercategory (edgeEndpointPoint e 1) :=
    nerveOverToSlice y ≫ (eqToIso (congrArg simplicialOvercategory he1.symm)).hom
  have : IsIso (nerveOverToSlice x) := isIso_nerveOverToSlice x
  have : IsIso (nerveOverToSlice y) := isIso_nerveOverToSlice y
  have haIso : IsIso a := inferInstance
  have hbIso : IsIso b := inferInstance
  have ha : categoricalEquivalences a := categoricalEquivalences.of_isIso a
  have hb : categoricalEquivalences b := categoricalEquivalences.of_isIso b
  let incl0 : ULift.{u} (Fin (0 + 1)) ⥤ ULift.{u} (Fin (1 + 1)) :=
    (Functor.const _).obj ⟨(0 : Fin (1 + 1))⟩
  let incl1 : ULift.{u} (Fin (0 + 1)) ⥤ ULift.{u} (Fin (1 + 1)) :=
    (Functor.const _).obj ⟨(1 : Fin (1 + 1))⟩
  have hδ0 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.isoNerve.{u} 1).hom =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap incl0 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    apply ComposableArrows.ext₀; rfl
  have hδ1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.isoNerve.{u} 1).hom =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap incl1 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    apply ComposableArrows.ext₀; rfl
  have hEqSrc : k ≫ overEdgeToSource e = a := by
    apply (simplicialOvercategoryHomEquiv (edgeEndpointPoint e 0) (nerve (Over x))).injective
    apply Subtype.ext
    rw [overEdgeToSource, simplicialOvercategoryHomEquiv_restrict]
    dsimp only [k, a]
    rw [Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_eqToIso he0.symm]
    dsimp only [joinMap, nerveOverToSlice]
    rw [Equiv.apply_symm_apply]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    have hprod : (𝟙 (nerve (Over x)) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 1).hom) =
        (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
        (nerveMap (𝟭 (Over x)) ×ₘ nerveMap incl0) := by
      ext <;> simp [hδ0, show nerveMap (𝟭 (Over x)) = 𝟙 (nerve (Over x)) from rfl]
    rw [hprod, simplicialJoinBifunctor.map_comp, Category.assoc,
      ← Category.assoc _ (nerveJoinIso _ _).inv, nerveJoinIso_inv_naturality, Category.assoc]
    congr 2
    change nerveMap (Join.mapPair (𝟭 (Over x)) incl0 ⋙ coneF) =
      nerveMap (overJoinConeFunctor x)
    congr 1
    refine CategoryTheory.Functor.ext (fun p ↦ by cases p <;> rfl) (fun {p q} φ ↦ ?_)
    induction φ using Join.homInduction with
    | left _ _ g => change g.left = 𝟙 _ ≫ g.left ≫ 𝟙 _; simp
    | right _ _ _ => change 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x; simp
    | edge c _ => change c.hom = 𝟙 _ ≫ c.hom ≫ 𝟙 _; simp
  have hEqTgt : k ≫ overEdgeToTarget e = nerveMap (Over.map f) ≫ b := by
    apply (simplicialOvercategoryHomEquiv (edgeEndpointPoint e 1) (nerve (Over x))).injective
    apply Subtype.ext
    rw [overEdgeToTarget, simplicialOvercategoryHomEquiv_restrict,
      simplicialOvercategoryHomEquiv_naturality]
    dsimp only [k, b]
    rw [Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_eqToIso he1.symm]
    dsimp only [joinMap, nerveOverToSlice]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      ← Category.assoc (simplicialJoinBifunctor.map (nerveMap (Over.map f) ×ₘ 𝟙 _)),
      ← simplicialJoinBifunctor.map_comp]
    have hprod : (𝟙 (nerve (Over x)) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 1).hom) =
        (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
        (nerveMap (𝟭 (Over x)) ×ₘ nerveMap incl1) := by
      ext <;> simp [hδ1, show nerveMap (𝟭 (Over x)) = 𝟙 (nerve (Over x)) from rfl]
    have hprod2 : (nerveMap (Over.map f) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (𝟙 (nerve (Over y)) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) =
        (𝟙 (nerve (Over x)) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
        (nerveMap (Over.map f) ×ₘ nerveMap (𝟭 (ULift.{u} (Fin (0 + 1))))) := by
      ext <;> simp [show nerveMap (𝟭 (ULift.{u} (Fin (0 + 1)))) = 𝟙 _ from rfl]
    rw [hprod, hprod2, simplicialJoinBifunctor.map_comp, simplicialJoinBifunctor.map_comp,
      Category.assoc, Category.assoc,
      ← Category.assoc _ (nerveJoinIso _ _).inv, nerveJoinIso_inv_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (nerveMap (Over.map f) ×ₘ _)),
      nerveJoinIso_inv_naturality, Category.assoc]
    congr 2
    change nerveMap (Join.mapPair (𝟭 (Over x)) incl1 ⋙ coneF) =
      nerveMap (Join.mapPair (Over.map f) (𝟭 (ULift.{u} (Fin (0 + 1)))) ⋙ overJoinConeFunctor y)
    congr 1
    refine CategoryTheory.Functor.ext (fun p ↦ by cases p <;> rfl) (fun {p q} φ ↦ ?_)
    induction φ using Join.homInduction with
    | left _ _ g => change g.left = 𝟙 _ ≫ g.left ≫ 𝟙 _; simp
    | right _ _ _ => change 𝟙 y = 𝟙 y ≫ 𝟙 y ≫ 𝟙 y; simp
    | edge c _ => change c.hom ≫ f = 𝟙 _ ≫ (c.hom ≫ f) ≫ 𝟙 _; simp
  exact ⟨he0, he1, haIso, hbIso,
    isAssociatedLeft_rechart_of_overEdge e k a b ha hb (nerveMap (Over.map f)) hEqSrc hEqTgt⟩

/-- If `IsLocallyCartesianClosed (nerve C)` holds for an ordinary category `C : Type u`
`[Category.{u} C]`, then for any morphism `f : x ⟶ y` in `C` with an ordinary pullback functor
`Over.map f ⊣ P`, the pullback functor `P : Over y ⥤ Over x` admits an ordinary right adjoint in
`Cat`. -/
theorem exists_ordinary_rightAdjoint_overPullback_of_isLocallyCartesianClosed
    {C : Type u} [Category.{u} C] (hLCC : IsLocallyCartesianClosed (nerve C))
    {x y : C} (f : x ⟶ y) {P : Over y ⥤ Over x} (adjP : Over.map f ⊣ P) :
    ∃ Q : Over x ⥤ Over y, Nonempty (P ⊣ Q) := by
  let e : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  obtain ⟨he0, he1, haIso, hbIso, hAssocL⟩ := isAssociatedLeft_slicePullback_nerve f
  let a : nerve (Over x) ⟶ simplicialOvercategory (edgeEndpointPoint e 0) :=
    nerveOverToSlice x ≫ (eqToIso (congrArg simplicialOvercategory he0.symm)).hom
  let b : nerve (Over y) ⟶ simplicialOvercategory (edgeEndpointPoint e 1) :=
    nerveOverToSlice y ≫ (eqToIso (congrArg simplicialOvercategory he1.symm)).hom
  have : IsIso a := haIso
  have : IsIso b := hbIso
  have ha : categoricalEquivalences a := categoricalEquivalences.of_isIso a
  have hb : categoricalEquivalences b := categoricalEquivalences.of_isIso b
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hLCC.1 e
  have hMate : AreHomotopic (nerveMap P ≫ a) (b ≫ g) :=
    (slicePullbackCorrespondence e).areHomotopic_rechart_mate
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hLCC.1)
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCocartesianFibration_arrowEndpoint_one (nerve C)))
      ha hb hg hAssocL (isQuasicategoryLeftAdjoint_nerveMap adjP)
  have hHomP : AreHomotopic (nerveMap P) (b ≫ g ≫ inv a) := by
    have h1 := hMate.comp_right (inv a)
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.assoc] at h1
    exact h1
  obtain ⟨gR, hAdjG⟩ := (isLocallyCartesianClosed_iff_slicePullback.1 hLCC).2 e g hg
  have hAdjBGA : IsQuasicategoryLeftAdjoint (b ≫ g ≫ inv a) (a ≫ gR ≫ inv b) :=
    hAdjG.of_endpointIso (asIso b) (asIso a) (by simp) (by simp)
  have hAdjPR : IsQuasicategoryLeftAdjoint (nerveMap P) (a ≫ gR ≫ inv b) :=
    hAdjBGA.of_areHomotopic_left hHomP.symm
  obtain ⟨adjHo⟩ := hAdjPR.nonempty_adjunction
  let eX : (nerve (Over x)).HomotopyCategory ≌ Over x :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Over x)))
  let eY : (nerve (Over y)).HomotopyCategory ≌ Over y :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Over y)))
  have hNatEq : mapHomotopyCategory (nerveMap P) ⋙ eX.functor = eY.functor ⋙ P := by
    have hn := nerveFunctorCompHoFunctorIso.hom.naturality
      (Cat.Hom.ofFunctor (C := Cat.of (Over y)) (D := Cat.of (Over x)) P)
    exact congrArg Cat.Hom.toFunctor hn
  have hNatP : (eY.inverse ⋙ mapHomotopyCategory (nerveMap P)) ⋙ eX.functor ≅ P :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eY.inverse (eqToIso hNatEq) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eY.counitIso P ≪≫
      Functor.leftUnitor P
  let adjComp := (eY.symm.toAdjunction.comp adjHo).comp eX.toAdjunction
  exact ⟨_, ⟨adjComp.ofNatIsoLeft hNatP⟩⟩

/-- If an ordinary category `C : Type u` `[Category.{u} C]` has fibered `Arrow.rightFunc` and for
every morphism `f : x ⟶ y`, `Over.map f ⊣ P f ⊣ Q f`, then `nerve C` is locally Cartesian closed. -/
theorem isLocallyCartesianClosed_nerve_of_adjunctions {C : Type u} [Category.{u} C]
    [(Arrow.rightFunc : Arrow C ⥤ C).IsFibered]
    (P : ∀ {x y : C}, (x ⟶ y) → (Over y ⥤ Over x))
    (adjP : ∀ {x y : C} (f : x ⟶ y), Over.map f ⊣ P f)
    (Q : ∀ {x y : C}, (x ⟶ y) → (Over x ⥤ Over y))
    (adjQ : ∀ {x y : C} (f : x ⟶ y), P f ⊣ Q f) :
    IsLocallyCartesianClosed (nerve C) := by
  have hPull : IsCartesianFibration (arrowEndpoint (nerve C) 1) :=
    isCartesianFibration_arrowTarget_nerve_of_isFibered C
  rw [isLocallyCartesianClosed_iff_slicePullback]
  refine ⟨hPull, fun e g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective ((nerve C).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective ((nerve C).δ (0 : Fin 2) (SSet.yonedaEquiv e))
  let fEdge' : (nerve C).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
    Edge.mk (SSet.yonedaEquiv e) hx.symm hy.symm
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective fEdge'
  have heEq : e = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hf]
    rfl
  subst heEq
  obtain ⟨he0, he1, haIso, hbIso, hAssocL⟩ := isAssociatedLeft_slicePullback_nerve f
  let a : nerve (Over x) ⟶ simplicialOvercategory (edgeEndpointPoint
      (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) 0) :=
    nerveOverToSlice x ≫ (eqToIso (congrArg simplicialOvercategory he0.symm)).hom
  let b : nerve (Over y) ⟶ simplicialOvercategory (edgeEndpointPoint
      (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) 1) :=
    nerveOverToSlice y ≫ (eqToIso (congrArg simplicialOvercategory he1.symm)).hom
  have : IsIso a := haIso
  have : IsIso b := hbIso
  have ha : categoricalEquivalences a := categoricalEquivalences.of_isIso a
  have hb : categoricalEquivalences b := categoricalEquivalences.of_isIso b
  have hMate : AreHomotopic (nerveMap (P f) ≫ a) (b ≫ g) :=
    (slicePullbackCorrespondence _).areHomotopic_rechart_mate
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hPull)
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCocartesianFibration_arrowEndpoint_one (nerve C)))
      ha hb hg hAssocL (isQuasicategoryLeftAdjoint_nerveMap (adjP f))
  have hHomP : AreHomotopic (nerveMap (P f)) (b ≫ g ≫ inv a) := by
    have h1 := hMate.comp_right (inv a)
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.assoc] at h1
    exact h1
  have hAdjBGA : IsQuasicategoryLeftAdjoint (b ≫ g ≫ inv a) (nerveMap (Q f)) :=
    (isQuasicategoryLeftAdjoint_nerveMap (adjQ f)).of_areHomotopic_left hHomP
  refine ⟨inv a ≫ nerveMap (Q f) ≫ b, ?_⟩
  exact hAdjBGA.of_endpointIso (asIso b).symm (asIso a).symm
    (by
      change inv b ≫ b ≫ g ≫ inv a = g ≫ inv a
      rw [IsIso.inv_hom_id_assoc])
    (by
      change inv a ≫ nerveMap (Q f) = inv a ≫ (nerveMap (Q f) ≫ b) ≫ inv b
      rw [Category.assoc (nerveMap (Q f)), IsIso.hom_inv_id, Category.comp_id])

end OrdinaryCategoryBridge

section CompleteLatticeBridge

variable {U : Type u} [CompleteLattice U]

/-- For a complete lattice `U`, `Arrow.rightFunc : Arrow U ⥤ U` is a Grothendieck fibration. -/
private theorem isFibered_arrowRightFunc_completeLattice (U : Type u) [CompleteLattice U] :
    (Arrow.rightFunc : Arrow U ⥤ U).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f ↦ ?_
  let b : Arrow U := Arrow.mk (homOfLE (inf_le_right : a.left ⊓ R ≤ R))
  let φ : b ⟶ a := Arrow.homMk (homOfLE inf_le_left) f (Subsingleton.elim _ _)
  refine ⟨b, φ,
    { toIsHomLift := IsHomLift.of_fac Arrow.rightFunc f φ rfl rfl (Subsingleton.elim _ _)
      universal_property' := fun {c} g τ _ ↦ ?_ }⟩
  have hLeLeft : c.left ≤ a.left := leOfHom τ.left
  have hLeR : c.left ≤ R := (leOfHom c.hom).trans (leOfHom g)
  let χ : c ⟶ b := Arrow.homMk (homOfLE (le_inf hLeLeft hLeR)) g (Subsingleton.elim _ _)
  refine ⟨χ, ⟨IsHomLift.of_fac Arrow.rightFunc g χ rfl rfl (Subsingleton.elim _ _),
    by ext <;> exact Subsingleton.elim _ _⟩, fun ψ _ ↦ by ext <;> exact Subsingleton.elim _ _⟩

/-- Every complete lattice `U` has a nerve admitting pullbacks. -/
theorem isCartesianFibration_arrowTarget_nerve_completeLattice (U : Type u) [CompleteLattice U] :
    IsCartesianFibration (arrowEndpoint (nerve U) 1) := by
  have : (Arrow.rightFunc : Arrow U ⥤ U).IsFibered :=
    isFibered_arrowRightFunc_completeLattice U
  exact isCartesianFibration_arrowTarget_nerve_of_isFibered U

/-- The top element of a complete lattice `U` is final in `nerve U`. -/
theorem isFinal_top_nerve_completeLattice (U : Type u) [CompleteLattice U] :
    IsFinal (nerve U) (nerveEquiv.symm (⊤ : U)) :=
  isFinal_nerve_of_isTerminal
    (Limits.IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _))

/-- Heyting implication `a ⇨ b = ⋁ { c | c ⊓ a ≤ b }` in a complete lattice satisfying the
infinite distributive law. -/
private def localeHimp (a b : U) : U := sSup (Set.ofPred fun c : U ↦ c ⊓ a ≤ b)

private theorem le_localeHimp_iff (hDist : ∀ (s : Set U) (a : U), sSup ((· ⊓ a) '' s) = sSup s ⊓ a)
    (c a b : U) : c ≤ localeHimp a b ↔ c ⊓ a ≤ b := by
  constructor
  · intro hc
    calc
      c ⊓ a ≤ sSup (Set.ofPred fun d : U ↦ d ⊓ a ≤ b) ⊓ a := inf_le_inf_right a hc
      _ = sSup ((· ⊓ a) '' (Set.ofPred fun d : U ↦ d ⊓ a ≤ b)) := (hDist _ a).symm
      _ ≤ b := sSup_le (by rintro _ ⟨d, hd, rfl⟩; exact hd)
  · intro hca
    exact le_sSup hca

private theorem isLocallyCartesianClosed_nerve_of_isLocale (hLoc : IsLocale U) :
    IsLocallyCartesianClosed (nerve U) := by
  have hDist : ∀ (s : Set U) (a : U), sSup ((· ⊓ a) '' s) = sSup s ⊓ a :=
    isLocale_iff_sSup_inf_eq.1 hLoc
  have : (Arrow.rightFunc : Arrow U ⥤ U).IsFibered :=
    isFibered_arrowRightFunc_completeLattice U
  let P : ∀ {x y : U}, (x ⟶ y) → (Over y ⥤ Over x) := fun {x y} _ ↦
    { obj := fun a ↦ Over.mk (homOfLE (inf_le_right : a.left ⊓ x ≤ x))
      map := fun α ↦ Over.homMk (homOfLE (inf_le_inf_right x (leOfHom α.left)))
        (Subsingleton.elim _ _) }
  let Q : ∀ {x y : U}, (x ⟶ y) → (Over x ⥤ Over y) := fun {x y} _ ↦
    { obj := fun b ↦ Over.mk (homOfLE (inf_le_right : localeHimp x b.left ⊓ y ≤ y))
      map := fun {b₁ b₂} β ↦ Over.homMk
        (homOfLE (inf_le_inf_right y
          ((le_localeHimp_iff hDist _ x b₂.left).2
            (((le_localeHimp_iff hDist _ x b₁.left).1 le_rfl).trans (leOfHom β.left)))))
        (Subsingleton.elim _ _) }
  exact isLocallyCartesianClosed_nerve_of_adjunctions P
    (fun {x y} _ ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun a b ↦
          { toFun := fun α ↦ Over.homMk (homOfLE (le_inf (leOfHom α.left) (leOfHom a.hom)))
              (Subsingleton.elim _ _)
            invFun := fun β ↦ Over.homMk (homOfLE ((leOfHom β.left).trans inf_le_left))
              (Subsingleton.elim _ _)
            left_inv := fun _ ↦ by ext; exact Subsingleton.elim _ _
            right_inv := fun _ ↦ by ext; exact Subsingleton.elim _ _ } })
    Q
    (fun {x y} _ ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun a b ↦
          { toFun := fun α ↦ Over.homMk
              (homOfLE (le_inf ((le_localeHimp_iff hDist a.left x b.left).2 (leOfHom α.left))
                (leOfHom a.hom)))
              (Subsingleton.elim _ _)
            invFun := fun β ↦ Over.homMk
              (homOfLE ((le_localeHimp_iff hDist a.left x b.left).1
                ((leOfHom β.left).trans inf_le_left)))
              (Subsingleton.elim _ _)
            left_inv := fun _ ↦ by ext; exact Subsingleton.elim _ _
            right_inv := fun _ ↦ by ext; exact Subsingleton.elim _ _ } })

/-- **Complete-lattice characterization of Cartesian closedness.**
For a `CompleteLattice U`, `nerve U` is Cartesian closed if and only if `U` is a locale
(i.e. binary meets distribute over arbitrary joins). -/
theorem isCartesianClosed_nerve_iff_isLocale {U : Type u} [CompleteLattice U] :
    IsCartesianClosed (nerve U) ↔ IsLocale U := by
  constructor
  · intro hCC
    rw [isLocale_iff_sSup_inf_eq]
    intro s x
    let R : U ⥤ Over x :=
      { obj := fun u ↦ Over.mk (homOfLE (inf_le_right : u ⊓ x ≤ x))
        map := fun f ↦ Over.homMk (homOfLE (inf_le_inf_right x (leOfHom f)))
          (Subsingleton.elim _ _) }
    have adjR : Over.forget x ⊣ R :=
      Adjunction.mkOfHomEquiv
        { homEquiv := fun a u ↦
            { toFun := fun f ↦ Over.homMk (homOfLE (le_inf (leOfHom f) (leOfHom a.hom)))
                (Subsingleton.elim _ _)
              invFun := fun g ↦ homOfLE ((leOfHom g.left).trans inf_le_left)
              left_inv := fun _ ↦ Subsingleton.elim _ _
              right_inv := fun _ ↦ by ext; exact Subsingleton.elim _ _ } }
    have hProd : IsProductWithFunctor (X := nerve U) (nerveEquiv.symm x)
        (nerveMap (R ⋙ Over.forget x)) :=
      isProductWithFunctor_nerve_of_adjunction adjR
    obtain ⟨E, hAdjE⟩ := (isExponentiable_iff_of_isProductWithFunctor hProd).1
      (hCC.2 (nerveEquiv.symm x))
    let K : SSet.{u} := ∐ fun (_ : s) ↦ (Δ[0] : SSet.{u})
    let p : K ⟶ nerve U := Limits.Sigma.desc fun u ↦ SSet.const (ComposableArrows.mk₀ u.1)
    obtain ⟨q, hq, hCol⟩ := (hasSmallColimits_nerve_iff (U := U)).2
      (fun t ↦ ⟨sSup t, isLUB_sSup t⟩) K p
    have hColX : IsColimitDiagram (q ≫ nerveMap (R ⋙ Over.forget x)) :=
      IsQuasicategoryLeftAdjoint.isColimitDiagram_comp hAdjE q hCol
    rw [isColimitDiagram_nerve_iff] at hCol hColX
    have hRngS : Set.range (posetNerveEval p) = s := by
      ext u
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨⟨v⟩, z, hz⟩ := Limits.Types.jointly_surjective_of_isColimit
          (Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
            (Limits.coproductIsCoproduct (fun (_ : s) ↦ (Δ[0] : SSet.{u})))) k
        have hEq : posetNerveEval p k = v.1 := by
          rw [← hz]
          change nerveEquiv ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) v ≫ p).app
            (op ⦋0⦌) z) = v.1
          rw [Limits.Sigma.ι_comp_desc]; rfl
        rw [hEq]; exact v.2
      · intro hu
        refine ⟨(Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨u, hu⟩).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0), ?_⟩
        change nerveEquiv ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨u, hu⟩ ≫ p).app
          (op ⦋0⦌) _) = u
        rw [Limits.Sigma.ι_comp_desc]; rfl
    have hApexEq : rightConeApex q = sSup s := by
      apply le_antisymm
      · exact hCol.2 (by rintro _ ⟨k, rfl⟩; rw [hq]; exact le_sSup (hRngS ▸ ⟨k, rfl⟩))
      · refine sSup_le fun u hu ↦ ?_
        rw [← hRngS] at hu
        obtain ⟨k, rfl⟩ := hu
        exact hCol.1 ⟨k, by rw [hq]⟩
    have hApexX : rightConeApex (q ≫ nerveMap (R ⋙ Over.forget x)) = sSup s ⊓ x := by
      change rightConeApex q ⊓ x = _
      rw [hApexEq]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← hApexX]
      rw [← hRngS] at hu
      obtain ⟨k, rfl⟩ := hu
      exact hColX.1 ⟨k, by rw [← Category.assoc, hq]; rfl⟩
    · rw [← hApexX]
      exact hColX.2 (by
        rintro _ ⟨k, rfl⟩
        change posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q) k ⊓ x ≤ _
        rw [hq]
        exact le_sSup ⟨posetNerveEval p k, hRngS ▸ ⟨k, rfl⟩, rfl⟩)
  · intro hLoc
    exact (isLocallyCartesianClosed_nerve_of_isLocale hLoc).isCartesianClosed
      ⟨nerveEquiv.symm ⊤, isFinal_top_nerve_completeLattice U⟩

/-- **Complete-lattice characterization of local Cartesian closedness.**
For a `CompleteLattice U`, `nerve U` is locally Cartesian closed if and only if `U` is a locale. -/
theorem isLocallyCartesianClosed_nerve_iff_isLocale {U : Type u} [CompleteLattice U] :
    IsLocallyCartesianClosed (nerve U) ↔ IsLocale U :=
  ⟨fun hLCC ↦ isCartesianClosed_nerve_iff_isLocale.1
      (hLCC.isCartesianClosed ⟨nerveEquiv.symm ⊤, isFinal_top_nerve_completeLattice U⟩),
   isLocallyCartesianClosed_nerve_of_isLocale⟩

end CompleteLatticeBridge

end

end HigherToposTheory.ElementaryToposCartesianClosed
