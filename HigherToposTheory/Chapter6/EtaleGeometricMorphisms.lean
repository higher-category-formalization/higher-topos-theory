module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SlicePullbackSquares

import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.SliceAdjunction
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LeftExactLocalizations.ExactCospanPullback
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.PullbackSquareFibres
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Recognition of étale geometric morphisms

[HTT Proposition 6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640)
(April 9, 2017, printed pp. 622–623, PDF pp. 640–641) characterizes étale geometric
morphisms of ∞-topoi: a geometric morphism `f : GeometricMorphism X Y` (with pushforward
`f.pushforward : X ⟶ Y` and inverse image `f.inverseImage : Y ⟶ X`) is étale if and only if
1. `f.inverseImage` admits a left adjoint `fLower : X ⟶ Y`,
2. `fLower` is conservative, and
3. the push-pull formula holds: for every morphism `u : A ⟶ B` in `Y` and every pullback square
   `s : Δ[1] ⊗ Δ[1] ⟶ X` in `X` with bottom edge `u ≫ f.inverseImage`, pasting `s ≫ fLower`
   with the counit naturality square of `fLower ⊣ f.inverseImage` along `u` produces a pullback
   square in `Y`.

The definition of étale geometric morphisms follows
[HTT §6.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635) (printed p. 617).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Conservative functors, counit transformations, and adjunction equivalences -/

/-- A functor `f : X ⟶ Y` of simplicial sets is **conservative** (HTT Proposition 6.3.5.11(2))
if every edge `α` of `X` whose image under `f` is an equivalence in `Y` is already an equivalence
in `X`. -/
@[expose]
def IsConservative {X Y : SSet.{w}} (f : X ⟶ Y) : Prop :=
  ∀ ⦃a b : X _⦋0⦌⦄ (α : SSet.Edge a b),
    IsIso (homMk (α.map f)) → IsIso (homMk α)

/-- Conservative functors are closed under composition. -/
theorem IsConservative.comp {X Y Z : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsConservative f) (hg : IsConservative g) : IsConservative (f ≫ g) := by
  intro a b α hα
  apply hf α
  apply hg (α.map f)
  have heq : (α.map f).map g = α.map (f ≫ g) := Edge.ext rfl
  rwa [heq]

/-- Every right fibration between quasicategories is conservative. -/
theorem isConservative_of_isRightFibration {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : IsRightFibration p) : IsConservative p :=
  fun _ _ α hα ↦ isIso_homMk_of_isRightFibration p hp α hα

/-- Conservativity is invariant under homotopy of functors. -/
theorem IsConservative.of_areHomotopic {X Y : SSet.{w}} [Y.Quasicategory] {f g : X ⟶ Y}
    (hf : IsConservative f) (h : AreHomotopic f g) : IsConservative g := by
  obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
  intro a b α hα
  apply hf α
  have hsq : (mapHomotopyCategory f).map (homMk α) ≫ e.hom.app (HomotopyCategory.mk b) =
      e.hom.app (HomotopyCategory.mk a) ≫ (mapHomotopyCategory g).map (homMk α) :=
    e.hom.naturality (homMk α)
  have : IsIso ((mapHomotopyCategory g).map (homMk α)) := hα
  have : IsIso ((mapHomotopyCategory f).map (homMk α) ≫ e.hom.app (HomotopyCategory.mk b)) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right ((mapHomotopyCategory f).map (homMk α))
    (e.hom.app (HomotopyCategory.mk b))

/-- Every categorical equivalence between quasicategories is conservative. -/
theorem isConservative_of_categoricalEquivalences {X Y : SSet.{w}} [X.Quasicategory]
    [Y.Quasicategory] {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) : IsConservative e := by
  obtain ⟨eInv, h₁, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have h1 : AreHomotopic (𝟙 X) (e ≫ eInv) :=
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁).symm
  have hId : IsConservative (𝟙 X) := fun _ _ α hα ↦ by
    have : α.map (𝟙 X) = α := Edge.ext rfl
    rwa [this] at hα
  have hComp : IsConservative (e ≫ eInv) := hId.of_areHomotopic h1
  intro a b α hα
  apply hComp α
  have heq : (α.map e).map eInv = α.map (e ≫ eInv) := Edge.ext rfl
  rw [← heq]
  have : IsIso (homMk (α.map e)) := hα
  exact Functor.map_isIso (mapHomotopyCategory eInv) (homMk (α.map e))

/-- A counit transformation for an adjunction `fLower ⊣ fUpper` is a simplicial homotopy
`fUpper ≫ fLower ⟶ 𝟙 Y`. -/
abbrev AdjunctionCounitTransformation {X Y : SSet.{w}} (fLower : X ⟶ Y) (fUpper : Y ⟶ X) :=
  SSet.Homotopy (fUpper ≫ fLower) (𝟙 Y)

namespace AdjunctionCounitTransformation

variable {X Y : SSet.{w}} {fLower : X ⟶ Y} {fUpper : Y ⟶ X}

/-- The component of a counit transformation at a vertex `y` of `Y`. -/
def component (ε : AdjunctionCounitTransformation fLower fUpper) (y : Y _⦋0⦌) :
    SSet.Edge ((fUpper ≫ fLower).app (op ⦋0⦌) y) y :=
  Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y

/-- The component of a counit transformation is obtained by evaluating its homotopy cylinder at `y`. -/
theorem component_yoneda (ε : AdjunctionCounitTransformation fLower fUpper) (y : Y _⦋0⦌) :
    SSet.yonedaEquiv.symm (ε.component y).edge = IntervalCorrespondence.intervalEdge y ≫ ε.h :=
  simplicialHomotopy_component_yoneda ε y

/-- The opposite of a counit transformation `fUpper ≫ fLower ⟶ 𝟙 Y` is a unit transformation
`𝟙 Yᵒᵖ ⟶ fUpperᵒᵖ ≫ fLowerᵒᵖ`. -/
def toOpUnit (ε : AdjunctionCounitTransformation fLower fUpper) :
    AdjunctionUnitTransformation (SSet.opFunctor.map fUpper) (SSet.opFunctor.map fLower) where
  h := (Y.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
      (Functor.Monoidal.μIso SSet.opFunctor Y (Δ[1] : SSet.{w})).inv ≫ SSet.opFunctor.map ε.h
  h₀ := by
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.opObjEquiv.symm
      ((SSet.ι₁ ≫ ε.h).app (op ⦋n⦌) (SSet.opObjEquiv x)) = x
    rw [ε.h₁]
    exact Equiv.symm_apply_apply _ _
  h₁ := by
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.opObjEquiv.symm
      ((SSet.ι₀ ≫ ε.h).app (op ⦋n⦌) (SSet.opObjEquiv x)) =
      (SSet.opFunctor.map fUpper ≫ SSet.opFunctor.map fLower).app (op ⦋n⦌) x
    rw [ε.h₀]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := Y.op)).isInitialObj
    (tensorRight (Δ[1] : SSet.{w}))).hom_ext _ _

/-- A counit transformation is a **counit** of `fLower ⊣ fUpper` when its opposite is a unit of
`fUpperᵒᵖ ⊣ fLowerᵒᵖ`. -/
@[expose]
def IsCounit [Y.Quasicategory] (ε : AdjunctionCounitTransformation fLower fUpper) : Prop :=
  letI : Y.op.Quasicategory := quasicategory_op
  ε.toOpUnit.IsUnit

/-- The naturality square of a counit transformation along an edge `u : Δ[1] ⟶ Y`, with top edge
`u ≫ fUpper ≫ fLower`, bottom edge `u`, and vertical edges `ε_{u(0)}` and `ε_{u(1)}`. -/
@[expose]
def counitSquare (ε : AdjunctionCounitTransformation fLower fUpper)
    (u : (Δ[1] : SSet.{w}) ⟶ Y) : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ Y :=
  (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ (u ▷ Δ[1]) ≫ ε.h

theorem counitSquare_top (ε : AdjunctionCounitTransformation fLower fUpper)
    (u : (Δ[1] : SSet.{w}) ⟶ Y) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{w})) ≫ ε.counitSquare u =
      u ≫ fUpper ≫ fLower := by
  unfold counitSquare
  have hβ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{w})) ≫
      (β_ (Δ[1] : SSet.{w}) Δ[1]).hom = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hβ, SSet.ι₀_comp_assoc, ε.h₀]

theorem counitSquare_bottom (ε : AdjunctionCounitTransformation fLower fUpper)
    (u : (Δ[1] : SSet.{w}) ⟶ Y) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫ ε.counitSquare u = u := by
  unfold counitSquare
  have hβ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫
      (β_ (Δ[1] : SSet.{w}) Δ[1]).hom = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hβ, SSet.ι₁_comp_assoc, ε.h₁, Category.comp_id]

theorem counitSquare_left (ε : AdjunctionCounitTransformation fLower fUpper)
    (u : (Δ[1] : SSet.{w}) ⟶ Y) :
    lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ε.counitSquare u =
      SSet.yonedaEquiv.symm (ε.component (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge := by
  unfold counitSquare
  rw [component_yoneda]
  have hβ : (lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (β_ (Δ[1] : SSet.{w}) Δ[1]).hom) ≫ (u ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    · simp [IntervalCorrespondence.intervalEdge]
  rw [← Category.assoc, ← Category.assoc, hβ]

theorem counitSquare_right (ε : AdjunctionCounitTransformation fLower fUpper)
    (u : (Δ[1] : SSet.{w}) ⟶ Y) :
    lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ ε.counitSquare u =
      SSet.yonedaEquiv.symm (ε.component (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge := by
  unfold counitSquare
  rw [component_yoneda]
  have hβ : (lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      (β_ (Δ[1] : SSet.{w}) Δ[1]).hom) ≫ (u ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    · simp [IntervalCorrespondence.intervalEdge]
  rw [← Category.assoc, ← Category.assoc, hβ]

end AdjunctionCounitTransformation

/-- Taking the opposite of `η.opCounit` recovers `η`. -/
private theorem opCounit_toOpUnit {X Y : SSet.{w}} {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (η : AdjunctionUnitTransformation (SSet.opFunctor.map fUpper) (SSet.opFunctor.map fLower)) :
    (AdjunctionCounitTransformation.toOpUnit η.opCounit :
      AdjunctionUnitTransformation (SSet.opFunctor.map fUpper) (SSet.opFunctor.map fLower)) = η := by
  cases η with
  | mk h h₀ h₁ rel =>
    dsimp only [AdjunctionCounitTransformation.toOpUnit, AdjunctionUnitTransformation.opCounit]
    congr 1
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    change h.app (op ⦋n⦌) (x.1, ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌)
      (SSet.opObjEquiv.symm ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌) x.2)))) = h.app (op ⦋n⦌) x
    congr 1
    refine Prod.ext rfl ?_
    apply stdSimplex.ext
    intro i
    change Fin.rev (Fin.rev (x.2 (Fin.rev (Fin.rev i)))) = x.2 i
    simp only [Fin.rev_rev]

/-- An adjunction `fLower ⊣ fUpper` of quasicategories is equivalent to the existence of a counit
transformation `ε : fUpper ≫ fLower ⟶ 𝟙 Y` satisfying `ε.IsCounit`. -/
theorem isQuasicategoryLeftAdjoint_iff_exists_counitTransformation
    {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory]
    (fLower : X ⟶ Y) (fUpper : Y ⟶ X) :
    IsQuasicategoryLeftAdjoint fLower fUpper ↔
      ∃ ε : AdjunctionCounitTransformation fLower fUpper, ε.IsCounit := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  constructor
  · intro h
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
    refine ⟨η.opCounit, ?_⟩
    unfold AdjunctionCounitTransformation.IsCounit
    rwa [opCounit_toOpUnit]
  · rintro ⟨ε, hε⟩
    have hop : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map fUpper) (SSet.opFunctor.map fLower) :=
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨ε.toOpUnit, hε⟩
    have hop2 : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map (SSet.opFunctor.map fLower))
        (SSet.opFunctor.map (SSet.opFunctor.map fUpper)) := hop.op
    let eX : X ≅ X.op.op := (SSet.opEquivalence.counitIso.app X).symm
    let eY : Y ≅ Y.op.op := (SSet.opEquivalence.counitIso.app Y).symm
    have hNatL : eX.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map fLower) = fLower ≫ eY.hom :=
      (SSet.opEquivalence.counitIso.inv.naturality fLower).symm
    have hNatU : eY.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map fUpper) = fUpper ≫ eX.hom :=
      (SSet.opEquivalence.counitIso.inv.naturality fUpper).symm
    exact IsQuasicategoryLeftAdjoint.of_endpointIso hop2 eX eY hNatL hNatU

/-- A simplicial homotopy whose vertex components are all equivalences witnesses `AreHomotopic`. -/
theorem areHomotopic_of_isIso_components {X Y : SSet.{w}} [Y.Quasicategory]
    {f g : X ⟶ Y} (β : SSet.Homotopy f g)
    (hβ : ∀ x : X _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x))) :
    AreHomotopic f g := by
  have hCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder β.h := by
    apply (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff β.h).2
    intro x
    have hcomp := hβ x
    have heq : (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x).edge =
        cylinderEdge β.h x := by
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, cylinderEdge, Equiv.symm_apply_apply]
    exact isIso_homMk_of_edge_eq _ (Edge.mk' (cylinderEdge β.h x)) heq hcomp
  refine (areHomotopic_iff_exists_equivalenceEdge f g).2
    ⟨SSet.yonedaEquiv (curry β.h), ?_, ?_, hCyl⟩
  · have h0 : stdSimplex.δ (1 : Fin 2) ≫ curry β.h =
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv X Y).symm f) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hδ : (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ β.h = fst X Δ[0] ≫ f := by
        have hl : X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [hl, Category.assoc, β.h₀]
      rw [hδ, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f _).symm
    have h0' := congrArg SSet.yonedaEquiv h0
    rw [stdSimplex.yonedaEquiv_δ_comp] at h0'
    exact h0'.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)
  · have h1 : stdSimplex.δ (0 : Fin 2) ≫ curry β.h =
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv X Y).symm g) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hδ : (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ β.h = fst X Δ[0] ≫ g := by
        have hl : X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [hl, Category.assoc, β.h₁]
      rw [hδ, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g _).symm
    have h1' := congrArg SSet.yonedaEquiv h1
    rw [stdSimplex.yonedaEquiv_δ_comp] at h1'
    exact h1'.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)

/-- Any two left adjoints of the same functor between quasicategories are homotopic. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint
    {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory]
    {f f' : X ⟶ Y} {g : Y ⟶ X}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g) :
    AreHomotopic f f' := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hop : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f') :=
    h.op.areHomotopic_rightAdjoint h'.op
  obtain ⟨β, hβ⟩ := hop.exists_homotopy
  let ε : SSet.Homotopy f' f :=
    { h := reverseCylinder β.h
      h₀ := by
        change SSet.ι₀ ≫ reverseCylinder β.h = f'
        rw [reverseCylinder_zero, β.h₁]
        change opFunctorCompOpFunctorIso.inv.app X ≫ (opFunctor ⋙ opFunctor).map f' ≫
          opFunctorCompOpFunctorIso.hom.app Y = f'
        rw [opFunctorCompOpFunctorIso.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app,
          Category.id_comp]
        rfl
      h₁ := by
        change SSet.ι₁ ≫ reverseCylinder β.h = f
        rw [reverseCylinder_one, β.h₀]
        change opFunctorCompOpFunctorIso.inv.app X ≫ (opFunctor ⋙ opFunctor).map f ≫
          opFunctorCompOpFunctorIso.hom.app Y = f
        rw [opFunctorCompOpFunctorIso.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app,
          Category.id_comp]
        rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := X)).isInitialObj
        (tensorRight (Δ[1] : SSet.{w}))).hom_ext _ _ }
  refine (areHomotopic_of_isIso_components ε fun x ↦ ?_).symm
  apply isIso_of_isIso_opEdge
  have hEdge : (opEdge (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x)).edge =
      (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy (SSet.opObjEquiv.symm x)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    have h2 := simplicialHomotopy_component_yoneda β (SSet.opObjEquiv.symm x)
    have h1 := simplicialHomotopy_component_yoneda ε x
    rw [h2]
    change SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
      (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x).edge) = _
    have hop1 : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
        (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x).edge) =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
          (SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x).edge) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply,
        LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
    rw [hop1, h1]
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro z
    change β.h.app (Opposite.op ⦋n⦌) (SSet.opObjEquiv.symm ((SSet.const x : Δ[1] ⟶ X).app (Opposite.op ⦋n⦌)
        ((stdSimplex.opIso ⦋1⦌).inv.app (Opposite.op ⦋n⦌) z)),
        (stdSimplex.opIso ⦋1⦌).inv.app (Opposite.op ⦋n⦌)
          (SSet.opObjEquiv.symm ((stdSimplex.opIso ⦋1⦌).inv.app (Opposite.op ⦋n⦌) z))) =
      β.h.app (Opposite.op ⦋n⦌) ((SSet.const (SSet.opObjEquiv.symm x) : Δ[1] ⟶ X.op).app (Opposite.op ⦋n⦌) z, z)
    congr 1
    refine Prod.ext rfl ?_
    apply stdSimplex.ext
    intro i
    change Fin.rev (Fin.rev (z (Fin.rev (Fin.rev i)))) = z i
    simp only [Fin.rev_rev]
  exact isIso_homMk_of_edge_eq _ _ hEdge.symm (hβ (SSet.opObjEquiv.symm x))

/-- Condition (3) of HTT Proposition 6.3.5.11 (the push-pull / projection formula) for a counit
`ε` of `fLower ⊣ fUpper`: for every morphism `u : A ⟶ B` in `Y`, every pullback square `s` in `X`
with bottom edge `u ≫ fUpper`, and every pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ Y` of `s ≫ fLower`
with `ε.counitSquare u`, the outer square `outerSquareInclusion ≫ σ` is a pullback square in `Y`. -/
@[expose]
def SatisfiesPushPullFormula {X Y : SSet.{w}} {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (ε : AdjunctionCounitTransformation fLower fUpper) : Prop :=
  ∀ (u : (Δ[1] : SSet.{w}) ⟶ Y) (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X),
    IsPullbackSquare s →
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫ s = u ≫ fUpper →
    ∀ (σ : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ Y),
      leftSquareInclusion ≫ σ = s ≫ fLower →
      rightSquareInclusion ≫ σ = ε.counitSquare u →
      IsPullbackSquare (outerSquareInclusion ≫ σ)

set_option backward.isDefEq.respectTransparency false in
/-- If the unit of an adjunction `f ⊣ g` between quasicategories is a pointwise equivalence, then
`f` is fully faithful. -/
theorem AdjunctionUnitTransformation.isFullyFaithful_of_isIso_unit
    {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (hIso : ∀ x : C _⦋0⦌, IsIso (homMk (η.component x))) :
    SimplicialMap.IsFullyFaithful f := by
  intro a b
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective C a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective C b
  let vx := SimplicialMap.homotopyEnrichmentVertex C x
  let vy := SimplicialMap.homotopyEnrichmentVertex C y
  have hnat := η.enrichedComponent_naturality vx vy
  have hu := η.isIso_enrichedComponentHomMap hη vx
    ((SimplicialMap.homotopyEnrichedFunctor f).obj vy)
  have hpost : IsIso (homotopyHomPostcompose vx (η.enrichedComponent vy)) := by
    rw [enrichedComponent_vertex, unitAtLabel]
    have h1 : IsIso (eEdge (η.component y)) := (isIso_eEdge_iff (η.component y)).2 (hIso y)
    have h2 : IsIso (eHomWhiskerLeft SimplicialGeometricHomotopyCategory
        (eVertex C x) (eEdge (η.component y))) := isIso_postHom (eVertex C x) (eEdge (η.component y))
    have aux {p q : SimplicialMap.homotopyEnrichment C} (hq : p = q)
        (e : 𝟙_ SimplicialGeometricHomotopyCategory ⟶ (vy ⟶[SimplicialGeometricHomotopyCategory] p))
        (he : IsIso (homotopyHomPostcompose vx e)) :
        IsIso (homotopyHomPostcompose vx (e ≫ eqToHom (congrArg₂
          (fun l r : SimplicialMap.homotopyEnrichment C ↦ l ⟶[SimplicialGeometricHomotopyCategory] r)
          rfl hq))) := by
      subst hq
      simpa only [eqToHom_refl, Category.comp_id] using he
    exact aux (unitTargetVertex (f := f) (g := g) y).symm (homotopyEnrichmentEdge (η.component y)) h2
  rw [Category.assoc] at hnat
  have hcomp : IsIso ((SimplicialMap.homotopyEnrichedFunctor f).map vx vy ≫
      ((SimplicialMap.homotopyEnrichedFunctor g).map
          ((SimplicialMap.homotopyEnrichedFunctor f).obj vx)
          ((SimplicialMap.homotopyEnrichedFunctor f).obj vy) ≫
        homotopyHomPrecompose (η.enrichedComponent vx)
          ((SimplicialMap.homotopyEnrichedFunctor g).obj
            ((SimplicialMap.homotopyEnrichedFunctor f).obj vy)))) := by
    rw [← hnat]
    exact hpost
  have hF : IsIso ((SimplicialMap.homotopyEnrichedFunctor f).map vx vy) :=
    IsIso.of_isIso_comp_right ((SimplicialMap.homotopyEnrichedFunctor f).map vx vy)
      ((SimplicialMap.homotopyEnrichedFunctor g).map
          ((SimplicialMap.homotopyEnrichedFunctor f).obj vx)
          ((SimplicialMap.homotopyEnrichedFunctor f).obj vy) ≫
        homotopyHomPrecompose (η.enrichedComponent vx)
          ((SimplicialMap.homotopyEnrichedFunctor g).obj
            ((SimplicialMap.homotopyEnrichedFunctor f).obj vy)))
  exact hF

/-- An adjunction `f ⊣ g` between quasicategories whose unit is a pointwise equivalence and whose
left adjoint is essentially surjective makes `f` a categorical equivalence. -/
theorem AdjunctionUnitTransformation.categoricalEquivalences_of_isIso_unit_and_essSurj
    {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (hIso : ∀ x : C _⦋0⦌, IsIso (homMk (η.component x)))
    (hEss : (mapHomotopyCategory f).EssSurj) :
    SSet.categoricalEquivalences f := by
  have hff : SimplicialMap.IsFullyFaithful f := η.isFullyFaithful_of_isIso_unit hη hIso
  have hgeom : SimplicialMap.IsCategoricalEquivalence f :=
    (SimplicialMap.isGeometricEquivalence_iff f).2 ⟨hff, hEss⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1 hgeom

/-! ### Section 2: Final objects and pullbacks in ∞-topoi (general ambient universe) -/

/-- Every ∞-topos is a quasicategory. -/
theorem IsInfinityTopos.quasicategory {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, ⟨A, -, -⟩, -⟩ := hX
  exact A.targetQuasicategory

set_option backward.isDefEq.respectTransparency false in
/-- Universe lifting of simplicial sets preserves final vertices. -/
private theorem isFinal_ulift_general {X : SSet.{u}} {x : X _⦋0⦌} (h : IsFinal X x) :
    IsFinal ((SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) := by
  intro n f hf
  let L := SSet.uliftFunctor.{v, u}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, v}
  let b : L.obj (∂Δ[n + 1] : SSet.{u}) ≅ (∂Δ[n + 1] : SSet.{max u v}) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun z ↦ ⟨ULift.up z.down.val.down, z.down.property⟩
        invFun := fun z ↦ ULift.up ⟨ULift.up z.val.down, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let d := LeanFormalizations.Quasicategories.uliftStdIso.{u, v} ⦋n + 1⦌
  let f' := ff.preimage (b.hom ≫ f)
  have hv := congrArg (fun m : L.obj (∂Δ[n + 1] : SSet.{u}) ⟶ L.obj X ↦
    m.app (op ⦋0⦌) (ULift.up (LeanFormalizations.Quasicategories.boundaryLastVertex.{u} n)))
    (ff.map_preimage (b.hom ≫ f))
  change ULift.up (f'.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) =
    f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) at hv
  rw [hf] at hv
  obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
  refine ⟨d.inv ≫ L.map g, ?_⟩
  apply (cancel_epi b.hom).1
  have hi : b.hom ≫ (boundary (n + 1)).ι = L.map (boundary (n + 1)).ι ≫ d.hom := rfl
  rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
  exact ff.map_preimage _

/-- Every ∞-topos admits a final object. -/
theorem IsInfinityTopos.exists_isFinal {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : ∃ t : X _⦋0⦌, IsFinal X t := by
  obtain ⟨C, hC, L, R, hAdj, -, hL, -⟩ := hX
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  have : C.op.Quasicategory := quasicategory_op
  have : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  obtain ⟨t₀, ht₀, -⟩ := exists_isFinal_functionSpace.{u} K
  have ht₁ : IsFinal (PresheafAmbient.presheaves.{u, v} C) (ULift.up t₀) :=
    isFinal_ulift_general.{u + 1, v} ht₀
  exact ⟨L.app (op ⦋0⦌) (ULift.up t₀), hL.isFinal_image ht₁⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every ∞-topos admits pullbacks (the target projection of its arrow quasicategory is a
Cartesian fibration). -/
theorem IsInfinityTopos.isCartesianFibration_arrowTarget {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : IsCartesianFibration (arrowEndpoint X 1) := by
  have : X.Quasicategory := hX.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  have : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨A, -, -⟩ := hAdj; exact A.sourceQuasicategory
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  have : C.op.Quasicategory := quasicategory_op
  have : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let H₁ : SSet.{u + 1} := (horn 2 (2 : Fin 3) : SSet.{u + 1})
  let H₂ : SSet.{max (u + 1) v} := (horn 2 (2 : Fin 3) : SSet.{max (u + 1) v})
  have : H₂.Finite := inferInstance
  let U := SSet.uliftFunctor.{v, u + 1}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, v}
  let hIso : U.obj H₁ ≅ H₂ :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun z ↦ ⟨ULift.up z.down.val.down, z.down.property⟩
        invFun := fun z ↦ ULift.up ⟨ULift.up z.val.down, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let p₀ : H₁ ⟶ printedPresheaves C :=
    ff.preimage (hIso.hom ≫ p ≫ R)
  have hp₀ : U.map p₀ = hIso.hom ≫ p ≫ R := ff.map_preimage _
  have : H₁.Finite := inferInstance
  obtain ⟨c₀, hc₀⟩ := presheaves.finiteLimits_functorSpace K inferInstance p₀
  let q₀ := (simplicialOvercategoryVertexEquiv p₀ c₀).val
  have hq₀Base : simplicialJoinInr (Δ[0] : SSet.{u + 1}) H₁ ≫ q₀ = p₀ :=
    (simplicialOvercategoryVertexEquiv p₀ c₀).property
  have hq₀ : IsLimitDiagram q₀ := (isInfinityLimit_iff_isLimitDiagram p₀ c₀).1 hc₀
  let eOp {A : SSet.{u + 1}} : U.obj A.op ≅ (U.obj A).op :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv x.down))
        invFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x).down)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let q₀Op : simplicialRightCone H₁.op ⟶ (printedPresheaves C).op :=
    oppositeLimitConeDiagram q₀
  have hq₀Op : IsColimitDiagram q₀Op := (isLimitDiagram_iff_isColimitDiagram_opposite q₀).1 hq₀
  have hLiftColim : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} q₀Op) :=
    (IndAmbient.isColimitDiagram_liftCone_iff q₀Op).2 hq₀Op
  let eH : U.obj H₁.op ≅ H₂.op :=
    eOp ≪≫ SSet.opFunctor.mapIso hIso
  let q'Op : simplicialRightCone H₂.op ⟶ (PresheafAmbient.presheaves.{u, v} C).op :=
    simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
      IndAmbient.liftCone.{u + 1, v} q₀Op ≫ eOp.hom
  let opFF := SSet.opEquivalence.fullyFaithfulFunctor
  let q' : simplicialLeftCone H₂ ⟶ PresheafAmbient.presheaves.{u, v} C :=
    opFF.preimage ((simplicialLeftConeOpIso H₂).hom ≫ q'Op)
  have hq'OpEq : oppositeLimitConeDiagram q' = q'Op := by
    dsimp only [oppositeLimitConeDiagram]
    change (simplicialLeftConeOpIso H₂).inv ≫ opEquivalence.functor.map (opFF.preimage _) = q'Op
    rw [opFF.map_preimage, Iso.inv_hom_id_assoc]
  have hq'Base : simplicialJoinInr (Δ[0] : SSet.{max (u + 1) v}) H₂ ≫ q' = p ≫ R := by
    apply opFF.map_injective
    change opFunctor.map (simplicialLeftConeDiagram.app H₂ ≫ q') = opFunctor.map (p ≫ R)
    rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram_assoc H₂]
    change simplicialRightConeDiagram.app H₂.op ≫ oppositeLimitConeDiagram q' = _
    rw [hq'OpEq]
    dsimp only [q'Op]
    rw [← Category.assoc]
    have hNat : simplicialRightConeDiagram.app H₂.op ≫
        simplicialJoinBifunctor.map (eH.inv ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) =
        eH.inv ≫ simplicialRightConeDiagram.app (U.obj H₁.op) :=
      simplicialJoinInl_naturality eH.inv (𝟙 (Δ[0] : SSet.{max (u + 1) v}))
    rw [hNat, Category.assoc, ← Category.assoc _ (IndAmbient.liftCone.{u + 1, v} q₀Op),
      IndAmbient.liftCone_diagram]
    have hq₀OpDiag : simplicialRightConeDiagram.app H₁.op ≫ q₀Op = opFunctor.map p₀ := by
      dsimp only [q₀Op, oppositeLimitConeDiagram]
      rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp]
      exact congrArg opFunctor.map hq₀Base
    rw [hq₀OpDiag]
    have heOpNat : IndAmbient.lift.{u + 1, v}.map (opFunctor.map p₀) ≫ eOp.hom =
        eOp.hom ≫ opFunctor.map (U.map p₀) := rfl
    rw [heOpNat, hp₀]
    dsimp only [eH]
    rw [Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      ← Functor.map_comp, Iso.inv_hom_id_assoc]
  have hq'Lim : IsLimitDiagram q' := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, hq'OpEq]
    have : (printedPresheaves C).op.Quasicategory := quasicategory_op
    have : (U.obj (printedPresheaves C).op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
    have : (PresheafAmbient.presheaves.{u, v} C).op.Quasicategory := quasicategory_op
    have h1 : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} q₀Op ≫ eOp.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eOp.hom) _).2 hLiftColim
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eH.inv)
      (IndAmbient.liftCone.{u + 1, v} q₀Op ≫ eOp.hom)).1 h1
  let c' := (simplicialOvercategoryVertexEquiv (p ≫ R)).symm ⟨q', hq'Base⟩
  have hc' : IsInfinityLimit (p ≫ R) c' := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv (p ≫ R) c').val)
    rw [Equiv.apply_symm_apply]
    exact hq'Lim
  obtain ⟨q, hq, hlim⟩ := hAdj.exists_isLimitDiagram_of_leftExact hR hL p ⟨c', hc'⟩
  let cRes := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨cRes, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram]
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv p cRes).val)
  rw [Equiv.apply_symm_apply]
  exact hlim

/-! ### Section 3: Pullback square invariance, right fibrations, and correspondence units -/

/-- A right fibration between quasicategories preserves and reflects pullback squares. -/
theorem isPullbackSquare_comp_iff_of_isRightFibration {D C : SSet.{w}}
    [D.Quasicategory] [C.Quasicategory] {p : D ⟶ C} (hp : IsRightFibration p)
    (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ D) :
    IsPullbackSquare (s ≫ p) ↔ IsPullbackSquare s := by
  let q := horn22LeftConeIsoSquare.hom ≫ s
  let d := simplicialJoinInr (Δ[0] : SSet.{w}) (Λ[2, 2] : SSet.{w}) ≫ q
  let e : simplicialJoin (∂Δ[1] : SSet.{w}) (Δ[0] : SSet.{w}) ≅ (Λ[2, 2] : SSet.{w}) :=
    LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso 0
  let z := e.hom ≫ d
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (d ≫ p)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory z).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (z ≫ p)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (e.hom ≫ d ≫ p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let RD := simplicialOvercategoryRestrict (p := d) (r := z) e.hom rfl
  let RC := simplicialOvercategoryRestrict (p := d ≫ p) (r := e.hom ≫ d ≫ p) e.hom rfl
  have : IsIso RD := isIso_simplicialOvercategoryRestrict e.hom d
  have : IsIso RC := isIso_simplicialOvercategoryRestrict e.hom (d ≫ p)
  have hT : trivialKanFibrations (simplicialOvercategoryPostcomp z p) :=
    hp.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone z
  let i : simplicialOvercategory (e.hom ≫ d ≫ p) ≅ simplicialOvercategory (z ≫ p) :=
    eqToIso (congrArg simplicialOvercategory (Category.assoc e.hom d p).symm)
  let cD : (simplicialOvercategory d) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let cC : (simplicialOvercategory (d ≫ p)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (d ≫ p)).symm ⟨q ≫ p, by rw [← Category.assoc]⟩
  have hsq : simplicialOvercategoryPostcomp d p ≫ RC ≫ i.hom =
      RD ≫ simplicialOvercategoryPostcomp z p := by
    have hcomp {a b : simplicialJoin ∂Δ[1].toSSet (Δ[0] : SSet.{w}) ⟶ C} (hab : a = b)
        (k : simplicialOvercategory d ⟶ simplicialOvercategory a) :
        (simplicialOvercategoryHomEquiv b _ (k ≫ (eqToIso (congrArg simplicialOvercategory hab)).hom)).val =
          (simplicialOvercategoryHomEquiv a _ k).val := by
      subst hab
      simp
    apply (simplicialOvercategoryHomEquiv (z ≫ p) _).injective
    apply Subtype.ext
    rw [← Category.assoc, hcomp (Category.assoc e.hom d p).symm,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_postcomp]
    have hL : (simplicialOvercategoryHomEquiv (d ≫ p) (simplicialOvercategory d)
        (simplicialOvercategoryPostcomp d p)).val =
        (simplicialOvercategoryHomEquiv d (simplicialOvercategory d) (𝟙 _)).val ≫ p := by
      rw [← Category.id_comp (simplicialOvercategoryPostcomp d p),
        simplicialOvercategoryHomEquiv_postcomp]
    have hR : (simplicialOvercategoryHomEquiv z (simplicialOvercategory d) RD).val =
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) ≫
          (simplicialOvercategoryHomEquiv d (simplicialOvercategory d) (𝟙 _)).val := by
      rw [← Category.id_comp RD, simplicialOvercategoryHomEquiv_restrict]
    rw [hL, hR, Category.assoc]
  have hImg : (simplicialOvercategoryPostcomp d p).app (op ⦋0⦌) cD = cC := by
    apply (simplicialOvercategoryVertexEquiv (d ≫ p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hD : IsPullbackSquare s ↔ IsFinal (simplicialOvercategory d) cD := by
    change IsLimitDiagram q ↔ IsInfinityLimit d cD
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  have hC : IsPullbackSquare (s ≫ p) ↔ IsFinal (simplicialOvercategory (d ≫ p)) cC := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ s ≫ p) ↔ IsInfinityLimit (d ≫ p) cC
    rw [isInfinityLimit_iff_isLimitDiagram]
    have hv : (simplicialOvercategoryVertexEquiv (d ≫ p) cC).val = q ≫ p :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hv, Category.assoc]
  have hceT : SimplicialMap.IsCategoricalEquivalence (simplicialOvercategoryPostcomp z p) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hT))
  have hFinalT (x : (simplicialOvercategory z) _⦋0⦌) :
      IsFinal (simplicialOvercategory z) x ↔
        IsFinal (simplicialOvercategory (z ≫ p))
          ((simplicialOvercategoryPostcomp z p).app (op ⦋0⦌) x) :=
    (SimplicialMap.isHFinal_iff_isFinal x).symm.trans
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hceT x).symm.trans
        (SimplicialMap.isHFinal_iff_isFinal _))
  have hFinalIso {A B : SSet.{w}} (eIso : A ≅ B) (x : A _⦋0⦌) :
      IsFinal A x ↔ IsFinal B (eIso.hom.app (op ⦋0⦌) x) :=
    ⟨fun h ↦ h.map_iso eIso, fun h ↦ by
      have h' := h.map_iso eIso.symm
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app eIso.hom_inv_id (op ⦋0⦌)) x
      change eIso.inv.app (op ⦋0⦌) (eIso.hom.app (op ⦋0⦌) x) = x at he
      rwa [Iso.symm_hom, he] at h'⟩
  rw [hC, hD, hFinalIso (asIso RC ≪≫ i) cC, hFinalIso (asIso RD) cD, hFinalT]
  have heq : ((asIso RC ≪≫ i).hom).app (op ⦋0⦌) cC =
      (simplicialOvercategoryPostcomp z p).app (op ⦋0⦌) ((asIso RD).hom.app (op ⦋0⦌) cD) := by
    rw [← hImg]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) cD
  rw [heq]

/-- A square in a quasicategory whose horizontal edges (along the first factor) are equivalences is
a pullback square. -/
theorem isPullbackSquare_of_isEquivalence_horizontal {C : SSet.{w}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C)
    (h0 : IsEquivalenceEdge (SSet.ι₀ ≫ s))
    (h1 : IsEquivalenceEdge (SSet.ι₁ ≫ s)) :
    IsPullbackSquare s := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  apply (isCartesianEdge_horizontalArrowDiagram_iff s).1
  have hE : IsEquivalenceEdge (horizontalArrowDiagram s) :=
    isEquivalenceEdge_of_arrowEndpoints _
      (by rwa [horizontalArrowDiagram_endpoint_zero])
      (by rwa [horizontalArrowDiagram_endpoint_one])
  have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
    (SSet.Edge.mk' (SSet.yonedaEquiv (horizontalArrowDiagram s)))).1 hE).1
  rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h

/-- In any pullback square in a quasicategory, if the bottom horizontal edge (`SSet.ι₁ ≫ s`) is an
equivalence, then the top horizontal edge (`SSet.ι₀ ≫ s`) is also an equivalence. -/
theorem isEquivalenceEdge_top_of_isPullbackSquare {C : SSet.{w}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C) (hs : IsPullbackSquare s)
    (h1 : IsEquivalenceEdge (SSet.ι₁ ≫ s)) :
    IsEquivalenceEdge (SSet.ι₀ ≫ s) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have hCart : IsCartesianEdge (arrowEndpoint C 1) (horizontalArrowDiagram s) :=
    (isCartesianEdge_horizontalArrowDiagram_iff s).2 hs
  let e : SSet.Edge _ _ := SSet.Edge.mk' (SSet.yonedaEquiv (horizontalArrowDiagram s))
  have heEq : SSet.yonedaEquiv.symm e.edge = horizontalArrowDiagram s :=
    Equiv.symm_apply_apply _ _
  have hIsoE : IsIso (homMk e) := by
    apply (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) e).2
    refine ⟨?_, ?_⟩
    · rwa [heEq]
    · have hm : (e.map (arrowEndpoint C 1)).edge = SSet.yonedaEquiv (SSet.ι₁ ≫ s) := by
        rw [Edge.map_edge, ← horizontalArrowDiagram_endpoint_one, SSet.yonedaEquiv_comp]
        rfl
      exact isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ s)))
        (e.map (arrowEndpoint C 1)) hm.symm h1
  have hIso0 : IsIso (homMk (e.map (arrowEndpoint C 0))) :=
    Functor.map_isIso (mapHomotopyCategory (arrowEndpoint C 0)) (homMk e)
  have hm0 : (e.map (arrowEndpoint C 0)).edge = SSet.yonedaEquiv (SSet.ι₀ ≫ s) := by
    rw [Edge.map_edge, ← horizontalArrowDiagram_endpoint_zero, SSet.yonedaEquiv_comp]
    rfl
  exact isIso_homMk_of_edge_eq (e.map (arrowEndpoint C 0))
    (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ s))) hm0 hIso0

/-- If `σ : Δ[2] ⊗ Δ[1] ⟶ C` is a prism in a quasicategory whose left square has horizontal
equivalences and whose outer square is a pullback square, then its right square is also a pullback
square. -/
theorem isPullbackSquare_right_of_isEquivalence_left {C : SSet.{w}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ C)
    (hL0 : IsEquivalenceEdge (SSet.ι₀ ≫ leftSquareInclusion ≫ σ))
    (hL1 : IsEquivalenceEdge (SSet.ι₁ ≫ leftSquareInclusion ≫ σ))
    (hOuter : IsPullbackSquare (outerSquareInclusion ≫ σ)) :
    IsPullbackSquare (rightSquareInclusion ≫ σ) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let E := (ihom (Δ[1] : SSet.{w})).obj C
  let : E.Quasicategory := quasicategory_of_innerFibration (arrowEndpoint C 1)
  let τ : (Δ[2] : SSet.{w}) ⟶ E := horizontalArrowDiagram σ
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ τ = horizontalArrowDiagram (leftSquareInclusion ≫ σ) :=
    (horizontalArrowDiagram_comp (stdSimplex.δ (2 : Fin 3)) σ).symm
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ τ = horizontalArrowDiagram (rightSquareInclusion ≫ σ) :=
    (horizontalArrowDiagram_comp (stdSimplex.δ (0 : Fin 3)) σ).symm
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ τ = horizontalArrowDiagram (outerSquareInclusion ≫ σ) :=
    (horizontalArrowDiagram_comp (stdSimplex.δ (1 : Fin 3)) σ).symm
  have hEquiv2 : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) := by
    rw [h2]
    exact isEquivalenceEdge_of_arrowEndpoints _
      (by rwa [horizontalArrowDiagram_endpoint_zero])
      (by rwa [horizontalArrowDiagram_endpoint_one])
  have hCart1 : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ (1 : Fin 3) ≫ τ) := by
    rw [h1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hOuter
  let aEdge := SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))
  have haEdge : SSet.yonedaEquiv.symm aEdge.edge = stdSimplex.δ (2 : Fin 3) ≫ τ :=
    Equiv.symm_apply_apply _ _
  obtain ⟨invData⟩ := (isIso_homMk_iff_nonempty_invStruct aEdge).1 hEquiv2
  let vEdge := invData.inv
  have hvIso : IsIso (homMk vEdge) :=
    (isIso_homMk_iff_nonempty_invStruct vEdge).2 ⟨invData.invStructInv⟩
  let τinv := invData.invHomId
  let τinvMap : (Δ[2] : SSet.{w}) ⟶ E := SSet.yonedaEquiv.symm τinv.simplex
  have hτinv0 : stdSimplex.δ (0 : Fin 3) ≫ τinvMap = stdSimplex.δ (2 : Fin 3) ≫ τ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τinv.d₀, haEdge]
  have hτinv2 : stdSimplex.δ (2 : Fin 3) ≫ τinvMap = SSet.yonedaEquiv.symm vEdge.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τinv.d₂]
  have hτinv1 : stdSimplex.δ (1 : Fin 3) ≫ τinvMap =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τinv.d₁, Edge.id_edge]
    change SSet.yonedaEquiv.symm (E.σ 0 (E.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)))) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_σ_comp, Equiv.symm_apply_apply]
    have hfv : ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3)) =
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) := by decide
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hfv, Category.assoc]
  let b := stdSimplex.δ (0 : Fin 3) ≫ τ
  let β : (Δ[2] : SSet.{w}) ⟶ E := stdSimplex.σ (0 : Fin 2) ≫ b
  have h₀₂ : stdSimplex.δ (2 : Fin 3) ≫ β = stdSimplex.δ (1 : Fin 3) ≫ τinvMap := by
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ b = _
    rw [← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc, hτinv1]
  have h₂₃ : stdSimplex.δ (0 : Fin 3) ≫ τ = stdSimplex.δ (0 : Fin 3) ≫ β := by
    change b = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ b
    rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  let top : (horn 3 (2 : Fin 4) : SSet.{w}) ⟶ E := horn₃₂.desc τ β τinvMap h₀₂ hτinv0.symm h₂₃
  obtain ⟨L, hL⟩ := SSet.Quasicategory.hornFilling
    (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < Fin.last 3 by decide) top
  have hl0 : stdSimplex.δ (0 : Fin 4) ≫ L = τ := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 0 (by decide), ← hL]
    exact horn₃₂.ι₀_desc ..
  have hl1 : stdSimplex.δ (1 : Fin 4) ≫ L = β := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 1 (by decide), ← hL]
    exact horn₃₂.ι₁_desc ..
  have hl3 : stdSimplex.δ (3 : Fin 4) ≫ L = τinvMap := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 3 (by decide), ← hL]
    exact horn₃₂.ι₃_desc ..
  let tri := stdSimplex.δ (2 : Fin 4) ≫ L
  have hTri2 : stdSimplex.δ (2 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm vEdge.edge := by
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ L = _
    rw [← Category.assoc, show stdSimplex.δ.{w} (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) from by decide,
      Category.assoc, hl3, hτinv2]
  have hTri0 : stdSimplex.δ (0 : Fin 3) ≫ tri = stdSimplex.δ (1 : Fin 3) ≫ τ := by
    change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ L = _
    rw [← Category.assoc, show stdSimplex.δ.{w} (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) from by decide,
      Category.assoc, hl0]
  have hTri1 : stdSimplex.δ (1 : Fin 3) ≫ tri = b := by
    change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ L = _
    rw [← Category.assoc, show stdSimplex.δ.{w} (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) from by decide,
      Category.assoc, hl1]
    dsimp only [β]
    rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  have hCartV : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm vEdge.edge) :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) vEdge).1 hvIso).1
  apply (isCartesianEdge_horizontalArrowDiagram_iff _).1
  rw [← h0]
  change IsCartesianEdge (arrowEndpoint C 1) b
  rw [← hTri1]
  exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) tri
    (hTri0.symm ▸ hCart1)).1 (hTri2.symm ▸ hCartV)

set_option backward.isDefEq.respectTransparency false in
/-- In an interval correspondence `M` between quasicategories, if a left cylinder `F` is coCartesian
and a right cylinder `G` is Cartesian, and a prism `T : C ⊗ Δ[2] ⟶ M.total` exhibits
`η.h ≫ M.sourceInclusion` as the first face of `η ≫ G(f -) ≃ F`, then `η` is a unit of `f ⊣ g`. -/
theorem isUnit_of_correspondence_triangle {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) (hp : IsCartesianFibration M.projection)
    {f : C ⟶ D} {g : D ⟶ C}
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hF : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F.hom))
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom))
    (η : AdjunctionUnitTransformation f g)
    (T : C ⊗ (Δ[2] : SSet.{w}) ⟶ M.total)
    (h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{w}) ≫ G.hom)
    (h₁ : C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom)
    (hη : η.h ≫ M.sourceInclusion = C ◁ stdSimplex.δ (2 : Fin 3) ≫ T) :
    η.IsUnit := by
  let : InnerFibration M.projection := hp.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let hFiberQ (i : Fin 2) : (correspondenceFiber M.projection i).Quasicategory := by
    let : InnerFibration (pullback.snd M.projection
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{w}) ⟶ Δ[1])) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp).innerFibration
    exact quasicategory_of_innerFibration (pullback.snd M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{w}) ⟶ Δ[1]))
  let : (correspondenceFiber M.projection 0).Quasicategory := hFiberQ 0
  let : (correspondenceFiber M.projection 1).Quasicategory := hFiberQ 1
  let H := SimplicialGeometricHomotopyCategory.{w}
  let Q := toSimplicialGeometricHomotopyCategory.{w}
  let cylHom {K : SSet.{w}} {l r : K ⟶ M.total} (W : M.Cylinder l r) : SSet.Homotopy l r :=
    { h := W.hom
      h₀ := W.atSource
      h₁ := W.atTarget
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{w}))).hom_ext _ _ }
  let cylEdge {K : SSet.{w}} {l r : K ⟶ M.total} (W : M.Cylinder l r) (k : K _⦋0⦌) :
      SSet.Edge (l.app (op ⦋0⦌) k) (r.app (op ⦋0⦌) k) :=
    Edge.ofSimplicialObjectHomotopy (cylHom W).toSimplicialObjectHomotopy k
  have hCylYon {K : SSet.{w}} {l r : K ⟶ M.total} (W : M.Cylinder l r) (k : K _⦋0⦌) :
      SSet.yonedaEquiv.symm (cylEdge W k).edge = IntervalCorrespondence.intervalEdge k ≫ W.hom :=
    simplicialHomotopy_component_yoneda (cylHom W) k
  have hMapEquiv {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
      (e : A ⟶ B) (he : SSet.categoricalEquivalences e) (a b : A _⦋0⦌) :
      IsIso (homotopyHomMap e (x := a) (y := b) rfl rfl) := by
    have hgeom := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2 he
    have hff := ((SimplicialMap.isGeometricEquivalence_iff e).1 hgeom).1
    have : IsIso ((SimplicialMap.homotopyEnrichedFunctor e).map
        (SimplicialMap.homotopyEnrichmentVertex A a)
        (SimplicialMap.homotopyEnrichmentVertex A b)) := hff _ _
    rw [homotopyHomMap_normalize]
    infer_instance
  have hMapFiber (i : Fin 2) (a b : (correspondenceFiber M.projection i) _⦋0⦌) :
      IsIso (homotopyHomMap (pullback.fst M.projection
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{w}) ⟶ Δ[1]))
        (x := a) (y := b) rfl rfl) := by
    let : (correspondenceFiber M.projection i).Quasicategory := hFiberQ i
    have := isIso_rightMappingSpaceMap_fiber M.projection i a b
    exact isIso_homotopyHomMap_of_isIso_mappingSpace _ a b
  have hMapSrc (a b : C _⦋0⦌) :
      IsIso (homotopyHomMap M.sourceInclusion (x := a) (y := b) rfl rfl) := by
    have h1 := hMapEquiv M.source M.sourceEquivalence a b
    have h2 := hMapFiber 0 (M.source.app (op ⦋0⦌) a) (M.source.app (op ⦋0⦌) b)
    rw [show homotopyHomMap M.sourceInclusion (x := a) (y := b) rfl rfl =
      homotopyHomMap M.source (x := a) (y := b) rfl rfl ≫
      homotopyHomMap (pullback.fst _ _) (x := M.source.app (op ⦋0⦌) a) (y := M.source.app (op ⦋0⦌) b)
        rfl rfl from (homotopyHomMap_comp M.source (pullback.fst _ _) _ rfl rfl rfl rfl rfl rfl rfl).symm]
    infer_instance
  have hMapTgt (a b : D _⦋0⦌) :
      IsIso (homotopyHomMap M.targetInclusion (x := a) (y := b) rfl rfl) := by
    have h1 := hMapEquiv M.target M.targetEquivalence a b
    have h2 := hMapFiber 1 (M.target.app (op ⦋0⦌) a) (M.target.app (op ⦋0⦌) b)
    rw [show homotopyHomMap M.targetInclusion (x := a) (y := b) rfl rfl =
      homotopyHomMap M.target (x := a) (y := b) rfl rfl ≫
      homotopyHomMap (pullback.fst _ _) (x := M.target.app (op ⦋0⦌) a) (y := M.target.app (op ⦋0⦌) b)
        rfl rfl from (homotopyHomMap_comp M.target (pullback.fst _ _) _ rfl rfl rfl rfl rfl rfl rfl).symm]
    infer_instance
  refine η.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  let eF := cylEdge F x
  let eGy := cylEdge G y
  let eGfx := cylEdge G (f.app (op ⦋0⦌) x)
  let eη := (η.component x).map M.sourceInclusion
  have hτ : Edge.CompStruct eη eGfx eF := by
    apply vertexEvaluation_compStruct x T
    · rw [← hη, vertexEvaluation_postcomp]
      change (IntervalCorrespondence.intervalEdge x ≫ η.h) ≫ M.sourceInclusion = _
      rw [← η.component_yoneda x, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    · rw [h₀, vertexEvaluation_whiskerRight]
      exact (hCylYon G _).symm
    · rw [h₁]
      exact (hCylYon F x).symm
  have hEdgeComp : eEdge eη ≫ eEdge eGfx = eEdge eF := eEdge_comp hτ
  have hGnat := homotopyEnrichment_cylinder_naturality G.hom
    (g ≫ M.sourceInclusion) M.targetInclusion (f.app (op ⦋0⦌) x) y G.atSource G.atTarget
    eGfx eGy (hCylYon G _).symm (hCylYon G y).symm
  have hEq : η.geometricHomMap x y ≫
      homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl ≫
      eHomWhiskerLeft H (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy) =
      homotopyHomMap M.targetInclusion (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
      eHomWhiskerRight H (eEdge eF) (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y)) := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq, Category.assoc]
    have hpre : eHomWhiskerRight H (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) y)) ≫
        homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl =
        homotopyHomMap M.sourceInclusion (x := (f ≫ g).app (op ⦋0⦌) x) (y := g.app (op ⦋0⦌) y)
          rfl rfl ≫
        eHomWhiskerRight H (eEdge eη)
          (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) (g.app (op ⦋0⦌) y))) :=
      preHom_map M.sourceInclusion (η.component x) (g.app (op ⦋0⦌) y)
    have hcomp := homotopyHomMap_comp g M.sourceInclusion (g ≫ M.sourceInclusion)
      rfl rfl rfl rfl rfl rfl rfl (x := f.app (op ⦋0⦌) x) (y := y)
    have hGnat' : homotopyHomMap (g ≫ M.sourceInclusion) (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
        eHomWhiskerLeft H
          (eVertex M.total ((g ≫ M.sourceInclusion).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)))
          (eEdge eGy) =
        homotopyHomMap M.targetInclusion (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
        eHomWhiskerRight H (eEdge eGfx)
          (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y)) := hGnat
    calc
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
          eHomWhiskerRight H (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) y)) ≫
          homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl ≫
          eHomWhiskerLeft H (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy)
        = homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
            (homotopyHomMap M.sourceInclusion (x := (f ≫ g).app (op ⦋0⦌) x) (y := g.app (op ⦋0⦌) y)
              rfl rfl ≫
            eHomWhiskerRight H (eEdge eη)
              (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)))) ≫
            eHomWhiskerLeft H (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy) := by
          rw [← Category.assoc (eHomWhiskerRight H _ _), hpre]
      _ = homotopyHomMap (g ≫ M.sourceInclusion) (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
            eHomWhiskerLeft H
              (eVertex M.total ((g ≫ M.sourceInclusion).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)))
              (eEdge eGy) ≫
            eHomWhiskerRight H (eEdge eη)
              (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y)) := by
          rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc]
          congr 1
          exact (eHom_whisker_exchange H (eEdge eη) (eEdge eGy)).symm
      _ = homotopyHomMap M.targetInclusion (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
            eHomWhiskerRight H (eEdge eGfx)
              (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y)) ≫
            eHomWhiskerRight H (eEdge eη)
              (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y)) := by
          rw [← Category.assoc, hGnat', Category.assoc]
      _ = _ := by
          rw [← eHomWhiskerRight_comp, hEdgeComp]
  have hIsoTgt : IsIso (homotopyHomMap M.targetInclusion (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl) :=
    hMapTgt _ _
  have hIsoSrc : IsIso (homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl) :=
    hMapSrc _ _
  have hIsoPreF : IsIso (eHomWhiskerRight H (eEdge eF)
      (eVertex M.total (M.targetInclusion.app (op ⦋0⦌) y))) := by
    have heF : SSet.yonedaEquiv.symm eF.edge ≫ M.projection = 𝟙 _ := by
      rw [hCylYon F x]
      exact F.edge_over x
    have hFcocart : IsCocartesianEdge M.projection (SSet.yonedaEquiv.symm eF.edge) := by
      rw [hCylYon F x]
      exact hF x
    have hz : M.projection.app (op ⦋0⦌) (M.targetInclusion.app (op ⦋0⦌) y) =
        stdSimplex.obj₀Equiv.symm 1 := by
      change (pullback.fst M.projection _ ≫ M.projection).app (op ⦋0⦌) (M.target.app (op ⦋0⦌) y) = _
      rw [pullback.condition, SSet.comp_const, SSet.const_app, SimplexCategory.const_eq_id, op_id]
      simp
    exact isIso_enrichedHomPrecompose_of_cocartesianEdge M.projection eF heF hFcocart hz
  have hIsoPostGy : IsIso (eHomWhiskerLeft H
      (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy)) := by
    have heGy : SSet.yonedaEquiv.symm eGy.edge ≫ M.projection = 𝟙 _ := by
      rw [hCylYon G y]
      exact G.edge_over y
    have hGcart : IsCartesianEdge M.projection (SSet.yonedaEquiv.symm eGy.edge) := by
      rw [hCylYon G y]
      exact hG y
    have hsrc : M.projection.app (op ⦋0⦌) (M.sourceInclusion.app (op ⦋0⦌) x) =
        stdSimplex.obj₀Equiv.symm 0 := by
      change (pullback.fst M.projection _ ≫ M.projection).app (op ⦋0⦌) (M.source.app (op ⦋0⦌) x) = _
      rw [pullback.condition, SSet.comp_const, SSet.const_app, SimplexCategory.const_eq_id, op_id]
      simp
    have hCartPost := (isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose M.projection eGy
      heGy).1 hGcart (M.sourceInclusion.app (op ⦋0⦌) x) hsrc
    let m := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
      (M.sourceInclusion.app (op ⦋0⦌) x) eGy
    have : IsIso (Q.map m) := Localization.inverts Q simplicialGeometricWeakEquivalences m
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).2 hCartPost)
    change IsIso (homotopyHomPostcompose
      (SimplicialMap.homotopyEnrichmentVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x))
      (homotopyEnrichmentEdge eGy))
    rw [← isIso_comp_left_iff (rightMappingSpaceHomotopyIso
      (M.sourceInclusion.app (op ⦋0⦌) x) _).hom,
      ← rightMappingSpaceHomotopyIso_postcompose (M.sourceInclusion.app (op ⦋0⦌) x) eGy]
    infer_instance
  have hCompIso : IsIso (η.geometricHomMap x y ≫
      (homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl ≫
      eHomWhiskerLeft H (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy))) := by
    rw [hEq]
    infer_instance
  exact IsIso.of_isIso_comp_right (η.geometricHomMap x y)
    (homotopyHomMap M.sourceInclusion (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl ≫
      eHomWhiskerLeft H (eVertex M.total (M.sourceInclusion.app (op ⦋0⦌) x)) (eEdge eGy))

/-! ### Section 4: Étale geometric morphisms and the forward direction of HTT 6.3.5.11 -/

/-- A geometric morphism `f : GeometricMorphism X Y` of ∞-topoi is **étale**
([HTT §6.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635), printed p. 617)
if `f.pushforward` admits a factorization `X —e→ Y_{/U} —pPush→ Y` up to homotopy, where
`U` is an object of `Y`, `e` is a categorical equivalence, and `pPush` is right adjoint to
a right adjoint `pUpper` of the forgetful projection `Y_{/U} ⟶ Y`. -/
@[expose]
def GeometricMorphism.IsEtale {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) : Prop :=
  ∃ (U : Y _⦋0⦌)
    (e : X ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y))
    (pUpper : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y))
    (pPush : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y) ⟶ Y),
    SSet.categoricalEquivalences e ∧
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const U)) pUpper ∧
    IsQuasicategoryLeftAdjoint pUpper pPush ∧
    AreHomotopic f.pushforward (e ≫ pPush)

/-- Composing two simplicial homotopies into a quasicategory yields a composite homotopy together
with a witnessing prism `A ⊗ Δ[2] ⟶ C`. -/
private theorem exists_comp_homotopies_prism {A C : SSet.{w}} [C.Quasicategory]
    {f g k : A ⟶ C} (α : SSet.Homotopy f g) (β : SSet.Homotopy g k) :
    ∃ (γ : SSet.Homotopy f k) (T : A ⊗ (Δ[2] : SSet.{w}) ⟶ C),
      A ◁ stdSimplex.δ (2 : Fin 3) ≫ T = α.h ∧
      A ◁ stdSimplex.δ (0 : Fin 3) ≫ T = β.h ∧
      A ◁ stdSimplex.δ (1 : Fin 3) ≫ T = γ.h := by
  let a := curry α.h
  let b := curry β.h
  have h₁ : A ◁ stdSimplex.δ (0 : Fin 2) = fst A Δ[0] ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have h₀ : A ◁ stdSimplex.δ (1 : Fin 2) = fst A Δ[0] ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hm : stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      h₁, h₀, Category.assoc, Category.assoc, α.h₁, β.h₀]
  have hv : ((ihom A).obj C).δ 1 (SSet.yonedaEquiv b) =
      ((ihom A).obj C).δ 0 (SSet.yonedaEquiv a) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hm]
  let e := SSet.Edge.mk' (SSet.yonedaEquiv a)
  let d := (SSet.Edge.mk' (SSet.yonedaEquiv b)).ofEq hv rfl
  let t := e.compStruct d
  let T := uncurry (SSet.yonedaEquiv.symm t.simplex)
  have ht₂ : A ◁ stdSimplex.δ (2 : Fin 3) ≫ T = α.h := by
    rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
    dsimp only [e]
    rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply, uncurry_curry]
  have ht₀ : A ◁ stdSimplex.δ (0 : Fin 3) ≫ T = β.h := by
    rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    dsimp only [d]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv b)) = β.h
    rw [Equiv.symm_apply_apply, uncurry_curry]
  let hγ := A ◁ stdSimplex.δ (1 : Fin 3) ≫ T
  have hγ₀ : SSet.ι₀ ≫ hγ = f := by
    have hl : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ stdSimplex.δ (1 : Fin 3) =
        SSet.ι₀ ≫ A ◁ stdSimplex.δ (2 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc]
        have : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : A ⟶ Δ[1]) ≫
            stdSimplex.δ (1 : Fin 3) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
          rw [SSet.const_comp, SSet.const_comp]; rfl
        exact this
    rw [← Category.assoc, hl, Category.assoc, ht₂, α.h₀]
  have hγ₁ : SSet.ι₁ ≫ hγ = k := by
    have hl : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ stdSimplex.δ (1 : Fin 3) =
        SSet.ι₁ ≫ A ◁ stdSimplex.δ (0 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd_assoc]
        have : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]) ≫
            stdSimplex.δ (1 : Fin 3) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) := by
          rw [SSet.const_comp, SSet.const_comp]; rfl
        exact this
    rw [← Category.assoc, hl, Category.assoc, ht₀, β.h₁]
  refine ⟨{ h := hγ, h₀ := hγ₀, h₁ := hγ₁, rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{w}))).hom_ext _ _ }, T, ht₂, ht₀, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dual of `exists_adjunctionUnitTransformation_of_isIso_source` + `isUnit_of_correspondence_triangle`:
given an interval correspondence `M` with `[IsIso M.target]`, a coCartesian left cylinder `F` for
`f`, and a Cartesian right cylinder `G` for `g`, there exist a counit `ε` of `f ⊣ g` and a prism
`T : D ⊗ Δ[2] ⟶ M.total` whose faces are `(g ▷ Δ[1]) ≫ F.hom`, `ε.h ≫ M.targetInclusion`, and
`G.hom`. -/
private theorem exists_counit_and_triangle_of_isIso_target
    {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) [IsIso M.target]
    (_hpCart : IsCartesianFibration M.projection) (hpCo : IsCocartesianFibration M.projection)
    {f : C ⟶ D} {g : D ⟶ C}
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hF : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F.hom))
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom)) :
    ∃ (ε : AdjunctionCounitTransformation f g) (T : D ⊗ (Δ[2] : SSet.{w}) ⟶ M.total),
      ε.IsCounit ∧
      D ◁ stdSimplex.δ (2 : Fin 3) ≫ T = g ▷ (Δ[1] : SSet.{w}) ≫ F.hom ∧
      D ◁ stdSimplex.δ (0 : Fin 3) ≫ T = ε.h ≫ M.targetInclusion ∧
      D ◁ stdSimplex.δ (1 : Fin 3) ≫ T = G.hom := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hOpCart : IsCartesianFibration M.opposite.projection :=
    M.isCartesianFibration_opposite_iff.2 hpCo
  have : IsIso M.opposite.source := by
    change IsIso (opFunctor.map M.target ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 1).hom)
    infer_instance
  let Fop : M.opposite.Cylinder (opFunctor.map f ≫ M.opposite.sourceInclusion)
      M.opposite.targetInclusion :=
    { hom := F.opposite.hom
      over := F.opposite.over
      atSource := by rw [F.opposite.atSource, Functor.map_comp, IntervalCorrespondence.opposite_sourceInclusion]
      atTarget := by rw [F.opposite.atTarget, IntervalCorrespondence.opposite_targetInclusion] }
  let Gop : M.opposite.Cylinder M.opposite.sourceInclusion
      (opFunctor.map g ≫ M.opposite.targetInclusion) :=
    { hom := G.opposite.hom
      over := G.opposite.over
      atSource := by rw [G.opposite.atSource, IntervalCorrespondence.opposite_sourceInclusion]
      atTarget := by rw [G.opposite.atTarget, Functor.map_comp, IntervalCorrespondence.opposite_targetInclusion] }
  have hFopCart : ∀ x : C.op _⦋0⦌,
      IsCartesianEdge M.opposite.projection (IntervalCorrespondence.intervalEdge x ≫ Fop.hom) := by
    intro x
    change IsCartesianEdge (IntervalCorrespondence.oppositeProjection M.projection)
      (IntervalCorrespondence.intervalEdge x ≫ F.opposite.hom)
    rw [F.opposite_edge]
    exact (IntervalCorrespondence.isCartesianEdge_oppositeProjection_iff M.projection _).2 (hF _)
  have hGopCocart : ∀ y : D.op _⦋0⦌,
      IsCocartesianEdge M.opposite.projection (IntervalCorrespondence.intervalEdge y ≫ Gop.hom) := by
    intro y
    change IsCocartesianEdge (IntervalCorrespondence.oppositeProjection M.projection)
      (IntervalCorrespondence.intervalEdge y ≫ G.opposite.hom)
    rw [G.opposite_edge]
    let eG := IntervalCorrespondence.intervalEdge (SSet.opObjEquiv y) ≫ G.hom
    have hG' : IsCartesianEdge M.projection eG := hG _
    -- `IsCocartesianEdge (oppositeProjection p) (opEdgeMap e)` is `IsCartesianEdge (opFunctor.map (oppositeProjection p)) (opEdgeMap (opEdgeMap e))`.
    have hEq : opFunctor.map (IntervalCorrespondence.oppositeProjection M.projection) =
        opFunctorCompOpFunctorIso.hom.app M.total ≫ M.projection ≫
          opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{w}) ≫
          opFunctor.map (stdSimplex.opIso ⦋1⦌).hom := by
      rw [IntervalCorrespondence.oppositeProjection, Functor.map_comp,
        ← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).hom)
      change (opFunctor ⋙ opFunctor).map M.projection = _
      exact ((opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{w})).eq_comp_inv).2
        (opFunctorCompOpFunctorIso.hom.naturality M.projection)
    have hEdgeEq : LeanFormalizations.Quasicategories.opEdgeMap
        (LeanFormalizations.Quasicategories.opEdgeMap eG) =
        eG ≫ opFunctorCompOpFunctorIso.inv.app M.total := by
      ext ⟨⟨n⟩⟩ : 1
      apply ConcreteCategory.hom_ext
      intro z
      change SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (eG.app (op ⦋n⦌)
        ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌)
          (SSet.opObjEquiv.symm ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌) z))))) =
        SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (eG.app (op ⦋n⦌) z))
      congr 3
      apply stdSimplex.ext
      intro j
      change Fin.rev (Fin.rev (z (Fin.rev (Fin.rev j)))) = z j
      simp only [Fin.rev_rev]
    change IsCartesianEdge (opFunctor.map (IntervalCorrespondence.oppositeProjection M.projection))
      (LeanFormalizations.Quasicategories.opEdgeMap (LeanFormalizations.Quasicategories.opEdgeMap eG))
    rw [hEq, hEdgeEq]
    have h1 : IsCartesianEdge (opFunctorCompOpFunctorIso.hom.app M.total ≫ M.projection)
        (eG ≫ opFunctorCompOpFunctorIso.inv.app M.total) := by
      have hiso := isCartesianEdge_of_isIso (opFunctorCompOpFunctorIso.hom.app M.total)
        (eG ≫ opFunctorCompOpFunctorIso.inv.app M.total)
      have h2 := isCartesianEdge_comp (opFunctorCompOpFunctorIso.hom.app M.total) M.projection
        (eG ≫ opFunctorCompOpFunctorIso.inv.app M.total) hiso
      rw [Category.assoc, Iso.inv_hom_id_app] at h2
      exact h2 (by simpa only [Functor.id_obj, Category.comp_id] using hG')
    exact isCartesianEdge_comp (opFunctorCompOpFunctorIso.hom.app M.total ≫ M.projection)
      (opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{w}) ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).hom)
      _ (by simpa only [Category.assoc] using h1) (isCartesianEdge_of_isIso _ _)
  obtain ⟨η, Top, hTop0, hTop1, _, hTop2⟩ :=
    exists_adjunctionUnitTransformation_of_isIso_source M.opposite hOpCart
      (opFunctor.map g) (opFunctor.map f) Gop Fop hFopCart
  have hηUnit : η.IsUnit :=
    isUnit_of_correspondence_triangle M.opposite hOpCart Gop hGopCocart Fop hFopCart
      η Top hTop0 hTop1 hTop2
  let ε : AdjunctionCounitTransformation f g := η.opCounit
  have hεCounit : ε.IsCounit := by
    unfold AdjunctionCounitTransformation.IsCounit
    rwa [opCounit_toOpUnit]
  let : PreservesLimits SSet.opFunctor.{w} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let prism2Iso : D.op ⊗ (Δ[2] : SSet.{w}) ≅ (D ⊗ Δ[2]).op :=
    whiskerLeftIso D.op (stdSimplex.opIso ⦋2⦌).symm ≪≫ (prodComparisonIso opFunctor D Δ[2]).symm
  let opFF := SSet.opEquivalence.fullyFaithfulFunctor
  let T : D ⊗ (Δ[2] : SSet.{w}) ⟶ M.total := opFF.preimage (prism2Iso.inv ≫ Top)
  have hT : opFunctor.map T = prism2Iso.inv ≫ Top := opFF.map_preimage _
  have hFaceNat (i : Fin 3) :
      (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (D ◁ stdSimplex.δ i) =
      (D.op ◁ stdSimplex.δ i.rev) ≫ prism2Iso.hom := by
    apply BinaryFan.IsLimit.hom_ext (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor D Δ[2])
    · change ((IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (D ◁ stdSimplex.δ i)) ≫
        opFunctor.map (fst D Δ[2]) =
        ((D.op ◁ stdSimplex.δ i.rev) ≫ prism2Iso.hom) ≫ opFunctor.map (fst D Δ[2])
      rw [Category.assoc, ← Functor.map_comp, whiskerLeft_fst, IntervalCorrespondence.oppositePrismIso_hom_fst]
      dsimp only [prism2Iso]
      have hfst : (prodComparisonIso opFunctor D Δ[2]).inv ≫ opFunctor.map (fst D Δ[2]) =
          fst D.op (Δ[2] : SSet.{w}).op :=
        (prodComparisonIso opFunctor D Δ[2]).inv_comp_eq.2
          (CartesianMonoidalCategory.prodComparison_fst opFunctor D Δ[2]).symm
      rw [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
        Category.assoc, hfst, whiskerLeft_fst, whiskerLeft_fst]
    · change ((IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (D ◁ stdSimplex.δ i)) ≫
        opFunctor.map (snd D Δ[2]) =
        ((D.op ◁ stdSimplex.δ i.rev) ≫ prism2Iso.hom) ≫ opFunctor.map (snd D Δ[2])
      rw [Category.assoc, ← Functor.map_comp, whiskerLeft_snd,
        Functor.map_comp, IntervalCorrespondence.oppositePrismIso_hom_snd_assoc]
      dsimp only [prism2Iso]
      have hsnd : (prodComparisonIso opFunctor D Δ[2]).inv ≫ opFunctor.map (snd D Δ[2]) =
          snd D.op (Δ[2] : SSet.{w}).op :=
        (prodComparisonIso opFunctor D Δ[2]).inv_comp_eq.2
          (CartesianMonoidalCategory.prodComparison_snd opFunctor D Δ[2]).symm
      rw [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
        Category.assoc, hsnd, whiskerLeft_snd, whiskerLeft_snd_assoc]
      have hδ := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{w}
        (SimplexCategory.δ i.rev)
      rw [SimplexCategory.rev_map_δ, Fin.rev_rev] at hδ
      exact congrArg (snd D.op Δ[1] ≫ ·) hδ.symm
  have hFaceEq (i : Fin 3) (rhs : D ⊗ (Δ[1] : SSet.{w}) ⟶ M.total)
      (hrhs : (D.op ◁ stdSimplex.δ i.rev) ≫ Top =
        (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map rhs) :
      D ◁ stdSimplex.δ i ≫ T = rhs := by
    apply opFF.map_injective
    apply (cancel_epi (IntervalCorrespondence.oppositePrismIso D).hom).1
    change (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (D ◁ stdSimplex.δ i ≫ T) =
      (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map rhs
    rw [Functor.map_comp, hT, ← Category.assoc, hFaceNat i, Category.assoc, Iso.hom_inv_id_assoc, hrhs]
  refine ⟨ε, T, hεCounit, ?_, ?_, ?_⟩
  · apply hFaceEq 2
    change (D.op ◁ stdSimplex.δ (0 : Fin 3)) ≫ Top = _
    rw [hTop0]
    change (opFunctor.map g ▷ Δ[1]) ≫ (IntervalCorrespondence.oppositePrismIso C).hom ≫
        opFunctor.map F.hom =
      (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (g ▷ Δ[1] ≫ F.hom)
    have hNat : (opFunctor.map g ▷ Δ[1]) ≫ (IntervalCorrespondence.oppositePrismIso C).hom =
        (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (g ▷ Δ[1]) := by
      apply BinaryFan.IsLimit.hom_ext (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor C Δ[1])
      · change ((opFunctor.map g ▷ Δ[1]) ≫ (IntervalCorrespondence.oppositePrismIso C).hom) ≫
          opFunctor.map (fst C Δ[1]) =
          ((IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (g ▷ Δ[1])) ≫
            opFunctor.map (fst C Δ[1])
        rw [Category.assoc, IntervalCorrespondence.oppositePrismIso_hom_fst, whiskerRight_fst,
          Category.assoc, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp,
          IntervalCorrespondence.oppositePrismIso_hom_fst_assoc]
      · change ((opFunctor.map g ▷ Δ[1]) ≫ (IntervalCorrespondence.oppositePrismIso C).hom) ≫
          opFunctor.map (snd C Δ[1]) =
          ((IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map (g ▷ Δ[1])) ≫
            opFunctor.map (snd C Δ[1])
        rw [Category.assoc, IntervalCorrespondence.oppositePrismIso_hom_snd, whiskerRight_snd_assoc,
          Category.assoc, ← Functor.map_comp, whiskerRight_snd,
          IntervalCorrespondence.oppositePrismIso_hom_snd]
    rw [Functor.map_comp, ← Category.assoc (opFunctor.map g ▷ Δ[1]), hNat, Category.assoc]
  · apply hFaceEq 0
    change (D.op ◁ stdSimplex.δ (2 : Fin 3)) ≫ Top = _
    rw [← hTop2, IntervalCorrespondence.opposite_sourceInclusion]
    have hμ : (Functor.Monoidal.μIso opFunctor D (Δ[1] : SSet.{w})).inv =
        (prodComparisonIso opFunctor D (Δ[1] : SSet.{w})).inv := by
      apply BinaryFan.IsLimit.hom_ext (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor D Δ[1])
      · change (Functor.Monoidal.μIso opFunctor D Δ[1]).inv ≫ opFunctor.map (fst D Δ[1]) =
          (prodComparisonIso opFunctor D Δ[1]).inv ≫ opFunctor.map (fst D Δ[1])
        have h2 : (prodComparisonIso opFunctor D Δ[1]).inv ≫ opFunctor.map (fst D Δ[1]) =
            fst D.op (Δ[1] : SSet.{w}).op :=
          (prodComparisonIso opFunctor D Δ[1]).inv_comp_eq.2
            (CartesianMonoidalCategory.prodComparison_fst opFunctor D Δ[1]).symm
        rw [h2]; rfl
      · change (Functor.Monoidal.μIso opFunctor D Δ[1]).inv ≫ opFunctor.map (snd D Δ[1]) =
          (prodComparisonIso opFunctor D Δ[1]).inv ≫ opFunctor.map (snd D Δ[1])
        have h2 : (prodComparisonIso opFunctor D Δ[1]).inv ≫ opFunctor.map (snd D Δ[1]) =
            snd D.op (Δ[1] : SSet.{w}).op :=
          (prodComparisonIso opFunctor D Δ[1]).inv_comp_eq.2
            (CartesianMonoidalCategory.prodComparison_snd opFunctor D Δ[1]).symm
        rw [h2]; rfl
    have hε : η.h = (IntervalCorrespondence.oppositePrismIso D).hom ≫ opFunctor.map ε.h := by
      have h := congrArg SSet.RelativeMorphism.Homotopy.h (opCounit_toOpUnit η)
      rw [← h]
      change (D.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
          (Functor.Monoidal.μIso opFunctor D Δ[1]).inv ≫ opFunctor.map ε.h =
        ((D.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ (prodComparisonIso opFunctor D Δ[1]).inv) ≫
          opFunctor.map ε.h
      rw [hμ, Category.assoc]
    rw [hε, Category.assoc, ← Functor.map_comp]
  · apply hFaceEq 1
    change (D.op ◁ stdSimplex.δ (1 : Fin 3)) ≫ Top = _
    exact hTop1

private theorem eqToIso_overcategory_proj {Y : SSet.{w}} {p q : (Δ[0] : SSet.{w}) ⟶ Y}
    (h : p = q) :
    (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection p := by
  subst h; simp

set_option backward.isDefEq.respectTransparency false in
private theorem isUnit_of_retracted_equiv
    {C D C' D' : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    {s : C' ⟶ C} {a : C ⟶ C'} (hsa : s ≫ a = 𝟙 C') (ha : SSet.categoricalEquivalences a)
    {b : D' ⟶ D} (hb : SSet.categoricalEquivalences b)
    {f' : C' ⟶ D'} {g' : D' ⟶ C'} (hf' : f' ≫ b = s ≫ f) (hg' : g' = b ≫ g ≫ a)
    (η' : AdjunctionUnitTransformation f' g')
    (hEdge : ∀ x' : C' _⦋0⦌,
      (η'.component x').edge = ((η.component (s.app (op ⦋0⦌) x')).map a).edge) :
    η'.IsUnit := by
  let H := SimplicialGeometricHomotopyCategory.{w}
  have hMapEquiv {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
      (q : A ⟶ B) (hq : SSet.categoricalEquivalences q) (x y : A _⦋0⦌) :
      IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl) := by
    have hgeom := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).2 hq
    have hff := ((SimplicialMap.isGeometricEquivalence_iff q).1 hgeom).1
    have : IsIso ((SimplicialMap.homotopyEnrichedFunctor q).map
        (SimplicialMap.homotopyEnrichmentVertex A x)
        (SimplicialMap.homotopyEnrichmentVertex A y)) := hff _ _
    rw [homotopyHomMap_normalize]
    infer_instance
  have hMapIsoTransport {A B : SSet.{w}} (q : A ⟶ B) {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
      (hx : q.app (op ⦋0⦌) x = x') (hy : q.app (op ⦋0⦌) y = y')
      (h : IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl)) :
      IsIso (homotopyHomMap q hx hy) := by
    subst hx hy; exact h
  have hpreAux {E : SSet.{w}} {p q p' q' z z' : E _⦋0⦌}
      (hp : p = p') (hq : q = q') (hz : z = z')
      (e₁ : SSet.Edge p q) (e₂ : SSet.Edge p' q') (he : e₁.edge = e₂.edge) :
      eHomWhiskerRight H (eEdge e₁) (eVertex E z) ≫ eqToHom (by subst hp hz; rfl) =
      eqToHom (by subst hq hz; rfl) ≫ eHomWhiskerRight H (eEdge e₂) (eVertex E z') := by
    subst hp hq hz
    have : e₁ = e₂ := Edge.ext he
    subst this
    simp
  refine η'.isUnit_iff_isIso_geometricHomMap.2 fun x' y' ↦ ?_
  let x₁ := s.app (op ⦋0⦌) x'
  let y₁ := b.app (op ⦋0⦌) y'
  have h₁ : IsIso (η.geometricHomMap x₁ y₁) := η.isIso_geometricHomMap hη x₁ y₁
  have hsrc : a.app (op ⦋0⦌) x₁ = x' := by
    change (s ≫ a).app (op ⦋0⦌) x' = x'
    rw [hsa]; rfl
  have hmid : b.app (op ⦋0⦌) (f'.app (op ⦋0⦌) x') = f.app (op ⦋0⦌) x₁ := by
    change (f' ≫ b).app (op ⦋0⦌) x' = (s ≫ f).app (op ⦋0⦌) x'
    rw [hf']
  have htgt : a.app (op ⦋0⦌) (g.app (op ⦋0⦌) y₁) = g'.app (op ⦋0⦌) y' := by
    change (b ≫ g ≫ a).app (op ⦋0⦌) y' = g'.app (op ⦋0⦌) y'
    rw [← hg']
  have hEqEnd : a.app (op ⦋0⦌) ((f ≫ g).app (op ⦋0⦌) x₁) = (f' ≫ g').app (op ⦋0⦌) x' := by
    change (s ≫ f ≫ g ≫ a).app (op ⦋0⦌) x' = (f' ≫ g').app (op ⦋0⦌) x'
    rw [hg', ← Category.assoc, ← hf', Category.assoc]
  have hIsoB : IsIso (homotopyHomMap b (x := f'.app (op ⦋0⦌) x') (y := y') hmid rfl) :=
    hMapIsoTransport b hmid rfl (hMapEquiv b hb (f'.app (op ⦋0⦌) x') y')
  have hIsoA : IsIso (homotopyHomMap a (x := x₁) (y := g.app (op ⦋0⦌) y₁) hsrc htgt) :=
    hMapIsoTransport a hsrc htgt (hMapEquiv a ha x₁ (g.app (op ⦋0⦌) y₁))
  have hMapEqToHom {A B : SSet.{w}} (q : A ⟶ B) {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
      (hx : q.app (op ⦋0⦌) x = x') (hy : q.app (op ⦋0⦌) y = y') :
      homotopyHomMap q hx hy = homotopyHomMap q (x := x) (y := y) rfl rfl ≫
        eqToHom (by subst hx hy; rfl) := by
    subst hx hy; simp
  have hcomp1 : homotopyHomMap b (x := f'.app (op ⦋0⦌) x') (y := y') hmid rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x₁) (y := y₁) rfl rfl ≫
      homotopyHomMap a (x := (f ≫ g).app (op ⦋0⦌) x₁) (y := g.app (op ⦋0⦌) y₁) hEqEnd htgt =
      homotopyHomMap g' (x := f'.app (op ⦋0⦌) x') (y := y') rfl rfl := by
    rw [← Category.assoc]
    have hmid' : (b ≫ g).app (op ⦋0⦌) (f'.app (op ⦋0⦌) x') = (f ≫ g).app (op ⦋0⦌) x₁ :=
      congrArg (g.app (op ⦋0⦌)) hmid
    have hc1 := homotopyHomMap_comp b g (b ≫ g) rfl hmid rfl rfl rfl hmid' rfl
      (x := f'.app (op ⦋0⦌) x') (y := y')
    rw [hc1]
    exact homotopyHomMap_comp (b ≫ g) a g' (by rw [hg', Category.assoc]) hmid' rfl hEqEnd htgt rfl rfl
  have hSquare :
      homotopyHomMap b hmid rfl ≫ η.geometricHomMap x₁ y₁ ≫ homotopyHomMap a hsrc htgt =
      η'.geometricHomMap x' y' := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq,
      AdjunctionUnitTransformation.geometricHomMap_eq, ← hcomp1]
    simp only [Category.assoc]
    congr 1; congr 1
    rw [hMapEqToHom a hsrc htgt, ← Category.assoc]
    change (eHomWhiskerRight H (eEdge (η.component x₁)) (eVertex C (g.app (op ⦋0⦌) y₁)) ≫
        homotopyHomMap a (x := x₁) (y := g.app (op ⦋0⦌) y₁) rfl rfl) ≫ _ =
      homotopyHomMap a hEqEnd htgt ≫
        eHomWhiskerRight H (eEdge (η'.component x')) (eVertex C' (g'.app (op ⦋0⦌) y'))
    have hpre0 : eHomWhiskerRight H (eEdge (η.component x₁)) (eVertex C (g.app (op ⦋0⦌) y₁)) ≫
        homotopyHomMap a (x := x₁) (y := g.app (op ⦋0⦌) y₁) rfl rfl =
      homotopyHomMap a (x := (f ≫ g).app (op ⦋0⦌) x₁) (y := g.app (op ⦋0⦌) y₁) rfl rfl ≫
        eHomWhiskerRight H (eEdge ((η.component x₁).map a))
          (eVertex C' (a.app (op ⦋0⦌) (g.app (op ⦋0⦌) y₁))) :=
      preHom_map a (η.component x₁) (g.app (op ⦋0⦌) y₁)
    rw [hpre0, Category.assoc, hMapEqToHom a hEqEnd htgt, Category.assoc]
    congr 1
    exact hpreAux hsrc hEqEnd htgt _ _ (hEdge x').symm
  rw [← hSquare]
  infer_instance

private theorem face_prism_comm {A : SSet.{w}} (σ : (Δ[1] : SSet.{w}) ⟶ A) (k : Fin 3) :
    ((stdSimplex.δ k ▷ (Δ[1] : SSet.{w})) ≫ (β_ (Δ[2] : SSet.{w}) Δ[1]).hom) ≫ (σ ▷ Δ[2]) =
    ((β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ (σ ▷ Δ[1])) ≫ (A ◁ stdSimplex.δ k) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem lift_braid_whisker {A : SSet.{w}} (σ : (Δ[1] : SSet.{w}) ⟶ A) (j : Fin 2) :
    (lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      (β_ (Δ[1] : SSet.{w}) Δ[1]).hom) ≫ (σ ▷ Δ[1]) =
    IntervalCorrespondence.intervalEdge (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem opUnit_h_whisker {C D C' D' : SSet.{w}}
    {f : C ⟶ D} {g : D ⟶ C} (ε : AdjunctionCounitTransformation f g)
    {f' : C' ⟶ D'} {g' : D' ⟶ C'} (ε' : AdjunctionCounitTransformation f' g')
    (s : D' ⟶ D) (a : D ⟶ D') (hh : ε'.h = (s ▷ Δ[1]) ≫ ε.h ≫ a) :
    ε'.toOpUnit.h = (opFunctor.map s ▷ Δ[1]) ≫ ε.toOpUnit.h ≫ opFunctor.map a := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro z
  dsimp only [AdjunctionCounitTransformation.toOpUnit]
  rw [hh]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory `Y` with a final object and pullbacks, for every vertex `U` of `Y`, the
forgetful projection `π_U : Y_{/U} ⟶ Y` admits a right adjoint `pUpper₀ : Y ⟶ Y_{/U}` and a counit
`ε₀ : pUpper₀ ≫ π_U ⟶ 𝟙 Y` whose counit naturality square `ε₀.counitSquare u` is a pullback square
in `Y` for every morphism `u : Δ[1] ⟶ Y`. -/
theorem exists_slicePullback_counit_pullbackSquare {Y : SSet.{w}} [Y.Quasicategory]
    (hFin : ∃ t : Y _⦋0⦌, IsFinal Y t) (hY : IsCartesianFibration (arrowEndpoint Y 1))
    (U : Y _⦋0⦌) :
    ∃ (pUpper₀ : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{w}) ⟶ Y))
      (ε₀ : AdjunctionCounitTransformation (simplicialOvercategoryProjection (SSet.const U)) pUpper₀),
      ε₀.IsCounit ∧ ∀ u : (Δ[1] : SSet.{w}) ⟶ Y, IsPullbackSquare (ε₀.counitSquare u) := by
  obtain ⟨t, ht⟩ := hFin
  obtain ⟨htTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨eU₀, -⟩ := exists_edge_of_homotopyCategory_hom (htTerm.from (HomotopyCategory.mk U))
  let eU : SSet.Edge U t := eU₀.ofEq (Equiv.apply_symm_apply _ U) (Equiv.apply_symm_apply _ t)
  let e : (Δ[1] : SSet.{w}) ⟶ Y := SSet.yonedaEquiv.symm eU.edge
  have he0 : edgeEndpointPoint e 0 = SSet.const U := by
    rw [edgeEndpointPoint_zero, eU.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have he1 : edgeEndpointPoint e 1 = SSet.const t := by
    rw [edgeEndpointPoint_one, eU.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let p := arrowEndpoint Y 1
  let pb := IsPullback.of_hasPullback p e
  have hMcart : IsCartesianFibration (pullback.snd p e) := isCartesianFibration_of_isPullback pb hY
  have hMco : IsCocartesianFibration (pullback.snd p e) :=
    (hY.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback).1
      (isCocartesianFibration_arrowEndpoint_one Y) e
  let a₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0)
  let a₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1)
  let i₀ := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv
  let i₁ := (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv
  let C := simplicialOvercategory (edgeEndpointPoint e 0)
  let D := pullback p (edgeEndpointPoint e 1)
  let : C.Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration (pullback.snd p (edgeEndpointPoint e 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (edgeEndpointPoint e 1)) hY).innerFibration
  let : D.Quasicategory := quasicategory_of_innerFibration (pullback.snd p (edgeEndpointPoint e 1))
  let M : IntervalCorrespondence C D :=
    { total := pullback p e
      projection := pullback.snd p e
      source := a₀ ≫ i₀
      target := i₁
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) (MorphismProperty.of_isIso _ _)
      targetEquivalence := MorphismProperty.of_isIso _ _ }
  have : IsIso M.target := inferInstanceAs (IsIso i₁)
  -- Strict section `k : C ⟶ simplicialOvercategory e` of the trivial Kan fibration `overEdgeToSource e`.
  have hSrcTriv : trivialKanFibrations (overEdgeToSource e) := trivialKanFibrations_overEdgeToSource e
  have hSrcRlp : (MorphismProperty.monomorphisms SSet.{w}).rlp (overEdgeToSource e) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hSrcTriv
  let sqK : CommSq (initial.to (simplicialOvercategory e)) (initial.to C)
      (overEdgeToSource e) (𝟙 C) := ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨k, -, hk⟩⟩ :=
    (hSrcRlp (initial.to C) (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sqK
  let L : C ⟶ D := k ≫ overEdgeToTarget e ≫ a₁
  let Hhom : C ⊗ (Δ[1] : SSet.{w}) ⟶ pullback p e :=
    pullback.lift (arrowsOfOverEdge k) (snd C Δ[1]) (arrowsOfOverEdge_over k)
  have hHface (j : Fin 2) (δ : (Δ[0] : SSet.{w}) ⟶ Δ[1])
      (hδ : δ = SSet.const (stdSimplex.obj₀Equiv.symm j)) (h : δ ≫ e = edgeEndpointPoint e j) :
      IntervalCorrespondence.intervalFace C j ≫ Hhom =
        (k ≫ simplicialOvercategoryRestrict δ h) ≫
          overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e j) ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e j).inv ≫ pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, arrowsOfOverEdge_face k j δ hδ h]
      simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
      rfl
    · rw [Category.assoc, pullback.lift_snd, lift_snd]
      simp only [Category.assoc, pullback.condition, SSet.comp_const]
  let F : M.Cylinder M.sourceInclusion (L ≫ M.targetInclusion) :=
    { hom := Hhom
      over := pullback.lift_snd _ _ _
      atSource := by
        have h₀ := hHface 0 (stdSimplex.δ 1) stdSimplex.δ_one_eq_const (edgeVertex_δ_one e)
        change _ = (a₀ ≫ i₀) ≫ pullback.fst _ _
        change _ = (k ≫ overEdgeToSource e) ≫ a₀ ≫ i₀ ≫ pullback.fst _ _ at h₀
        simpa only [hk, Category.id_comp, Category.assoc] using h₀
      atTarget := by
        have h₁ := hHface 1 (stdSimplex.δ 0) stdSimplex.δ_zero_eq_const (edgeVertex_δ_zero e)
        change _ = L ≫ i₁ ≫ pullback.fst _ _
        change _ = (k ≫ overEdgeToTarget e) ≫ a₁ ≫ i₁ ≫ pullback.fst _ _ at h₁
        simpa only [L, Category.assoc] using h₁ }
  have hFcocart : ∀ x : C _⦋0⦌,
      IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F.hom) := by
    intro x
    apply isCocartesianEdge_of_isPullback pb
    rw [Category.assoc, pullback.lift_fst]
    obtain ⟨y, hy⟩ := arrowsOfOverEdge_source_const k x
    exact isCocartesianEdge_arrowTarget_of_source_const _ y ((Category.assoc _ _ _).trans hy)
  obtain ⟨R, G, hGcart⟩ := M.exists_isAssociatedRight hMcart
  obtain ⟨ε₁, T, hε₁, hT2, hT0, hT1⟩ :=
    exists_counit_and_triangle_of_isIso_target M hMcart hMco F hFcocart G hGcart
  -- Project `T` to `Y` via `pullback.fst p e ≫ arrowEndpoint Y 0`.
  let arrSrc : D ⟶ Y := pullback.fst p (edgeEndpointPoint e 1) ≫ arrowEndpoint Y 0
  have hTgtProj : M.targetInclusion ≫ pullback.fst p e ≫ arrowEndpoint Y 0 = arrSrc := by
    change (i₁ ≫ pullback.fst _ _) ≫ pullback.fst p e ≫ arrowEndpoint Y 0 = _
    rw [Category.assoc, ← Category.assoc (pullback.fst _ _),
      ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, ← Category.assoc i₁,
      Iso.inv_hom_id_assoc]
  -- Show `ε₁.counitSquare σ ≫ arrSrc` is a pullback square in `Y` for every `σ : Δ[1] ⟶ D`.
  have hSq₁ : ∀ σ : (Δ[1] : SSet.{w}) ⟶ D, IsPullbackSquare (ε₁.counitSquare σ ≫ arrSrc) := by
    intro σ
    let prism : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ Y :=
      (β_ (Δ[2] : SSet.{w}) Δ[1]).hom ≫ (σ ▷ Δ[2]) ≫ T ≫ pullback.fst p e ≫ arrowEndpoint Y 0
    have hRight : rightSquareInclusion ≫ prism = ε₁.counitSquare σ ≫ arrSrc := by
      dsimp only [prism, rightSquareInclusion, AdjunctionCounitTransformation.counitSquare]
      change (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm σ 0, Category.assoc, Category.assoc,
        ← Category.assoc (D ◁ stdSimplex.δ 0), hT0, Category.assoc, hTgtProj]
      simp only [Category.assoc]
    have hLeft : leftSquareInclusion ≫ prism =
        (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ ((σ ≫ R) ▷ Δ[1]) ≫
          F.hom ≫ pullback.fst p e ≫ arrowEndpoint Y 0 := by
      dsimp only [prism, leftSquareInclusion]
      change (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm σ 2, Category.assoc, Category.assoc,
        ← Category.assoc (D ◁ stdSimplex.δ 2), hT2, Category.assoc, ← comp_whiskerRight_assoc]
    have hOuter : outerSquareInclusion ≫ prism =
        (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ (σ ▷ Δ[1]) ≫
          G.hom ≫ pullback.fst p e ≫ arrowEndpoint Y 0 := by
      dsimp only [prism, outerSquareInclusion]
      change (stdSimplex.δ (1 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm σ 1, Category.assoc, Category.assoc,
        ← Category.assoc (D ◁ stdSimplex.δ 1), hT1]
    have hLeftIso (j : Fin 2) :
        IsEquivalenceEdge (lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          leftSquareInclusion ≫ prism) := by
      rw [hLeft]
      have hL' : lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ ((σ ≫ R) ▷ Δ[1]) ≫
            F.hom ≫ pullback.fst p e ≫ arrowEndpoint Y 0 =
          IntervalCorrespondence.intervalEdge ((σ ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ≫
            arrowsOfOverEdge k ≫ arrowEndpoint Y 0 := by
        rw [← Category.assoc, ← Category.assoc, lift_braid_whisker (σ ≫ R) j]
        change _ ≫ pullback.lift (arrowsOfOverEdge k) _ _ ≫ pullback.fst p e ≫ arrowEndpoint Y 0 = _
        rw [pullback.lift_fst_assoc]
      rw [hL']
      obtain ⟨y, hy⟩ := arrowsOfOverEdge_source_const k ((σ ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      rw [hy]
      have hσ : (Edge.id y).edge = SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{w}) ⟶ Y) := by
        change Y.map (SimplexCategory.σ 0).op y = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
        congr 3; ext r; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      exact isIso_homMk_of_edge_eq (Edge.id y) (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const y))) hσ
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hOuterPb : IsPullbackSquare (outerSquareInclusion ≫ prism) := by
      rw [hOuter]
      let sqArr : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj Y :=
        (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ (σ ▷ Δ[1]) ≫ G.hom ≫ pullback.fst p e
      have hsq := isPullbackSquare_source_of_isCartesianEdge_sides (s := sqArr) (fun b ↦ ?_) ?_
      · simpa only [sqArr, Category.assoc] using hsq
      · have hb : lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ sqArr =
            IntervalCorrespondence.intervalEdge (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) ≫
              G.hom ≫ pullback.fst p e := by
          dsimp only [sqArr]
          rw [← Category.assoc, ← Category.assoc, lift_braid_whisker σ b]
        rw [hb, ← Category.assoc]
        exact (hY.isCartesianEdge_iff_of_isPullback pb _).1 (hGcart _)
      · have htgt : sqArr ≫ p = fst (Δ[1] : SSet.{w}) Δ[1] ≫ e := by
          dsimp only [sqArr]
          rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
            ← Category.assoc G.hom, G.over, whiskerRight_snd_assoc, braiding_hom_snd_assoc]
        rw [htgt]
        let w : (Δ[0] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj Y := curry (fst _ _ ≫ e)
        have hw : curry (fst (Δ[1] : SSet.{w}) Δ[1] ≫ e) = SSet.const (SSet.yonedaEquiv w) := by
          have h₁ : curry (fst (Δ[1] : SSet.{w}) Δ[1] ≫ e) =
              stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w}) ≫ w := by
            rw [← curry_natural_left]; simp
          rw [h₁, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})),
            ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        rw [← uncurry_curry (fst (Δ[1] : SSet.{w}) Δ[1] ≫ e),
          ← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hw]
        have : InnerFibration p := arrowTarget_innerFibration
        exact isPCartesianEdge_const _ _
    rw [← hRight]
    exact isPullbackSquare_right_of_isEquivalence_left prism (hLeftIso 0) (hLeftIso 1) hOuterPb
  -- Now transport across the final slice equivalence `Y ≃ D` and `C = Y_{/U}`.
  have hFinTriv : trivialKanFibrations (simplicialOvercategoryProjection (edgeEndpointPoint e 1)) := by
    rw [he1]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hFinRlp : (MorphismProperty.monomorphisms SSet.{w}).rlp
      (simplicialOvercategoryProjection (edgeEndpointPoint e 1)) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hFinTriv
  let sqSt : CommSq (initial.to _) (initial.to Y)
      (simplicialOvercategoryProjection (edgeEndpointPoint e 1)) (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨st, -, hst⟩⟩ :=
    (hFinRlp (initial.to Y) (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sqSt
  let s₁ : Y ⟶ D := st ≫ a₁
  have hs₁ : s₁ ≫ arrSrc = 𝟙 Y := by
    dsimp only [s₁, arrSrc, a₁]
    rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, hst]
  have hLproj : L ≫ arrSrc = simplicialOvercategoryProjection (edgeEndpointPoint e 0) := by
    dsimp only [L, arrSrc, a₁]
    rw [Category.assoc, Category.assoc, overcategoryToFixedTargetArrowFiber_source]
    change k ≫ (overEdgeToTarget e ≫ simplicialOvercategoryProjection _) = _
    rw [overEdgeToTarget, simplicialOvercategoryRestrict_projection]
    have hS : overEdgeToSource e ≫ simplicialOvercategoryProjection (edgeEndpointPoint e 0) =
        simplicialOvercategoryProjection e := by
      rw [overEdgeToSource, simplicialOvercategoryRestrict_projection]
    rw [← hS, ← Category.assoc, hk, Category.id_comp]
  have hArrSrcEq : SSet.categoricalEquivalences arrSrc := by
    have hπt : SSet.categoricalEquivalences (simplicialOvercategoryProjection (edgeEndpointPoint e 1)) :=
      categoricalEquivalence_of_rlp_monomorphisms hFinRlp
    have ha₁Eq : SSet.categoricalEquivalences a₁ :=
      categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
    have hcomp : a₁ ≫ arrSrc = simplicialOvercategoryProjection (edgeEndpointPoint e 1) :=
      overcategoryToFixedTargetArrowFiber_source _
    exact SSet.categoricalEquivalences.of_precomp a₁ arrSrc ha₁Eq (hcomp.symm ▸ hπt)
  let eqC : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{w}) ⟶ Y) ≅ C :=
    eqToIso (congrArg simplicialOvercategory he0.symm)
  have heqC_proj : eqC.hom ≫ simplicialOvercategoryProjection (edgeEndpointPoint e 0) =
      simplicialOvercategoryProjection (SSet.const U) :=
    eqToIso_overcategory_proj he0.symm
  let pUpper₀ : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{w}) ⟶ Y) :=
    s₁ ≫ R ≫ eqC.inv
  let ε₀ : AdjunctionCounitTransformation (simplicialOvercategoryProjection (SSet.const U)) pUpper₀ :=
    { h := (s₁ ▷ Δ[1]) ≫ ε₁.h ≫ arrSrc
      h₀ := by
        have hι₀ : (SSet.ι₀ : Y ⟶ Y ⊗ Δ[1]) ≫ (s₁ ▷ Δ[1]) = s₁ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        change SSet.ι₀ ≫ (s₁ ▷ Δ[1]) ≫ ε₁.h ≫ arrSrc = pUpper₀ ≫ _
        rw [← Category.assoc, hι₀, Category.assoc, ← Category.assoc SSet.ι₀, ε₁.h₀,
          Category.assoc, Category.assoc, hLproj, ← heqC_proj]
        dsimp only [pUpper₀]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rfl
      h₁ := by
        have hι₁ : (SSet.ι₁ : Y ⟶ Y ⊗ Δ[1]) ≫ (s₁ ▷ Δ[1]) = s₁ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        change SSet.ι₁ ≫ (s₁ ▷ Δ[1]) ≫ ε₁.h ≫ arrSrc = 𝟙 Y
        rw [← Category.assoc, hι₁, Category.assoc, ← Category.assoc SSet.ι₁, ε₁.h₁,
          Category.id_comp, hs₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := Y)).isInitialObj
        (tensorRight (Δ[1] : SSet.{w}))).hom_ext _ _ }
  refine ⟨pUpper₀, ε₀, ?_, ?_⟩
  · -- Prove `ε₀.IsCounit`, i.e., `ε₀.toOpUnit.IsUnit`.
    let : Y.op.Quasicategory := quasicategory_op
    let : C.op.Quasicategory := quasicategory_op
    let : D.op.Quasicategory := quasicategory_op
    let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{w}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{w}) ⟶ Y)).op.Quasicategory :=
      quasicategory_op
    unfold AdjunctionCounitTransformation.IsCounit
    have hProjComp : eqC.hom ≫ L ≫ arrSrc = simplicialOvercategoryProjection (SSet.const U) := by
      rw [hLproj, heqC_proj]
    have hPUpperComp : pUpper₀ ≫ eqC.hom = s₁ ≫ R := by
      dsimp only [pUpper₀]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply isUnit_of_retracted_equiv ε₁.toOpUnit hε₁
      (s := opFunctor.map s₁) (a := opFunctor.map arrSrc)
      (by rw [← Functor.map_comp, hs₁, CategoryTheory.Functor.map_id])
      ((categoricalEquivalences_op_iff arrSrc).2 hArrSrcEq)
      (b := opFunctor.map eqC.hom) (MorphismProperty.of_isIso _ _)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hPUpperComp])
      (by rw [← Functor.map_comp, ← Functor.map_comp, hProjComp])
    intro y'
    apply SSet.yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda,
      opUnit_h_whisker ε₁ ε₀ s₁ arrSrc rfl, ← Category.assoc, ← Category.assoc]
    congr 1; congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · intro u
    have hsq : ε₀.counitSquare u = ε₁.counitSquare (u ≫ s₁) ≫ arrSrc := by
      dsimp only [AdjunctionCounitTransformation.counitSquare, ε₀]
      rw [← comp_whiskerRight_assoc, Category.assoc]
      simp only [Category.assoc]
    rw [hsq]
    exact hSq₁ (u ≫ s₁)

set_option backward.isDefEq.respectTransparency false in
/-- Forward direction of HTT Proposition 6.3.5.11: every étale geometric morphism `f` of ∞-topoi
admits a left adjoint `fLower` to `f.inverseImage` and a counit `ε` of `fLower ⊣ f.inverseImage`
such that `fLower` is conservative and `ε` satisfies the push-pull formula. -/
theorem GeometricMorphism.IsEtale.exists_pushPull {X Y : SSet.{max (u + 1) v}}
    {f : GeometricMorphism.{u, v} X Y} (hf : f.IsEtale) :
    letI : Y.Quasicategory := f.targetTopos.quasicategory
    ∃ (fLower : X ⟶ Y) (ε : AdjunctionCounitTransformation fLower f.inverseImage),
      ε.IsCounit ∧ IsConservative fLower ∧ SatisfiesPushPullFormula ε := by
  have : X.Quasicategory := f.sourceTopos.quasicategory
  have : Y.Quasicategory := f.targetTopos.quasicategory
  obtain ⟨U, e, pUpper, pPush, he, hAdjU, hAdjP, hPush⟩ := hf
  let YU := simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y)
  let : YU.Quasicategory := quasicategory_simplicialOvercategory _
  let πU : YU ⟶ Y := simplicialOvercategoryProjection (SSet.const U)
  obtain ⟨pUpper₀, ε₀, hε₀, hε₀Pb⟩ := exists_slicePullback_counit_pullbackSquare
    f.targetTopos.exists_isFinal f.targetTopos.isCartesianFibration_arrowTarget U
  have hAdjU₀ : IsQuasicategoryLeftAdjoint πU pUpper₀ :=
    (isQuasicategoryLeftAdjoint_iff_exists_counitTransformation πU pUpper₀).2 ⟨ε₀, hε₀⟩
  obtain ⟨eInv, he1, he2⟩ := exists_homotopyInverse he
  have hAdjInv : IsQuasicategoryLeftAdjoint eInv e :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id he2 he1
  have hAdjComp : IsQuasicategoryLeftAdjoint (pUpper ≫ eInv) (e ≫ pPush) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjP hAdjInv
  have hAdjF' : IsQuasicategoryLeftAdjoint f.inverseImage (e ≫ pPush) :=
    f.adjunction.of_areHomotopic_right hPush
  have hInvEq : AreHomotopic f.inverseImage (pUpper ≫ eInv) :=
    hAdjF'.areHomotopic_leftAdjoint hAdjComp
  have hInvE : AreHomotopic (f.inverseImage ≫ e) pUpper₀ := by
    have h1 : AreHomotopic (f.inverseImage ≫ e) ((pUpper ≫ eInv) ≫ e) := hInvEq.comp_right e
    have h2 : AreHomotopic (pUpper ≫ eInv ≫ e) (pUpper ≫ 𝟙 YU) := he2.comp_left pUpper
    rw [Category.comp_id] at h2
    have h3 : AreHomotopic pUpper pUpper₀ := hAdjU.areHomotopic_rightAdjoint hAdjU₀
    exact (h1.trans (by simpa only [Category.assoc] using h2)).trans h3
  obtain ⟨β, hβ⟩ := hInvE.exists_homotopy
  let fLower : X ⟶ Y := e ≫ πU
  let α : SSet.Homotopy (f.inverseImage ≫ fLower) (pUpper₀ ≫ πU) :=
    { h := β.h ≫ πU
      h₀ := by change SSet.ι₀ ≫ β.h ≫ πU = f.inverseImage ≫ e ≫ πU; rw [← Category.assoc, β.h₀, Category.assoc]
      h₁ := by change SSet.ι₁ ≫ β.h ≫ πU = pUpper₀ ≫ πU; rw [← Category.assoc, β.h₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := Y)).isInitialObj
        (tensorRight (Δ[1] : SSet.{max (u + 1) v}))).hom_ext _ _ }
  have hα : ∀ y : Y _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y)) := by
    intro y
    have heq : Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y =
        (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y).map πU := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        simplicialHomotopy_component_yoneda, Category.assoc]
    rw [heq]
    have : IsIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y)) := hβ y
    exact Functor.map_isIso (mapHomotopyCategory πU)
      (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y))
  obtain ⟨εRaw, T, hT2, hT0, hT1⟩ := exists_comp_homotopies_prism α ε₀
  let ε : AdjunctionCounitTransformation fLower f.inverseImage := εRaw
  -- Show `ε.IsCounit` by comparing `ε.toOpUnit.geometricHomMap` with `ε₀.toOpUnit.geometricHomMap`.
  have hεCounit : ε.IsCounit := by
    let : X.op.Quasicategory := quasicategory_op
    let : Y.op.Quasicategory := quasicategory_op
    let : YU.op.Quasicategory := quasicategory_op
    let H := SimplicialGeometricHomotopyCategory.{max (u + 1) v}
    unfold AdjunctionCounitTransformation.IsCounit
    refine ε.toOpUnit.isUnit_iff_isIso_geometricHomMap.2 fun y' x' ↦ ?_
    let y := SSet.opObjEquiv y'
    let βop : SSet.Homotopy (opFunctor.map pUpper₀) (opFunctor.map (f.inverseImage ≫ e)) :=
      { h := (Y.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
            (Functor.Monoidal.μIso opFunctor Y (Δ[1] : SSet.{max (u + 1) v})).inv ≫
            opFunctor.map β.h
        h₀ := by
          ext ⟨⟨n⟩⟩ : 1; apply ConcreteCategory.hom_ext; intro z
          change SSet.opObjEquiv.symm ((SSet.ι₁ ≫ β.h).app (op ⦋n⦌) (SSet.opObjEquiv z)) = _
          rw [β.h₁]; rfl
        h₁ := by
          ext ⟨⟨n⟩⟩ : 1; apply ConcreteCategory.hom_ext; intro z
          change SSet.opObjEquiv.symm ((SSet.ι₀ ≫ β.h).app (op ⦋n⦌) (SSet.opObjEquiv z)) = _
          rw [β.h₀]; rfl
        rel := ((SSet.Subcomplex.isInitialBot (X := Y.op)).isInitialObj
          (tensorRight (Δ[1] : SSet.{max (u + 1) v}))).hom_ext _ _ }
    let eβ := Edge.ofSimplicialObjectHomotopy βop.toSimplicialObjectHomotopy y'
    have heβEq : eβ.edge = (opEdge (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda]
      change _ = SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm _)
      have hop1 : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
          (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y).edge) =
          (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map
            (SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y).edge) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap,
          Equiv.apply_symm_apply]
      rw [hop1, simplicialHomotopy_component_yoneda]
      ext ⟨⟨n⟩⟩ : 1; apply ConcreteCategory.hom_ext; intro z
      rfl
    have hIsoβ : IsIso (homMk eβ) := by
      obtain ⟨invData⟩ := (isIso_homMk_iff_nonempty_invStruct
        (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y)).1 (hβ y)
      have hop : IsIso (homMk (opEdge (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y))) :=
        (isIso_homMk_iff_nonempty_invStruct _).2
          ⟨{ inv := opEdge invData.inv
             homInvId := opEdge_id _ ▸ opCompStruct invData.invHomId
             invHomId := opEdge_id _ ▸ opCompStruct invData.homInvId }⟩
      exact isIso_homMk_of_edge_eq _ eβ heβEq.symm hop
    -- Triangle at `y` from `T`: `atVertex α y ≫ ε₀.component y = ε.component y`.
    have hTri : Edge.CompStruct (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y)
        (ε₀.component y) (ε.component y) :=
      simplicialHomotopy_components_compStruct y T α ε₀ ε hT2 hT0 hT1
    have hTriOp := opCompStruct hTri
    have hCompOp : eEdge (ε₀.toOpUnit.component y') ≫ eEdge (eβ.map (opFunctor.map πU)) =
        eEdge (ε.toOpUnit.component y') := by
      have h1 : (ε₀.toOpUnit.component y').edge = (opEdge (ε₀.component y)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [AdjunctionUnitTransformation.component_yoneda]
        have hop1 : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ε₀.component y).edge) =
            (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm (ε₀.component y).edge) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap,
            Equiv.apply_symm_apply]
        rw [opEdge_edge, hop1, ε₀.component_yoneda y]
        ext ⟨⟨n⟩⟩ : 1; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 : (eβ.map (opFunctor.map πU)).edge =
          (opEdge (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y)).edge := by
        rw [Edge.map_edge, heβEq]
        apply SSet.yonedaEquiv.symm.injective
        have hop1 : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
            (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y).edge) =
            (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map
              (SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y).edge) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap,
            Equiv.apply_symm_apply]
        have hop2 : SSet.yonedaEquiv.symm ((opFunctor.map πU).app (op ⦋1⦌)
            (SSet.opObjEquiv.symm (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y).edge)) =
            (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map
              (SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y).edge ≫ πU) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, Functor.map_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
            LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
        rw [opEdge_edge, opEdge_edge, hop1, hop2, simplicialHomotopy_component_yoneda,
          simplicialHomotopy_component_yoneda, Category.assoc]
      have h3 : (ε.toOpUnit.component y').edge = (opEdge (ε.component y)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [AdjunctionUnitTransformation.component_yoneda]
        have hop1 : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ε.component y).edge) =
            (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm (ε.component y).edge) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap,
            Equiv.apply_symm_apply]
        rw [opEdge_edge, hop1, ε.component_yoneda y]
        ext ⟨⟨n⟩⟩ : 1; apply ConcreteCategory.hom_ext; intro z; rfl
      have hTriOp' : Edge.CompStruct (ε₀.toOpUnit.component y') (eβ.map (opFunctor.map πU))
          (ε.toOpUnit.component y') :=
        Edge.CompStruct.mk hTriOp.simplex (by rw [hTriOp.d₂, ← h1]) (by rw [hTriOp.d₀, ← h2])
          (by rw [hTriOp.d₁, ← h3])
      exact eEdge_comp hTriOp'
    -- Now compare `ε.toOpUnit.geometricHomMap y' x'` with `ε₀.toOpUnit.geometricHomMap y' (e.op x')`.
    have hMapE : IsIso (homotopyHomMap (opFunctor.map e)
        (x := (opFunctor.map f.inverseImage).app (op ⦋0⦌) y') (y := x') rfl rfl) := by
      have hce := (categoricalEquivalences_op_iff e).2 he
      have hgeom := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hce
      have hff := ((SimplicialMap.isGeometricEquivalence_iff _).1 hgeom).1
      have : IsIso ((SimplicialMap.homotopyEnrichedFunctor (opFunctor.map e)).map
          (SimplicialMap.homotopyEnrichmentVertex X.op ((opFunctor.map f.inverseImage).app (op ⦋0⦌) y'))
          (SimplicialMap.homotopyEnrichmentVertex X.op x')) := hff _ _
      rw [homotopyHomMap_normalize]
      infer_instance
    have hPreIso : IsIso (eHomWhiskerRight H (eEdge eβ)
        (eVertex YU.op ((opFunctor.map e).app (op ⦋0⦌) x'))) := by
      have := (isIso_eEdge_iff eβ).2 hIsoβ
      exact isIso_preHom (eEdge eβ) _
    have h0Iso : IsIso (ε₀.toOpUnit.geometricHomMap y' ((opFunctor.map e).app (op ⦋0⦌) x')) :=
      ε₀.toOpUnit.isIso_geometricHomMap hε₀ y' ((opFunctor.map e).app (op ⦋0⦌) x')
    have hRel :
        homotopyHomMap (opFunctor.map e)
          (x := (opFunctor.map f.inverseImage).app (op ⦋0⦌) y') (y := x') rfl rfl ≫
        eHomWhiskerRight H (eEdge eβ) (eVertex YU.op ((opFunctor.map e).app (op ⦋0⦌) x')) ≫
        ε₀.toOpUnit.geometricHomMap y' ((opFunctor.map e).app (op ⦋0⦌) x') =
        ε.toOpUnit.geometricHomMap y' x' := by
      rw [AdjunctionUnitTransformation.geometricHomMap_eq,
        AdjunctionUnitTransformation.geometricHomMap_eq]
      have hcomp := homotopyHomMap_comp (opFunctor.map e) (opFunctor.map πU)
        (opFunctor.map fLower) (Functor.map_comp _ _ _).symm
        rfl rfl rfl rfl rfl rfl (x := (opFunctor.map f.inverseImage).app (op ⦋0⦌) y') (y := x')
      have hpre : eHomWhiskerRight H (eEdge eβ) (eVertex YU.op ((opFunctor.map e).app (op ⦋0⦌) x')) ≫
          homotopyHomMap (opFunctor.map πU)
            (x := (opFunctor.map pUpper₀).app (op ⦋0⦌) y')
            (y := (opFunctor.map e).app (op ⦋0⦌) x') rfl rfl =
          homotopyHomMap (opFunctor.map πU)
            (x := (opFunctor.map (f.inverseImage ≫ e)).app (op ⦋0⦌) y')
            (y := (opFunctor.map e).app (op ⦋0⦌) x') rfl rfl ≫
          eHomWhiskerRight H (eEdge (eβ.map (opFunctor.map πU)))
            (eVertex Y.op ((opFunctor.map πU).app (op ⦋0⦌) ((opFunctor.map e).app (op ⦋0⦌) x'))) :=
        preHom_map (opFunctor.map πU) eβ ((opFunctor.map e).app (op ⦋0⦌) x')
      rw [← Category.assoc (eHomWhiskerRight H (eEdge eβ) _), hpre, Category.assoc,
        ← Category.assoc (homotopyHomMap (opFunctor.map e) _ _), hcomp]
      change homotopyHomMap (opFunctor.map fLower) _ _ ≫
          eHomWhiskerRight H (eEdge (eβ.map (opFunctor.map πU))) _ ≫
          eHomWhiskerRight H (eEdge (ε₀.toOpUnit.component y')) _ =
        homotopyHomMap (opFunctor.map fLower) _ _ ≫
          eHomWhiskerRight H (eEdge (ε.toOpUnit.component y')) _
      rw [← eHomWhiskerRight_comp, hCompOp]
    rw [← hRel]
    infer_instance
  -- Conservativity of `fLower = e ≫ πU`.
  have hCons : IsConservative fLower :=
    (isConservative_of_categoricalEquivalences he).comp
      (isConservative_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _))
  -- Push-pull formula for `ε`.
  have hεPb : ∀ u : (Δ[1] : SSet.{max (u + 1) v}) ⟶ Y, IsPullbackSquare (ε.counitSquare u) := by
    intro u
    let τ : (Δ[2] : SSet.{max (u + 1) v}) ⊗ Δ[1] ⟶ Y :=
      (β_ (Δ[2] : SSet.{max (u + 1) v}) Δ[1]).hom ≫ (u ▷ Δ[2]) ≫ T
    have hLeft : leftSquareInclusion ≫ τ =
        (β_ (Δ[1] : SSet.{max (u + 1) v}) Δ[1]).hom ≫ (u ▷ Δ[1]) ≫ α.h := by
      dsimp only [τ, leftSquareInclusion]
      change (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm u 2, Category.assoc, Category.assoc, hT2]
    have hRight : rightSquareInclusion ≫ τ = ε₀.counitSquare u := by
      dsimp only [τ, rightSquareInclusion, AdjunctionCounitTransformation.counitSquare]
      change (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm u 0, Category.assoc, Category.assoc, hT0]
    have hOuter : outerSquareInclusion ≫ τ = ε.counitSquare u := by
      dsimp only [τ, outerSquareInclusion, AdjunctionCounitTransformation.counitSquare]
      change (stdSimplex.δ (1 : Fin 3) ▷ Δ[1]) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, face_prism_comm u 1, Category.assoc, Category.assoc, hT1]
    have hLeftEdge (j : Fin 2) :
        IsEquivalenceEdge (lift (𝟙 (Δ[1] : SSet.{max (u + 1) v}))
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ leftSquareInclusion ≫ τ) := by
      rw [hLeft, ← Category.assoc, ← Category.assoc, lift_braid_whisker u j]
      have hcomp := simplicialHomotopy_component_yoneda α (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      have heq : (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy
          (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).edge =
          SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge
            (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ≫ α.h) := by
        rw [← hcomp, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq _ (SSet.Edge.mk' _) heq (hα _)
    have hLeftPb : IsPullbackSquare (leftSquareInclusion ≫ τ) :=
      isPullbackSquare_of_isEquivalence_horizontal _ (hLeftEdge 0) (hLeftEdge 1)
    have hRightPb : IsPullbackSquare (rightSquareInclusion ≫ τ) := by
      rw [hRight]; exact hε₀Pb u
    rw [← hOuter]
    exact (isPullbackSquare_left_iff_outer_of_right τ hRightPb).1 hLeftPb
  have hPP : SatisfiesPushPullFormula ε := by
    intro u s hs _ σ hσL hσR
    have hse : IsPullbackSquare (s ≫ e) := by
      change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ s ≫ e)
      rw [← Category.assoc]
      exact (isLimitDiagram_comp_iff_of_categoricalEquivalences he _).2 hs
    have hsfLower : IsPullbackSquare (s ≫ fLower) := by
      change IsPullbackSquare (s ≫ e ≫ πU)
      rw [← Category.assoc]
      exact (isPullbackSquare_comp_iff_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection _) (s ≫ e)).2 hse
    have hσLPb : IsPullbackSquare (leftSquareInclusion ≫ σ) := by
      rw [hσL]; exact hsfLower
    have hσRPb : IsPullbackSquare (rightSquareInclusion ≫ σ) := by
      rw [hσR]; exact hεPb u
    exact (isPullbackSquare_left_iff_outer_of_right σ hσRPb).1 hσLPb
  exact ⟨fLower, ε, hεCounit, hCons, hPP⟩

/-! ## Section 5: Backward direction and full characterization (HTT Proposition 6.3.5.11) -/

private def unopEdge {X : SSet.{w}} {x y : X.op _⦋0⦌} (f : SSet.Edge x y) :
    SSet.Edge (X := X) (SSet.opObjEquiv y) (SSet.opObjEquiv x) :=
  SSet.Edge.mk (SSet.opObjEquiv f.edge)
    (by
      have h := SSet.δ_opObjEquiv (X := X) (1 : Fin 2) f.edge
      rw [show (1 : Fin 2).rev = 0 from rfl, f.tgt_eq] at h
      exact h)
    (by
      have h := SSet.δ_opObjEquiv (X := X) (0 : Fin 2) f.edge
      rw [show (0 : Fin 2).rev = 1 from rfl, f.src_eq] at h
      exact h)

private theorem unopEdge_id {X : SSet.{w}} (x : X.op _⦋0⦌) :
    unopEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv x) := by
  apply SSet.Edge.ext
  change SSet.opObjEquiv (SimplicialObject.σ X.op (0 : Fin 1) x) =
    SimplicialObject.σ X (0 : Fin 1) (SSet.opObjEquiv x)
  rw [SSet.op_σ, Equiv.apply_symm_apply]
  rfl

private def localOpCompStruct {X : SSet.{w}} {x y z : X _⦋0⦌}
    {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h) :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex)
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge])

private def localUnopCompStruct {X : SSet.{w}} {x y z : X.op _⦋0⦌}
    {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (unopEdge g) (unopEdge f) (unopEdge h) :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv t.simplex)
    (by
      have hd := SSet.δ_opObjEquiv (X := X) (2 : Fin 3) t.simplex
      rw [show (2 : Fin 3).rev = 0 from rfl, t.d₀] at hd
      exact hd)
    (by
      have hd := SSet.δ_opObjEquiv (X := X) (0 : Fin 3) t.simplex
      rw [show (0 : Fin 3).rev = 2 from rfl, t.d₂] at hd
      exact hd)
    (by
      have hd := SSet.δ_opObjEquiv (X := X) (1 : Fin 3) t.simplex
      rw [show (1 : Fin 3).rev = 1 from rfl, t.d₁] at hd
      exact hd)

/-- Contravariant equivalence between the homotopy category of `X` and that of `X.op`. -/
private def homotopyCategoryOp (X : SSet.{w}) :
    X.HomotopyCategory ⥤ (X.op.HomotopyCategory)ᵒᵖ :=
  SSet.Truncated.HomotopyCategory.lift
    (fun x ↦ op (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun {x y} e ↦ (homMk (opEdge (SSet.Edge.mk (X := X) e.edge e.src_eq e.tgt_eq))).op)
    (fun x ↦ by
      have hid : opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv.symm x) := by
        apply SSet.Edge.ext
        simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
          show (0 : Fin 1).rev = 0 from rfl]
      change (homMk (opEdge (SSet.Edge.id x))).op = 𝟙 _
      rw [hid, SSet.HomotopyCategory.homMk_id]
      rfl)
    (fun {x y z f g h} t ↦ by
      let f' : SSet.Edge (X := X) x y := SSet.Edge.mk f.edge f.src_eq f.tgt_eq
      let g' : SSet.Edge (X := X) y z := SSet.Edge.mk g.edge g.src_eq g.tgt_eq
      let h' : SSet.Edge (X := X) x z := SSet.Edge.mk h.edge h.src_eq h.tgt_eq
      let t' : SSet.Edge.CompStruct f' g' h' := SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁
      have hc := SSet.HomotopyCategory.homMk_comp_homMk (localOpCompStruct t')
      change (homMk (opEdge f')).op ≫ (homMk (opEdge g')).op = (homMk (opEdge h')).op
      rw [← op_comp, hc])

private def homotopyCategoryUnop (X : SSet.{w}) :
    X.op.HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ :=
  SSet.Truncated.HomotopyCategory.lift
    (fun x ↦ op (SSet.HomotopyCategory.mk (SSet.opObjEquiv x)))
    (fun {x y} e ↦ (homMk (unopEdge (X := X) (SSet.Edge.mk (X := X.op) e.edge e.src_eq e.tgt_eq))).op)
    (fun x ↦ by
      change (homMk (unopEdge (X := X) (SSet.Edge.id (X := X.op) x))).op = 𝟙 _
      rw [unopEdge_id, SSet.HomotopyCategory.homMk_id]
      rfl)
    (fun {x y z f g h} t ↦ by
      let f' : SSet.Edge (X := X.op) x y := SSet.Edge.mk f.edge f.src_eq f.tgt_eq
      let g' : SSet.Edge (X := X.op) y z := SSet.Edge.mk g.edge g.src_eq g.tgt_eq
      let h' : SSet.Edge (X := X.op) x z := SSet.Edge.mk h.edge h.src_eq h.tgt_eq
      let t' : SSet.Edge.CompStruct f' g' h' := SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁
      have hc := SSet.HomotopyCategory.homMk_comp_homMk (localUnopCompStruct (X := X) t')
      change (homMk (unopEdge (X := X) f')).op ≫ (homMk (unopEdge (X := X) g')).op =
        (homMk (unopEdge (X := X) h')).op
      rw [← op_comp, hc])

private theorem homotopyCategoryOp_map_homMk {X : SSet.{w}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (homotopyCategoryOp X).map (homMk e) = (homMk (opEdge e)).op := by
  unfold homotopyCategoryOp
  exact SSet.Truncated.HomotopyCategory.lift_map_homMk
    (V := (SSet.truncation 2).obj X)
    (fun x ↦ op (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun {x y} e ↦ (homMk (opEdge (SSet.Edge.mk (X := X) e.edge e.src_eq e.tgt_eq))).op)
    (fun x ↦ by
      have hid : opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv.symm x) := by
        apply SSet.Edge.ext
        simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
          show (0 : Fin 1).rev = 0 from rfl]
      change (homMk (opEdge (SSet.Edge.id x))).op = 𝟙 _
      rw [hid, SSet.HomotopyCategory.homMk_id]
      rfl)
    (fun {x y z f g h} t ↦ by
      let f' : SSet.Edge (X := X) x y := SSet.Edge.mk f.edge f.src_eq f.tgt_eq
      let g' : SSet.Edge (X := X) y z := SSet.Edge.mk g.edge g.src_eq g.tgt_eq
      let h' : SSet.Edge (X := X) x z := SSet.Edge.mk h.edge h.src_eq h.tgt_eq
      let t' : SSet.Edge.CompStruct f' g' h' := SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁
      have hc := SSet.HomotopyCategory.homMk_comp_homMk (localOpCompStruct t')
      change (homMk (opEdge f')).op ≫ (homMk (opEdge g')).op = (homMk (opEdge h')).op
      rw [← op_comp, hc])
    (SSet.Truncated.Edge.mk (X := (SSet.truncation 2).obj X) e.edge e.src_eq e.tgt_eq)

private theorem homotopyCategoryUnop_map_homMk {X : SSet.{w}} {x y : X.op _⦋0⦌}
    (e : SSet.Edge x y) :
    (homotopyCategoryUnop X).map (homMk e) = (homMk (unopEdge (X := X) e)).op := by
  unfold homotopyCategoryUnop
  exact SSet.Truncated.HomotopyCategory.lift_map_homMk
    (V := (SSet.truncation 2).obj X.op) (D := (X.HomotopyCategory)ᵒᵖ)
    (fun x ↦ op (SSet.HomotopyCategory.mk (X := X) (SSet.opObjEquiv x)))
    (fun {x y} e ↦ (homMk (unopEdge (X := X) (SSet.Edge.mk (X := X.op) e.edge e.src_eq e.tgt_eq))).op)
    (fun x ↦ by
      change (homMk (unopEdge (X := X) (SSet.Edge.id (X := X.op) x))).op = 𝟙 _
      rw [unopEdge_id, SSet.HomotopyCategory.homMk_id]
      rfl)
    (fun {x y z f g h} t ↦ by
      let f' : SSet.Edge (X := X.op) x y := SSet.Edge.mk f.edge f.src_eq f.tgt_eq
      let g' : SSet.Edge (X := X.op) y z := SSet.Edge.mk g.edge g.src_eq g.tgt_eq
      let h' : SSet.Edge (X := X.op) x z := SSet.Edge.mk h.edge h.src_eq h.tgt_eq
      let t' : SSet.Edge.CompStruct f' g' h' := SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁
      have hc := SSet.HomotopyCategory.homMk_comp_homMk (localUnopCompStruct (X := X) t')
      change (homMk (unopEdge (X := X) f')).op ≫ (homMk (unopEdge (X := X) g')).op =
        (homMk (unopEdge (X := X) h')).op
      rw [← op_comp, hc])
    (SSet.Truncated.Edge.mk (X := (SSet.truncation 2).obj X.op) e.edge e.src_eq e.tgt_eq)

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyCategoryOp_comp_unop (X : SSet.{w}) :
    homotopyCategoryOp X ⋙ (homotopyCategoryUnop X).leftOp = 𝟭 X.HomotopyCategory := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (F := homotopyCategoryOp X ⋙ (homotopyCategoryUnop X).leftOp) (G := 𝟭 X.HomotopyCategory)
    (fun x ↦ congrArg SSet.HomotopyCategory.mk (Equiv.apply_symm_apply SSet.opObjEquiv x)) ?_
  intro x y e
  let e' : SSet.Edge (X := X) x y := SSet.Edge.mk e.edge e.src_eq e.tgt_eq
  change ((homotopyCategoryUnop X).map ((homotopyCategoryOp X).map (homMk e')).unop).unop =
    eqToHom _ ≫ homMk e' ≫ eqToHom _
  rw [homotopyCategoryOp_map_homMk, Quiver.Hom.unop_op, homotopyCategoryUnop_map_homMk,
    Quiver.Hom.unop_op]
  have hmk : ∀ {a b a' b' : X _⦋0⦌} (ha : a' = a) (hb : b' = b)
      (f₁ : SSet.Edge a b) (f₂ : SSet.Edge a' b'),
      f₁.edge = f₂.edge →
      homMk f₂ = eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ homMk f₁ ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    intro a b a' b' ha hb f₁ f₂ hf
    subst ha hb
    rw [show f₂ = f₁ from SSet.Edge.ext hf.symm]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hmk (Equiv.apply_symm_apply SSet.opObjEquiv x) (Equiv.apply_symm_apply SSet.opObjEquiv y)
    e' (unopEdge (opEdge e')) (Equiv.apply_symm_apply SSet.opObjEquiv e'.edge).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyCategoryUnop_comp_op (X : SSet.{w}) :
    homotopyCategoryUnop X ⋙ (homotopyCategoryOp X).leftOp = 𝟭 X.op.HomotopyCategory := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (F := homotopyCategoryUnop X ⋙ (homotopyCategoryOp X).leftOp) (G := 𝟭 X.op.HomotopyCategory)
    (fun x ↦ congrArg SSet.HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv x)) ?_
  intro x y e
  let e' : SSet.Edge (X := X.op) x y := SSet.Edge.mk e.edge e.src_eq e.tgt_eq
  change ((homotopyCategoryOp X).map ((homotopyCategoryUnop X).map (homMk e')).unop).unop =
    eqToHom _ ≫ homMk e' ≫ eqToHom _
  rw [homotopyCategoryUnop_map_homMk, Quiver.Hom.unop_op, homotopyCategoryOp_map_homMk,
    Quiver.Hom.unop_op]
  have hmk : ∀ {a b a' b' : X.op _⦋0⦌} (ha : a' = a) (hb : b' = b)
      (f₁ : SSet.Edge a b) (f₂ : SSet.Edge a' b'),
      f₁.edge = f₂.edge →
      homMk f₂ = eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ homMk f₁ ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    intro a b a' b' ha hb f₁ f₂ hf
    subst ha hb
    rw [show f₂ = f₁ from SSet.Edge.ext hf.symm]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hmk (Equiv.symm_apply_apply SSet.opObjEquiv x) (Equiv.symm_apply_apply SSet.opObjEquiv y)
    e' (opEdge (unopEdge (X := X) e')) (Equiv.symm_apply_apply SSet.opObjEquiv e'.edge).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyCategoryOp_naturality {X Y : SSet.{w}} (f : X ⟶ Y) :
    mapHomotopyCategory f ⋙ homotopyCategoryOp Y =
      homotopyCategoryOp X ⋙ (mapHomotopyCategory (SSet.opFunctor.map f)).op := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (F := mapHomotopyCategory f ⋙ homotopyCategoryOp Y)
    (G := homotopyCategoryOp X ⋙ (mapHomotopyCategory (SSet.opFunctor.map f)).op)
    (fun _ ↦ rfl) ?_
  intro x y e
  let e' : SSet.Edge (X := X) x y := SSet.Edge.mk e.edge e.src_eq e.tgt_eq
  change (homotopyCategoryOp Y).map ((mapHomotopyCategory f).map (homMk e')) =
    ((mapHomotopyCategory (SSet.opFunctor.map f)).map ((homotopyCategoryOp X).map (homMk e')).unop).op
  rw [mapHomotopyCategory_map_homMk, homotopyCategoryOp_map_homMk, homotopyCategoryOp_map_homMk,
    Quiver.Hom.unop_op, mapHomotopyCategory_map_homMk]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyCategoryOp_hom_bijective {X : SSet.{w}} (x y : X _⦋0⦌) :
    Function.Bijective (fun g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y ↦
      ((homotopyCategoryOp X).map g).unop) := by
  have hx : ((homotopyCategoryOp X ⋙ (homotopyCategoryUnop X).leftOp).obj
      (SSet.HomotopyCategory.mk x)) = SSet.HomotopyCategory.mk x :=
    congrArg SSet.HomotopyCategory.mk (Equiv.apply_symm_apply SSet.opObjEquiv x)
  have hy : ((homotopyCategoryOp X ⋙ (homotopyCategoryUnop X).leftOp).obj
      (SSet.HomotopyCategory.mk y)) = SSet.HomotopyCategory.mk y :=
    congrArg SSet.HomotopyCategory.mk (Equiv.apply_symm_apply SSet.opObjEquiv y)
  constructor
  · intro g₁ g₂ h
    have h1 := congrArg (fun k ↦ ((homotopyCategoryUnop X).map k).unop) h
    have h2 : ∀ g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y,
        ((homotopyCategoryUnop X).map ((homotopyCategoryOp X).map g).unop).unop =
          eqToHom hx ≫ g ≫ eqToHom hy.symm := fun g ↦
      Functor.congr_hom (homotopyCategoryOp_comp_unop X) g
    rw [h2 g₁, h2 g₂, ← Category.assoc, ← Category.assoc] at h1
    exact (cancel_epi _).1 ((cancel_mono _).1 h1)
  · intro k
    let g0 : SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm x)) ⟶
        SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm y)) :=
      ((homotopyCategoryUnop X).map k).unop
    let g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y :=
      eqToHom hx.symm ≫ g0 ≫ eqToHom hy
    refine ⟨g, ?_⟩
    have hc := Functor.congr_hom (homotopyCategoryUnop_comp_op X) k
    have hmap : ((homotopyCategoryOp X).map g).unop =
        eqToHom (congrArg (fun z ↦ ((homotopyCategoryOp X).obj z).unop) hy) ≫
        ((homotopyCategoryOp X).map g0).unop ≫
        eqToHom (congrArg (fun z ↦ ((homotopyCategoryOp X).obj z).unop) hx.symm) := by
      dsimp only [g]
      rw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp, Category.assoc]
      simp only [eqToHom_map, eqToHom_unop]
    dsimp only
    rw [hmap]
    change eqToHom _ ≫ (homotopyCategoryUnop X ⋙ (homotopyCategoryOp X).leftOp).map k ≫
      eqToHom _ = k
    rw [hc]
    simp

/-- Natural transformation on homotopy categories induced by a counit transformation. -/
private def ordinaryCounit {X Y : SSet.{w}} {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (ε : AdjunctionCounitTransformation fLower fUpper) :
    mapHomotopyCategory fUpper ⋙ mapHomotopyCategory fLower ⟶ 𝟭 Y.HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.mkNatTrans (fun y ↦ homMk (ε.component y)) (by
    intro y₁ y₂ e
    let e' : SSet.Edge y₁ y₂ := SSet.Edge.mk e.edge e.src_eq e.tgt_eq
    let h := ε.toSimplicialObjectHomotopy
    change homMk ((e'.map fUpper).map fLower) ≫ homMk (ε.component y₂) =
      homMk (ε.component y₁) ≫ homMk e'
    have he : e'.map (fUpper ≫ fLower) = (e'.map fUpper).map fLower := rfl
    have hid : e'.map (𝟙 Y) = e' := by ext; rfl
    rw [← he, ← hid]
    exact (SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy h e')).trans
      (SSet.HomotopyCategory.homMk_comp_homMk
        (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy' h e')).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem toOpUnit_component {X Y : SSet.{w}} {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (ε : AdjunctionCounitTransformation fLower fUpper) (y : Y _⦋0⦌) :
    ε.toOpUnit.component (SSet.opObjEquiv.symm y) = opEdge (ε.component y) := by
  let : PreservesLimits SSet.opFunctor.{w} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have hμ : (Functor.Monoidal.μIso opFunctor Y (Δ[1] : SSet.{w})).inv =
      (prodComparisonIso opFunctor Y (Δ[1] : SSet.{w})).inv := by
    apply BinaryFan.IsLimit.hom_ext
      (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor Y Δ[1])
    · change (Functor.Monoidal.μIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (fst Y Δ[1]) =
        (prodComparisonIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (fst Y Δ[1])
      have h2 : (prodComparisonIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (fst Y Δ[1]) =
          fst Y.op (Δ[1] : SSet.{w}).op :=
        (prodComparisonIso opFunctor Y Δ[1]).inv_comp_eq.2
          (CartesianMonoidalCategory.prodComparison_fst opFunctor Y Δ[1]).symm
      rw [h2]; rfl
    · change (Functor.Monoidal.μIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (snd Y Δ[1]) =
        (prodComparisonIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (snd Y Δ[1])
      have h2 : (prodComparisonIso opFunctor Y Δ[1]).inv ≫ opFunctor.map (snd Y Δ[1]) =
          snd Y.op (Δ[1] : SSet.{w}).op :=
        (prodComparisonIso opFunctor Y Δ[1]).inv_comp_eq.2
          (CartesianMonoidalCategory.prodComparison_snd opFunctor Y Δ[1]).symm
      rw [h2]; rfl
  have hl : IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm y) ≫ ε.toOpUnit.h =
      LeanFormalizations.Quasicategories.opEdgeMap
        (IntervalCorrespondence.intervalEdge y ≫ ε.h) := by
    change IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm y) ≫
      (Y.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso opFunctor Y (Δ[1] : SSet.{w})).inv ≫ opFunctor.map ε.h = _
    rw [hμ, ← Category.assoc, ← Category.assoc]
    change (IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm y) ≫
      (IntervalCorrespondence.oppositePrismIso Y).hom) ≫ opFunctor.map ε.h = _
    rw [IntervalCorrespondence.oppositePrismIso_edge, Equiv.apply_symm_apply,
      LeanFormalizations.Quasicategories.opEdgeMap_comp]
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda, hl, ← ε.component_yoneda]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, opEdge_edge]
  exact LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap _ |>.trans
    (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))

set_option backward.isDefEq.respectTransparency false in
/-- For ANY unit `η` and ANY counit `ε` of an adjunction `fLower ⊣ fUpper` between quasicategories,
the triangle composite `fLower(η_x) ≫ ε_{fLower(x)}` is an isomorphism in `Ho(Y)`. -/
private theorem isIso_triangle_comp_of_unit_counit {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (η : AdjunctionUnitTransformation fLower fUpper) (hη : η.IsUnit)
    (ε : AdjunctionCounitTransformation fLower fUpper) (hε : ε.IsCounit)
    (x : X _⦋0⦌) :
    IsIso (homMk ((η.component x).map fLower) ≫
      homMk (ε.component (fLower.app (op ⦋0⦌) x))) := by
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  let y := fLower.app (op ⦋0⦌) x
  let θ : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk y :=
    homMk ((η.component x).map fLower) ≫ homMk (ε.component y)
  let Φ : (SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk y) →
      (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (fUpper.app (op ⦋0⦌) y)) :=
    fun k ↦ homMk (η.component x) ≫ (mapHomotopyCategory fUpper).map k
  have hΦ : Function.Bijective Φ :=
    bijective_ordinaryUnit η hη (SSet.HomotopyCategory.mk x) (SSet.HomotopyCategory.mk y)
  let Ψ : (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (fUpper.app (op ⦋0⦌) y)) →
      (SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk y) :=
    fun g ↦ (mapHomotopyCategory fLower).map g ≫ homMk (ε.component y)
  have hΨ : Function.Bijective Ψ := by
    let eX := Equiv.ofBijective _ (homotopyCategoryOp_hom_bijective x (fUpper.app (op ⦋0⦌) y))
    let eY := Equiv.ofBijective _ (homotopyCategoryOp_hom_bijective y y)
    have hOp := bijective_ordinaryUnit ε.toOpUnit hε
      (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm y))
      (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm x))
    have hComm : ∀ g : SSet.HomotopyCategory.mk x ⟶
        SSet.HomotopyCategory.mk (fUpper.app (op ⦋0⦌) y),
        eY (Ψ g) = homMk (ε.toOpUnit.component (SSet.opObjEquiv.symm y)) ≫
          (mapHomotopyCategory (SSet.opFunctor.map fLower)).map (eX g) := by
      intro g
      dsimp only [eX, eY, Ψ, Equiv.ofBijective_apply]
      rw [Functor.map_comp, unop_comp, homotopyCategoryOp_map_homMk, Quiver.Hom.unop_op,
        toOpUnit_component]
      congr 1
      have hn := Functor.congr_hom (homotopyCategoryOp_naturality fLower) g
      simpa only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, eqToHom_refl,
        Category.id_comp, Category.comp_id] using congrArg Quiver.Hom.unop hn
    have hEq : Ψ = fun g ↦ eY.symm (homMk (ε.toOpUnit.component (SSet.opObjEquiv.symm y)) ≫
        (mapHomotopyCategory (SSet.opFunctor.map fLower)).map (eX g)) := by
      funext g
      rw [← hComm g, Equiv.symm_apply_apply]
    rw [hEq]
    exact (eY.symm.bijective.comp (hOp.comp eX.bijective))
  have hComp : ∀ k : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk y,
      Ψ (Φ k) = θ ≫ k := by
    intro k
    dsimp only [Ψ, Φ, θ]
    rw [Functor.map_comp, Category.assoc]
    have hnat := (ordinaryCounit ε).naturality k
    change (mapHomotopyCategory fLower).map ((mapHomotopyCategory fUpper).map k) ≫
      homMk (ε.component y) = homMk (ε.component y) ≫ k at hnat
    rw [hnat, ← Category.assoc]
    congr 1
  have hBij : Function.Bijective (fun k : SSet.HomotopyCategory.mk y ⟶
      SSet.HomotopyCategory.mk y ↦ θ ≫ k) := by
    have : (fun k ↦ θ ≫ k) = Ψ ∘ Φ := by funext k; exact (hComp k).symm
    rw [this]
    exact hΨ.comp hΦ
  obtain ⟨u, hu⟩ := hBij.2 (𝟙 (SSet.HomotopyCategory.mk y))
  dsimp only at hu
  have hu' : u ≫ θ = 𝟙 (SSet.HomotopyCategory.mk y) := hBij.1 (by
    change θ ≫ (u ≫ θ) = θ ≫ 𝟙 _
    rw [← Category.assoc, hu, Category.id_comp, Category.comp_id])
  exact ⟨⟨u, hu, hu'⟩⟩

/-- The source projection `ArrowSlice c ⟶ C` of an arrow slice is conservative. -/
private theorem isConservative_arrowSliceSource {C : SSet.{w}} [C.Quasicategory]
    (hC : ∀ p : (Λ[2, 2] : SSet.{w}) ⟶ C, ∃ lim, IsInfinityLimit p lim)
    (c : (Δ[0] : SSet.{w}) ⟶ C) :
    IsConservative (pullback.fst (arrowEndpoint C 1) c ≫ arrowEndpoint C 0) := by
  have : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hC)).innerFibration
  have : (SliceAdjunction.ArrowSlice c).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ c)
  have : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  obtain ⟨tInv, ht1, ht2⟩ := exists_homotopyInverse (SliceAdjunction.categoricalEquivalences_toArrowSlice c)
  have htInvEq : SSet.categoricalEquivalences tInv :=
    (categoricalEquivalences_iff_exists_inverse tInv).2
      ⟨SliceAdjunction.toArrowSlice c,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ht2,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ht1⟩
  have hCompCons : IsConservative (tInv ≫ simplicialOvercategoryProjection c) :=
    (isConservative_of_categoricalEquivalences htInvEq).comp
      (isConservative_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection c))
  have hHom : AreHomotopic (tInv ≫ simplicialOvercategoryProjection c)
      (pullback.fst (arrowEndpoint C 1) c ≫ arrowEndpoint C 0) := by
    rw [← SliceAdjunction.toArrowSlice_projection c, ← Category.assoc]
    simpa only [Category.id_comp] using
      ht2.comp_right (pullback.fst (arrowEndpoint C 1) c ≫ arrowEndpoint C 0)
  exact hCompCons.of_areHomotopic hHom

set_option backward.isDefEq.respectTransparency false in
/-- Helper packaging the slice adjunction on arrow slices (`SliceAdjunction`) together with a
unit, a counit, and the projected triangle `T_X : ArrowSlice (c ≫ fLower) ⊗ Δ[2] ⟶ X`
recording the source-coordinate factorization of the counit against the pullback square. -/
private theorem exists_sliceAdjunction_unit_counit_proj {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (η : AdjunctionUnitTransformation fLower fUpper) (hη : η.IsUnit)
    (hX : ∀ p : (Λ[2, 2] : SSet.{w}) ⟶ X, ∃ lim, IsInfinityLimit p lim)
    (c : (Δ[0] : SSet.{w}) ⟶ X)
    [(SliceAdjunction.ArrowSlice c).Quasicategory]
    [(SliceAdjunction.ArrowSlice (c ≫ fLower)).Quasicategory] :
    ∃ (r : _) (pull : SliceAdjunction.PullbackAlong (SliceAdjunction.unitEdge η c) r)
      (u_N : AdjunctionUnitTransformation (SliceAdjunction.arrowSliceMap c fLower)
        (SliceAdjunction.unitPullbackComposite η c r))
      (v : AdjunctionCounitTransformation (SliceAdjunction.arrowSliceMap c fLower)
        (SliceAdjunction.unitPullbackComposite η c r))
      (T_X : SliceAdjunction.ArrowSlice (c ≫ fLower) ⊗ (Δ[2] : SSet.{w}) ⟶ X),
      u_N.IsUnit ∧
      v.IsCounit ∧
      SliceAdjunction.ArrowSlice (c ≫ fLower) ◁ stdSimplex.δ (2 : Fin 3) ≫ T_X =
        ((SliceAdjunction.unitPullbackComposite η c r ≫
          pullback.fst (arrowEndpoint X 1) c ≫ arrowEndpoint X 0) ▷ (Δ[1] : SSet.{w})) ≫ η.h ∧
      SliceAdjunction.ArrowSlice (c ≫ fLower) ◁ stdSimplex.δ (0 : Fin 3) ≫ T_X =
        v.h ≫ pullback.fst (arrowEndpoint Y 1) (c ≫ fLower) ≫ arrowEndpoint Y 0 ≫ fUpper ∧
      SliceAdjunction.ArrowSlice (c ≫ fLower) ◁ stdSimplex.δ (1 : Fin 3) ≫ T_X =
        ((SliceAdjunction.arrowSliceMap (c ≫ fLower) fUpper ≫
          eqToHom (congrArg SliceAdjunction.ArrowSlice (SliceAdjunction.unitEdge_target η c).symm)) ▷
            (Δ[1] : SSet.{w})) ≫ pull.squares ≫ arrowEndpoint X 0 := by
  let M := CartesianIntervalCorrespondence.correspondence fUpper
  have : IsIso M.source :=
    inferInstanceAs (IsIso (CartesianIntervalCorrespondence.correspondence fUpper).source)
  have : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence fUpper).innerFibration
  obtain ⟨F, hF, hFC⟩ := SliceAdjunction.exists_strictLeftCylinder η hη
  let eEdge : (Δ[1] : SSet.{w}) ⟶ (CartesianIntervalCorrespondence.totalOver fUpper).left :=
    IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv c) ≫ F.hom
  have heEdge : eEdge ≫ M.projection = 𝟙 (Δ[1] : SSet.{w}) := F.edge_over _
  obtain ⟨h₀', h₁', hUnit'⟩ := SliceAdjunction.unit_forward c η F hF
  have h₀ : c ≫ M.sourceInclusion = SliceAdjunction.endpoint 0 ≫ eEdge := h₀'
  have h₁ : (c ≫ fLower) ≫ M.targetInclusion = SliceAdjunction.endpoint 1 ≫ eEdge := h₁'
  have hUnit : eEdge ≫ CartesianIntervalCorrespondence.sourceCoordinate fUpper =
      SliceAdjunction.unitEdge η c := hUnit'
  obtain ⟨r, ⟨pull⟩⟩ := SliceAdjunction.exists_pullbackAlong hX (SliceAdjunction.unitEdge η c)
  let p := SliceAdjunction.alongProjection
    (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1
  have he' : eEdge ≫ (CartesianIntervalCorrespondence.totalOver fUpper).hom =
      𝟙 (Δ[1] : SSet.{w}) := heEdge
  have hMco : IsCocartesianFibration (CartesianIntervalCorrespondence.totalOver fUpper).hom :=
    M.isCocartesianFibration_of_associatedLeft ⟨F, hFC⟩
  obtain ⟨hpco, hpco_edge⟩ := SliceAdjunction.along_isCocartesianFibration_atTarget he' hMco
  have : InnerFibration p :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hpco).1
  obtain ⟨pb₀, pb₁⟩ := SliceAdjunction.isPullback_endpointInclusion fUpper
  let i₀ : SliceAdjunction.ArrowSlice c ≅ correspondenceFiber p 0 :=
    (SliceAdjunction.sliceToAlong_isPullback 0 pb₀ h₀).isoPullback
  let i₁ : SliceAdjunction.ArrowSlice (c ≫ fLower) ≅ correspondenceFiber p 1 :=
    (SliceAdjunction.sliceToAlong_isPullback 1 pb₁ h₁).isoPullback
  have hi₀ : i₀.hom ≫ pullback.fst _ _ =
      SliceAdjunction.sliceToAlong 0 M.sourceInclusion pb₀.w h₀ :=
    IsPullback.isoPullback_hom_fst _
  have hi₁ : i₁.hom ≫ pullback.fst _ _ =
      SliceAdjunction.sliceToAlong 1 M.targetInclusion pb₁.w h₁ :=
    IsPullback.isoPullback_hom_fst _
  let N_arr : IntervalCorrespondence (SliceAdjunction.ArrowSlice c)
      (SliceAdjunction.ArrowSlice (c ≫ fLower)) :=
    { total := SliceAdjunction.Along (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1
      projection := p
      source := i₀.hom
      target := i₁.hom
      sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
      targetEquivalence := SSet.categoricalEquivalences.of_isIso _ }
  have : IsIso N_arr.source := inferInstanceAs (IsIso i₀.hom)
  have : IsIso N_arr.target := inferInstanceAs (IsIso i₁.hom)
  obtain ⟨L, hLo0, hLend, hLfree⟩ := SliceAdjunction.leftAlong_exists F c
  have hLo : L ≫ p = snd (SliceAdjunction.ArrowSlice c) (Δ[1] : SSet.{w}) := hLo0
  have hi₀o : SliceAdjunction.sliceToAlong 0 M.sourceInclusion pb₀.w h₀ ≫ p =
      SliceAdjunction.pointMap _ ≫ SliceAdjunction.endpoint 0 :=
    SliceAdjunction.alongLift_projection ..
  have hi₁o : SliceAdjunction.sliceToAlong 1 M.targetInclusion pb₁.w h₁ ≫ p =
      SliceAdjunction.pointMap _ ≫ SliceAdjunction.endpoint 1 :=
    SliceAdjunction.alongLift_projection ..
  have hL₀ : IntervalCorrespondence.intervalFace (SliceAdjunction.ArrowSlice c) 0 ≫ L =
      N_arr.sourceInclusion := by
    change _ = i₀.hom ≫ pullback.fst _ _
    rw [hi₀]
    apply SliceAdjunction.along_hom_ext
    · change _ ≫ L ≫ p = _ ≫ p
      rw [hLo, hi₀o]
      simp [IntervalCorrespondence.intervalFace, SliceAdjunction.endpoint, SSet.comp_const]
    · rw [hLend 0, SliceAdjunction.sliceToAlong_path, F.atSource]
  have hL₁ : IntervalCorrespondence.intervalFace (SliceAdjunction.ArrowSlice c) 1 ≫ L =
      SliceAdjunction.arrowSliceMap c fLower ≫ N_arr.targetInclusion := by
    change _ = SliceAdjunction.arrowSliceMap c fLower ≫ i₁.hom ≫ pullback.fst _ _
    rw [hi₁]
    apply SliceAdjunction.along_hom_ext
    · change _ ≫ L ≫ p = _ ≫ _ ≫ p
      rw [hLo, hi₁o]
      simp [IntervalCorrespondence.intervalFace, SliceAdjunction.endpoint, SSet.comp_const]
    · have hs : SliceAdjunction.sliceCylinder (c := c) ≫ fLower =
          (SliceAdjunction.arrowSliceMap c fLower ▷ (Δ[1] : SSet.{w})) ≫
            SliceAdjunction.sliceCylinder (c := c ≫ fLower) := by
        unfold SliceAdjunction.sliceCylinder
        rw [← SliceAdjunction.arrowCylinder_naturality, SliceAdjunction.arrowSliceMap,
          pullback.lift_fst]
        apply Function.LeftInverse.injective SliceAdjunction.arrowCylinder_toArrow
        rw [← SliceAdjunction.toArrow_postcomp, SliceAdjunction.toArrow_arrowCylinder,
          SliceAdjunction.toArrow_arrowCylinder]
      rw [hLend 1, F.atTarget, SliceAdjunction.alongPath_natural, SliceAdjunction.sliceToAlong_path,
        ← Category.assoc, hs, Category.assoc]
  let F_arr : N_arr.Cylinder N_arr.sourceInclusion
      (SliceAdjunction.arrowSliceMap c fLower ≫ N_arr.targetInclusion) :=
    ⟨L, hLo, hL₀, hL₁⟩
  have hF_arr : ∀ x : (SliceAdjunction.ArrowSlice c) _⦋0⦌,
      IsCocartesianEdge N_arr.projection (IntervalCorrespondence.intervalEdge x ≫ F_arr.hom) := by
    intro x
    change IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ L)
    rw [hpco_edge]
    have h : L ≫ SliceAdjunction.alongFree
        (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1 =
      ((IntervalCorrespondence.intervalFace (SliceAdjunction.ArrowSlice c) 0 ≫
        SliceAdjunction.sliceCylinder) ▷ (Δ[1] : SSet.{w})) ≫ F.hom := hLfree
    rw [Category.assoc, h, ← Category.assoc, SliceAdjunction.edgeAt_natural]
    exact hFC _
  let T := SliceAdjunction.ArrowSlice (c ≫ fLower)
  let G := SliceAdjunction.arrowSliceMap (c ≫ fLower) fUpper ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (SliceAdjunction.unitEdge_target η c).symm)
  let H := (G ▷ (Δ[1] : SSet.{w})) ≫ pull.squares
  let uProj := pullback.fst (arrowEndpoint Y 1) (c ≫ fLower)
  have hG : G ≫ pullback.fst _ _ = uProj ≫ (ihom (Δ[1] : SSet.{w})).map fUpper := by
    have h {a b : (Δ[0] : SSet.{w}) ⟶ X} (w : a = b) :
        eqToHom (congrArg SliceAdjunction.ArrowSlice w) ≫ pullback.fst _ b = pullback.fst _ a := by
      subst b; simp
    dsimp only [G]
    rw [Category.assoc, h (SliceAdjunction.unitEdge_target η c).symm, SliceAdjunction.arrowSliceMap,
      pullback.lift_fst]
  have hH : H ≫ arrowEndpoint X 1 =
      snd T (Δ[1] : SSet.{w}) ≫ eEdge ≫
        CartesianIntervalCorrespondence.sourceCoordinate fUpper := by
    rw [Category.assoc, pull.over, whiskerRight_snd_assoc, hUnit]
  have hHu : IntervalCorrespondence.intervalFace T 1 ≫ H =
      uProj ≫ (ihom (Δ[1] : SSet.{w})).map fUpper := by
    rw [← Category.assoc, SliceAdjunction.intervalFace_natural, Category.assoc, pull.target, hG]
  have hEnd : uProj ≫ arrowEndpoint Y 1 ≫ M.targetInclusion =
      SliceAdjunction.pointMap T ≫ SliceAdjunction.endpoint 1 ≫ eEdge := by
    rw [← Category.assoc, pullback.condition, Category.assoc, h₁]
    exact congrArg (· ≫ SliceAdjunction.endpoint 1 ≫ eEdge) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨Z, hZo0, hZbase, hZend⟩ :=
    SliceAdjunction.rightAlong_exists fUpper eEdge heEdge H hH uProj hHu hEnd
  have hZo : Z ≫ p = snd T (Δ[1] : SSet.{w}) := hZo0
  have hZ₁ : IntervalCorrespondence.intervalFace T 1 ≫ Z = N_arr.targetInclusion := by
    change _ = i₁.hom ≫ pullback.fst _ _
    rw [hi₁]
    apply SliceAdjunction.along_hom_ext
    · change _ ≫ Z ≫ p = _ ≫ p
      rw [hZo, hi₁o]
      simp [IntervalCorrespondence.intervalFace, SliceAdjunction.endpoint, SSet.comp_const]
    · rw [hZend, SliceAdjunction.sliceToAlong_path]
      rfl
  let R_arr : T ⟶ SliceAdjunction.ArrowSlice c := SliceAdjunction.unitPullbackComposite η c r
  have hZ₀ : IntervalCorrespondence.intervalFace T 0 ≫ Z = R_arr ≫ N_arr.sourceInclusion := by
    change _ = R_arr ≫ i₀.hom ≫ pullback.fst _ _
    rw [hi₀]
    apply SliceAdjunction.along_hom_ext
    · change _ ≫ Z ≫ p = _ ≫ p
      rw [hZo, Category.assoc, hi₀o]
      simp [IntervalCorrespondence.intervalFace, SliceAdjunction.endpoint, SSet.comp_const]
    · have hk : R_arr ≫ pullback.fst _ c =
          G ≫ r ≫ pullback.fst _ (SliceAdjunction.endpoint 0 ≫ SliceAdjunction.unitEdge η c) := by
        have h {a b : (Δ[0] : SSet.{w}) ⟶ X} (w : a = b) :
            eqToHom (congrArg SliceAdjunction.ArrowSlice w) ≫ pullback.fst _ b = pullback.fst _ a := by
          subst b; simp
        simp only [R_arr, SliceAdjunction.unitPullbackComposite, G, Category.assoc]
        rw [h (SliceAdjunction.unitEdge_source η c)]
      let w := IntervalCorrespondence.intervalFace T 0 ≫ Z
      have hpath : SliceAdjunction.alongPath w ≫
          CartesianIntervalCorrespondence.sourceCoordinate fUpper =
          SliceAdjunction.arrowCylinder (R_arr ≫ pullback.fst _ c) := by
        apply Function.LeftInverse.injective SliceAdjunction.arrowCylinder_toArrow
        rw [SliceAdjunction.toArrow_arrowCylinder, ← SliceAdjunction.alongBase_probe, hk]
        have h0 : IntervalCorrespondence.intervalFace T 0 ≫ H =
            G ≫ r ≫ pullback.fst _ (SliceAdjunction.endpoint 0 ≫ SliceAdjunction.unitEdge η c) := by
          dsimp only [H]
          rw [← Category.assoc, SliceAdjunction.intervalFace_natural, Category.assoc, pull.source]
        dsimp only [w]
        simp only [Category.assoc, hZbase]
        exact h0
      have hw : w ≫ p = SliceAdjunction.pointMap _ ≫ SliceAdjunction.endpoint 0 := by
        change _ ≫ Z ≫ p = _
        rw [hZo]
        simp [IntervalCorrespondence.intervalFace, SliceAdjunction.endpoint, SSet.comp_const]
      let a0 := CartesianIntervalCorrespondence.constantProbe (T ⊗ (Δ[1] : SSet.{w})) 0
      let A0 : a0 ⟶ CartesianIntervalCorrespondence.totalOver fUpper :=
        Over.homMk (SliceAdjunction.alongPath w) (by
          rw [SliceAdjunction.alongPath_over]
          change _ ≫ w ≫ p = _
          rw [hw, ← Category.assoc]
          change (_ ≫ SliceAdjunction.pointMap _) ≫ SliceAdjunction.endpoint 0 =
            SliceAdjunction.pointMap _ ≫ SliceAdjunction.endpoint 0
          exact congrArg (· ≫ SliceAdjunction.endpoint 0) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      let B0 : a0 ⟶ CartesianIntervalCorrespondence.totalOver fUpper :=
        CartesianIntervalCorrespondence.constantProbeMap
          (SliceAdjunction.arrowCylinder (R_arr ≫ pullback.fst _ c)) 0 ≫
          CartesianIntervalCorrespondence.sourceOver fUpper
      have hAB := SliceAdjunction.eq_of_zeroColor fUpper (x := A0) (y := B0) (by
        change SliceAdjunction.alongPath w ≫
            CartesianIntervalCorrespondence.sourceCoordinate fUpper =
          (_ ≫ M.sourceInclusion) ≫ CartesianIntervalCorrespondence.sourceCoordinate fUpper
        rw [Category.assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate,
          Category.comp_id, hpath]
        rfl)
      have hw' : SliceAdjunction.alongPath w =
          SliceAdjunction.arrowCylinder (R_arr ≫ pullback.fst _ c) ≫ M.sourceInclusion :=
        congrArg Over.Hom.left hAB
      calc
        SliceAdjunction.alongPath w
          = SliceAdjunction.arrowCylinder (R_arr ≫ pullback.fst _ c) ≫ M.sourceInclusion := hw'
        _ = SliceAdjunction.alongPath
              (R_arr ≫ SliceAdjunction.sliceToAlong 0 M.sourceInclusion pb₀.w h₀) := by
            rw [SliceAdjunction.alongPath_natural R_arr, SliceAdjunction.sliceToAlong_path,
              SliceAdjunction.sliceCylinder, SliceAdjunction.arrowCylinder_naturality,
              Category.assoc]
  let G_arr : N_arr.Cylinder (R_arr ≫ N_arr.sourceInclusion) N_arr.targetInclusion :=
    ⟨Z, hZo, hZ₀, hZ₁⟩
  have hG_arr (y : T _⦋0⦌) :
      IsCartesianEdge N_arr.projection (IntervalCorrespondence.intervalEdge y ≫ G_arr.hom) := by
    apply SliceAdjunction.along_isCartesianEdge_of_base fUpper heEdge
    · change (IntervalCorrespondence.intervalEdge y ≫ Z) ≫ p = 𝟙 _
      rw [Category.assoc, hZo, lift_snd]
    · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
      rw [Category.assoc, Category.assoc, hZbase]
      dsimp only [H]
      rw [← Category.assoc, SliceAdjunction.edgeAt_natural]
      exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (pull.isLimit _)
  have hp : IsCartesianFibration N_arr.projection := by
    apply (isCartesianFibration_iff_exists_forward_cartesianEdge p).2
    intro d
    let j : correspondenceTargetFiber p ≅ correspondenceFiber p 1 :=
      pullback.congrHom rfl stdSimplex.δ_zero_eq_const
    let y := (j.hom ≫ i₁.inv).app (op ⦋0⦌) d
    refine ⟨IntervalCorrespondence.intervalEdge y ≫ Z, ?_, ?_, hG_arr y⟩
    · rw [Category.assoc, hZo, lift_snd]
    · have hy : SSet.yonedaEquiv.symm y = SSet.yonedaEquiv.symm d ≫ (j.hom ≫ i₁.inv) := by
        rw [← Equiv.symm_apply_apply SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm d ≫ (j.hom ≫ i₁.inv)), SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      have hc : SliceAdjunction.endpoint 1 ≫ IntervalCorrespondence.intervalEdge y ≫ Z =
          SSet.yonedaEquiv.symm d ≫ correspondenceTargetInclusion p := by
        rw [reassoc_of% SliceAdjunction.intervalEdge_endpoint y 1, hZ₁, hy]
        change SSet.yonedaEquiv.symm d ≫ (j.hom ≫ i₁.inv) ≫ i₁.hom ≫ pullback.fst _ _ = _
        rw [Category.assoc j.hom, Iso.inv_hom_id_assoc]
        simp [j, correspondenceTargetInclusion, pullback.congrHom_hom]
      have ht := congrArg SSet.yonedaEquiv hc
      simpa only [SliceAdjunction.endpoint, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply, IntervalCorrespondence.intervalEdge,
        correspondenceTargetInclusion] using ht
  obtain ⟨u_N, T_u, hTu0, hTu1, _, hTu2⟩ :=
    exists_adjunctionUnitTransformation_of_isIso_source N_arr hp
      (SliceAdjunction.arrowSliceMap c fLower) R_arr F_arr G_arr hG_arr
  have hu_N : u_N.IsUnit :=
    isUnit_of_correspondence_triangle N_arr hp F_arr hF_arr G_arr hG_arr u_N T_u
      hTu0 hTu1 hTu2
  obtain ⟨v, T_v, hv, hTv2, hTv0, hTv1⟩ :=
    exists_counit_and_triangle_of_isIso_target N_arr hp hpco F_arr hF_arr G_arr hG_arr
  let projX : N_arr.total ⟶ X :=
    SliceAdjunction.alongFree (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1 ≫
    CartesianIntervalCorrespondence.sourceCoordinate fUpper
  have hF_projX : F_arr.hom ≫ projX =
      ((pullback.fst (arrowEndpoint X 1) c ≫ arrowEndpoint X 0) ▷ (Δ[1] : SSet.{w})) ≫ η.h := by
    dsimp only [F_arr, projX]
    rw [← Category.assoc]
    have hLfree' : L ≫ SliceAdjunction.alongFree
        (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1 =
        ((pullback.fst (arrowEndpoint X 1) c ≫ arrowEndpoint X 0) ▷ (Δ[1] : SSet.{w})) ≫
          F.hom := by
      have h : L ≫ SliceAdjunction.alongFree
          (CartesianIntervalCorrespondence.totalOver fUpper).hom eEdge 1 =
        ((IntervalCorrespondence.intervalFace (SliceAdjunction.ArrowSlice c) 0 ≫
          SliceAdjunction.sliceCylinder) ▷ (Δ[1] : SSet.{w})) ≫ F.hom := hLfree
      rw [h]
      exact congrArg (fun k ↦ (k ▷ (Δ[1] : SSet.{w})) ≫ F.hom)
        (SliceAdjunction.arrowCylinder_endpoint (pullback.fst (arrowEndpoint X 1) c) 0)
    rw [hLfree', Category.assoc, hF]
  have hTgt_projX : N_arr.targetInclusion ≫ projX =
      pullback.fst (arrowEndpoint Y 1) (c ≫ fLower) ≫ arrowEndpoint Y 0 ≫ fUpper := by
    dsimp only [N_arr, projX]
    change (i₁.hom ≫ pullback.fst _ _) ≫ _ = _
    rw [hi₁, ← Category.assoc, SliceAdjunction.alongFree_natural,
      SliceAdjunction.sliceToAlong_path]
    change (IntervalCorrespondence.intervalFace T 0 ≫
      SliceAdjunction.sliceCylinder ≫ M.targetInclusion) ≫
      CartesianIntervalCorrespondence.sourceCoordinate fUpper = _
    rw [← Category.assoc, Category.assoc _ M.targetInclusion,
      CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate, ← Category.assoc]
    exact congrArg (· ≫ fUpper)
      (SliceAdjunction.arrowCylinder_endpoint (pullback.fst (arrowEndpoint Y 1) (c ≫ fLower)) 0)
  have hZ_projX : G_arr.hom ≫ projX = H ≫ arrowEndpoint X 0 := by
    dsimp only [G_arr, projX]
    rw [← Category.assoc, SliceAdjunction.alongFree_natural, Category.assoc]
    have hZcyl : SliceAdjunction.alongPath Z ≫
        CartesianIntervalCorrespondence.sourceCoordinate fUpper =
        SliceAdjunction.arrowCylinder H := by
      apply Function.LeftInverse.injective SliceAdjunction.arrowCylinder_toArrow
      rw [SliceAdjunction.toArrow_arrowCylinder, ← SliceAdjunction.alongBase_probe,
        Category.assoc, hZbase]
    rw [hZcyl]
    exact SliceAdjunction.arrowCylinder_endpoint H 0
  refine ⟨r, pull, u_N, v, T_v ≫ projX, hu_N, hv, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hTv2, Category.assoc, hF_projX, ← Category.assoc, ← comp_whiskerRight]
  · rw [← Category.assoc, hTv0, Category.assoc, hTgt_projX]
  · rw [← Category.assoc, hTv1, hZ_projX, Category.assoc]

/-- Extract the composite edge and homotopy-category composition law from a `2`-simplex
`t : Δ[2] ⟶ C` with prescribed `δ 2`, `δ 0`, and `δ 1` faces. -/
private theorem edge_comp_of_simplex2 {C : SSet.{w}} {x y z : C _⦋0⦌}
    (t : (Δ[2] : SSet.{w}) ⟶ C) (e₂ : SSet.Edge x y) (e₀ : SSet.Edge y z)
    (e₁ : (Δ[1] : SSet.{w}) ⟶ C)
    (hd2 : stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₂.edge)
    (hd0 : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₀.edge)
    (hd1 : stdSimplex.δ (1 : Fin 3) ≫ t = e₁) :
    ∃ e : SSet.Edge x z, e.edge = SSet.yonedaEquiv e₁ ∧
      homMk e₂ ≫ homMk e₀ = homMk e := by
  have hδ11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext i
    fin_cases i
    rfl
  have hδ01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  let e : SSet.Edge x z :=
    SSet.Edge.mk (SSet.yonedaEquiv e₁)
      (by
        have h := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ t)) hδ11
        rw [Category.assoc, Category.assoc, hd1, hd2] at h
        simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using h.trans e₂.src_eq)
      (by
        have h := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ t)) hδ01
        rw [Category.assoc, Category.assoc, hd1, hd0] at h
        simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using h.trans e₀.tgt_eq)
  let cs : SSet.Edge.CompStruct e₂ e₀ e :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv t)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd2, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd0, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd1]; rfl)
  exact ⟨e, rfl, SSet.HomotopyCategory.homMk_comp_homMk cs⟩

private theorem intervalEdge_whiskerRight {A B : SSet.{w}} (g : A ⟶ B) (a : A _⦋0⦌) :
    IntervalCorrespondence.intervalEdge a ≫ (g ▷ (Δ[1] : SSet.{w})) =
      IntervalCorrespondence.intervalEdge (g.app (op ⦋0⦌) a) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- Construct a pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ Y` for two squares `sL, sR : Δ[1] ⊗ Δ[1] ⟶ Y`
whose shared vertical edge matches (`lift (const 1) (𝟙) ≫ sL = lift (const 0) (𝟙) ≫ sR`). -/
private theorem exists_pasting_prism_of_squares {Y : SSet.{w}} [Y.Quasicategory]
    (sL sR : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ Y)
    (hMatch : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫ sL =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{w})) ≫ sR) :
    ∃ σ : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ Y,
      leftSquareInclusion ≫ σ = sL ∧ rightSquareInclusion ≫ σ = sR := by
  have : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  have : ((ihom (Δ[1] : SSet.{w})).obj Y).Quasicategory :=
    quasicategory_of_innerFibration (arrowEndpoint Y 1)
  let aL := horizontalArrowDiagram sL
  let aR := horizontalArrowDiagram sR
  have haMatch : stdSimplex.δ (0 : Fin 2) ≫ aL = stdSimplex.δ (1 : Fin 2) ≫ aR := by
    apply uncurry_injective
    let rInv : (Δ[1] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[0] :=
      lift (𝟙 (Δ[1] : SSet.{w})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w}))
    have hrInv : fst (Δ[1] : SSet.{w}) Δ[0] ≫ rInv = 𝟙 ((Δ[1] : SSet.{w}) ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [rInv]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hU (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ Y) :
        uncurry (horizontalArrowDiagram s) = (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ s := by
      calc uncurry (horizontalArrowDiagram s)
        _ = (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫
              uncurry (horizontalArrowDiagram s) := by
            rw [SymmetricCategory.symmetry_assoc]
        _ = (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ s :=
            congrArg ((β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ ·) (uncurry_horizontalArrowDiagram s)
    have hL1 : rInv ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ aL) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫ sL := by
      rw [uncurry_natural_left]
      dsimp only [aL]
      rw [hU sL]
      have h1 : rInv ≫ ((Δ[1] : SSet.{w}) ◁ stdSimplex.δ (0 : Fin 2)) ≫
            (β_ (Δ[1] : SSet.{w}) Δ[1]).hom =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [rInv, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        · simp [rInv]
      rw [← Category.assoc (Δ[1] ◁ _), ← Category.assoc rInv, h1]
    have hR0 : rInv ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ aR) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{w})) ≫ sR := by
      rw [uncurry_natural_left]
      dsimp only [aR]
      rw [hU sR]
      have h0 : rInv ≫ ((Δ[1] : SSet.{w}) ◁ stdSimplex.δ (1 : Fin 2)) ≫
            (β_ (Δ[1] : SSet.{w}) Δ[1]).hom =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{w})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [rInv, stdSimplex.δ_one_eq_const, SSet.comp_const]
        · simp [rInv]
      rw [← Category.assoc (Δ[1] ◁ _), ← Category.assoc rInv, h0]
    have hEq := congrArg (fst (Δ[1] : SSet.{w}) Δ[0] ≫ ·) (hL1.trans (hMatch.trans hR0.symm))
    simpa only [← Category.assoc, hrInv, Category.id_comp] using hEq
  let hDesc := horn₂₁.isPushout.desc aL aR haMatch
  obtain ⟨φ, hφ⟩ := Quasicategory.hornFilling (by decide : 0 < (1 : Fin 3))
    (by decide : (1 : Fin 3) < Fin.last 2) hDesc
  refine ⟨(β_ (Δ[2] : SSet.{w}) Δ[1]).hom ≫ uncurry φ, ?_, ?_⟩
  · have h2 : stdSimplex.δ (2 : Fin 3) ≫ φ = aL := by
      rw [← horn.ι_ι (1 : Fin 3) (2 : Fin 3) (by decide), Category.assoc, ← hφ]
      exact horn₂₁.isPushout.inl_desc _ _ _
    change (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ (β_ _ _).hom ≫ uncurry φ = sL
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, h2, uncurry_horizontalArrowDiagram]
  · have h0 : stdSimplex.δ (0 : Fin 3) ≫ φ = aR := by
      rw [← horn.ι_ι (1 : Fin 3) (0 : Fin 3) (by decide), Category.assoc, ← hφ]
      exact horn₂₁.isPushout.inr_desc _ _ _
    change (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ (β_ _ _).hom ≫ uncurry φ = sR
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, h0, uncurry_horizontalArrowDiagram]

private theorem face_eval_comm {T : SSet.{w}} (a : T _⦋0⦌) (i : Fin 3) :
    stdSimplex.δ i ≫ lift (SSet.const a) (𝟙 (Δ[2] : SSet.{w})) =
      IntervalCorrespondence.intervalEdge a ≫ (T ◁ stdSimplex.δ i) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.comp_const]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem isIso_top_of_prism {Y : SSet.{w}} [Y.Quasicategory]
    (σ : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ Y)
    {x y z : Y _⦋0⦌} (e₂ : SSet.Edge x y) (e₀ : SSet.Edge y z)
    (hL : SSet.ι₀ ≫ leftSquareInclusion ≫ σ = SSet.yonedaEquiv.symm e₂.edge)
    (hR : SSet.ι₀ ≫ rightSquareInclusion ≫ σ = SSet.yonedaEquiv.symm e₀.edge)
    (hOut : IsEquivalenceEdge (SSet.ι₀ ≫ outerSquareInclusion ≫ σ)) :
    IsIso (homMk e₂ ≫ homMk e₀) := by
  let tri₀ : (Δ[2] : SSet.{w}) ⟶ Y :=
    lift (𝟙 (Δ[2] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ
  have hface (i : Fin 3) :
      stdSimplex.δ i ≫ tri₀ = SSet.ι₀ ≫ (stdSimplex.δ i ▷ Δ[1]) ≫ σ := by
    dsimp only [tri₀]
    rw [← Category.assoc, ← Category.assoc SSet.ι₀]
    exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
  obtain ⟨eTop, heTop, hCompY⟩ := edge_comp_of_simplex2 tri₀ e₂ e₀
    (SSet.ι₀ ≫ outerSquareInclusion ≫ σ)
    ((hface 2).trans hL) ((hface 0).trans hR) (hface 1)
  rw [hCompY]
  exact isIso_homMk_of_edge_eq (SSet.Edge.mk' _) eTop heTop.symm hOut

/-- First half of `isIso_counit_component_of_pushPull`: paste the pullback square `s_a ≫ fLower`
with `ε.counitSquare u_a` and deduce from `SatisfiesPushPullFormula ε` that the top edge of the
outer square is an equivalence. -/
private theorem exists_pushPull_prism_top_equiv {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (η : AdjunctionUnitTransformation fLower fUpper) (hη : η.IsUnit)
    (ε : AdjunctionCounitTransformation fLower fUpper) (hε : ε.IsCounit)
    (hPP : SatisfiesPushPullFormula ε)
    (tX : X _⦋0⦌)
    {r : _} (pull : SliceAdjunction.PullbackAlong (SliceAdjunction.unitEdge η (SSet.const tX)) r)
    (a : (SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower)) _⦋0⦌) :
    let c : (Δ[0] : SSet.{w}) ⟶ X := SSet.const tX
    let G := SliceAdjunction.arrowSliceMap (c ≫ fLower) fUpper ≫
      eqToHom (congrArg SliceAdjunction.ArrowSlice (SliceAdjunction.unitEdge_target η c).symm)
    let H := (G ▷ (Δ[1] : SSet.{w})) ≫ pull.squares
    let s_a : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X :=
      SliceAdjunction.arrowCylinder (IntervalCorrespondence.intervalEdge a ≫ H)
    let uProj := pullback.fst (arrowEndpoint Y 1) (c ≫ fLower)
    let u_a : (Δ[1] : SSet.{w}) ⟶ Y :=
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) (𝟙 (Δ[1] : SSet.{w})) ≫
        SliceAdjunction.arrowCylinder (SSet.yonedaEquiv.symm a ≫ uProj)
    ∃ σ : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ Y,
      leftSquareInclusion ≫ σ = s_a ≫ fLower ∧
      rightSquareInclusion ≫ σ = ε.counitSquare u_a ∧
      u_a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (uProj ≫ arrowEndpoint Y 0).app (op ⦋0⦌) a ∧
      IsEquivalenceEdge (SSet.ι₀ ≫ outerSquareInclusion ≫ σ) := by
  let c : (Δ[0] : SSet.{w}) ⟶ X := SSet.const tX
  let U : Y _⦋0⦌ := fLower.app (op ⦋0⦌) tX
  let T := SliceAdjunction.ArrowSlice (c ≫ fLower)
  let G := SliceAdjunction.arrowSliceMap (c ≫ fLower) fUpper ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (SliceAdjunction.unitEdge_target η c).symm)
  let H := (G ▷ (Δ[1] : SSet.{w})) ≫ pull.squares
  let uProj := pullback.fst (arrowEndpoint Y 1) (c ≫ fLower)
  have hG : G ≫ pullback.fst _ _ = uProj ≫ (ihom (Δ[1] : SSet.{w})).map fUpper := by
    have h {x y : (Δ[0] : SSet.{w}) ⟶ X} (hw : x = y) :
        eqToHom (congrArg SliceAdjunction.ArrowSlice hw) ≫ pullback.fst _ y = pullback.fst _ x := by
      subst y; simp
    dsimp only [G]
    rw [Category.assoc, h (SliceAdjunction.unitEdge_target η c).symm, SliceAdjunction.arrowSliceMap,
      pullback.lift_fst]
  have hH : H ≫ arrowEndpoint X 1 = snd T (Δ[1] : SSet.{w}) ≫ SliceAdjunction.unitEdge η c := by
    rw [Category.assoc, pull.over, whiskerRight_snd_assoc]
  have hHu : IntervalCorrespondence.intervalFace T 1 ≫ H =
      uProj ≫ (ihom (Δ[1] : SSet.{w})).map fUpper := by
    rw [← Category.assoc, SliceAdjunction.intervalFace_natural, Category.assoc, pull.target, hG]
  let F_a : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X :=
    IntervalCorrespondence.intervalEdge a ≫ H
  let s_a : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X := SliceAdjunction.arrowCylinder F_a
  let u_a : (Δ[1] : SSet.{w}) ⟶ Y :=
    lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) (𝟙 (Δ[1] : SSet.{w})) ≫
      SliceAdjunction.arrowCylinder (SSet.yonedaEquiv.symm a ≫ uProj)
  have hs_aPb : IsPullbackSquare s_a := by
    dsimp only [s_a, SliceAdjunction.arrowCylinder]
    rw [isPullbackSquare_swap]
    apply (isCartesianEdge_arrowTarget_iff_isPullbackSquare F_a).1
    dsimp only [F_a, H]
    rw [← Category.assoc, SliceAdjunction.edgeAt_natural]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (pull.isLimit _)
  have hs_aRight :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫ s_a =
        u_a ≫ fUpper := by
    dsimp only [s_a, u_a, SliceAdjunction.arrowCylinder]
    have hβ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{w})) ≫
        (β_ (Δ[1] : SSet.{w}) Δ[1]).hom =
        lift (𝟙 (Δ[1] : SSet.{w})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) ≫
          ((Δ[1] : SSet.{w}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hβ2 : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) (𝟙 (Δ[1] : SSet.{w})) ≫
        (β_ (Δ[0] : SSet.{w}) Δ[1]).hom =
        lift (𝟙 (Δ[1] : SSet.{w})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ F_a =
        SSet.yonedaEquiv.symm a ≫ uProj ≫ (ihom (Δ[1] : SSet.{w})).map fUpper := by
      dsimp only [F_a]
      rw [← Category.assoc]
      have hEnd1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge a =
          SSet.yonedaEquiv.symm a ≫ IntervalCorrespondence.intervalFace T 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · change (stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const a) (𝟙 _)) ≫ fst T Δ[1] =
            (SSet.yonedaEquiv.symm a ≫ lift (𝟙 T) (SSet.const _)) ≫ fst T Δ[1]
          rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst,
            Category.comp_id, SSet.yonedaEquiv_symm_zero]
        · change (stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const a) (𝟙 _)) ≫ snd T Δ[1] =
            (SSet.yonedaEquiv.symm a ≫ lift (𝟙 T) (SSet.const _)) ≫ snd T Δ[1]
          rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const,
            Category.assoc, lift_snd, SSet.comp_const]
      rw [hEnd1, Category.assoc, hHu]
    rw [← Category.assoc, hβ, Category.assoc, ← uncurry_natural_left, hδ0,
      ← Category.assoc (SSet.yonedaEquiv.symm a), uncurry_natural_right, ← Category.assoc,
      ← hβ2]
    simp only [Category.assoc]
  obtain ⟨σ, hσL, hσR⟩ := exists_pasting_prism_of_squares (s_a ≫ fLower) (ε.counitSquare u_a) (by
    rw [← Category.assoc, hs_aRight, Category.assoc, ε.counitSquare_top])
  have hOuterPb : IsPullbackSquare (outerSquareInclusion ≫ σ) :=
    hPP u_a s_a hs_aPb hs_aRight σ hσL hσR
  have hu_a_tgt : u_a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = U := by
    have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ u_a =
        SSet.yonedaEquiv.symm a ≫ uProj ≫ arrowEndpoint Y 1 := by
      have hcomp : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ u_a =
          IntervalCorrespondence.intervalFace (Δ[0] : SSet.{w}) 1 ≫
            SliceAdjunction.arrowCylinder (SSet.yonedaEquiv.symm a ≫ uProj) := by
        dsimp only [u_a]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [IntervalCorrespondence.intervalFace]
      rw [hcomp, SliceAdjunction.arrowCylinder_endpoint, Category.assoc]
    have h2 : SSet.yonedaEquiv.symm a ≫ uProj ≫ arrowEndpoint Y 1 = SSet.const U := by
      calc SSet.yonedaEquiv.symm a ≫ uProj ≫ arrowEndpoint Y 1
        _ = (SSet.yonedaEquiv.symm a ≫ pullback.snd (arrowEndpoint Y 1) (c ≫ fLower)) ≫
              (c ≫ fLower) := by
            dsimp only [uProj]
            rw [pullback.condition, Category.assoc]
        _ = (SSet.yonedaEquiv.symm a ≫ pullback.snd (arrowEndpoint Y 1) (c ≫ fLower)) ≫
              SSet.const U := congrArg (_ ≫ ·) (SSet.const_comp tX fLower)
        _ = SSet.const U := SSet.comp_const _ _
    have h3 := congrArg SSet.yonedaEquiv (h1.trans h2)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h3
  have hu_a_src : u_a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (uProj ≫ arrowEndpoint Y 0).app (op ⦋0⦌) a := by
    have hcomp : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ u_a =
        IntervalCorrespondence.intervalFace (Δ[0] : SSet.{w}) 0 ≫
          SliceAdjunction.arrowCylinder (SSet.yonedaEquiv.symm a ≫ uProj) := by
      dsimp only [u_a]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [IntervalCorrespondence.intervalFace]
    rw [SliceAdjunction.arrowCylinder_endpoint, Category.assoc] at hcomp
    have h3 := congrArg SSet.yonedaEquiv hcomp
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply, uProj] using h3
  have hBotOuterEq : IsEquivalenceEdge (SSet.ι₁ ≫ outerSquareInclusion ≫ σ) := by
    let tri₁ : (Δ[2] : SSet.{w}) ⟶ Y :=
      lift (𝟙 (Δ[2] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ
    have hface (i : Fin 3) :
        stdSimplex.δ i ≫ tri₁ = SSet.ι₁ ≫ (stdSimplex.δ i ▷ Δ[1]) ≫ σ := by
      dsimp only [tri₁]
      rw [← Category.assoc, ← Category.assoc SSet.ι₁]
      exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ tri₁ =
        SSet.yonedaEquiv.symm ((η.component tX).map fLower).edge := by
      rw [hface 2]
      change SSet.ι₁ ≫ leftSquareInclusion ≫ σ = _
      rw [hσL, ← Category.assoc]
      have hs1 : SSet.ι₁ ≫ s_a = SSet.yonedaEquiv.symm (η.component tX).edge := by
        dsimp only [s_a]
        change IntervalCorrespondence.intervalFace (Δ[1] : SSet.{w}) 1 ≫
          SliceAdjunction.arrowCylinder F_a = _
        rw [SliceAdjunction.arrowCylinder_endpoint]
        dsimp only [F_a]
        rw [Category.assoc, hH, ← Category.assoc, lift_snd, Category.id_comp]
        change SliceAdjunction.unitEdge η c = _
        rw [SliceAdjunction.unitEdge, SSet.yonedaEquiv_const]
      rw [hs1, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ tri₁ =
        SSet.yonedaEquiv.symm (ε.component U).edge := by
      rw [hface 0]
      change SSet.ι₁ ≫ rightSquareInclusion ≫ σ = _
      rw [hσR]
      change lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        ε.counitSquare u_a = _
      rw [ε.counitSquare_right, hu_a_tgt]
    obtain ⟨eOut, heOut, hCompOut⟩ := edge_comp_of_simplex2 tri₁
      ((η.component tX).map fLower) (ε.component U) (SSet.ι₁ ≫ outerSquareInclusion ≫ σ)
      hd2 hd0 (hface 1)
    have hIsoOut : IsIso (homMk eOut) := by
      rw [← hCompOut]
      exact isIso_triangle_comp_of_unit_counit η hη ε hε tX
    exact isIso_homMk_of_edge_eq eOut (SSet.Edge.mk' _) heOut hIsoOut
  exact ⟨σ, hσL, hσR, hu_a_src, isEquivalenceEdge_top_of_isPullbackSquare _ hOuterPb hBotOuterEq⟩

/-- Helper for Direction 2 of HTT Proposition 6.3.5.11: under the push-pull formula, every
component of the slice counit `v` is an equivalence in `ArrowSlice (c ≫ fLower)`. -/
private theorem isIso_counit_component_of_pushPull {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    {fLower : X ⟶ Y} {fUpper : Y ⟶ X}
    (η : AdjunctionUnitTransformation fLower fUpper) (hη : η.IsUnit)
    (ε : AdjunctionCounitTransformation fLower fUpper) (hε : ε.IsCounit)
    (hPP : SatisfiesPushPullFormula ε)
    (hY : ∀ p : (Λ[2, 2] : SSet.{w}) ⟶ Y, ∃ lim, IsInfinityLimit p lim)
    (tX : X _⦋0⦌)
    {r : _} (pull : SliceAdjunction.PullbackAlong (SliceAdjunction.unitEdge η (SSet.const tX)) r)
    (v : AdjunctionCounitTransformation (SliceAdjunction.arrowSliceMap (SSet.const tX) fLower)
      (SliceAdjunction.unitPullbackComposite η (SSet.const tX) r))
    (T_X : SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) ⊗
      (Δ[2] : SSet.{w}) ⟶ X)
    (hTx2 : SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) ◁
        stdSimplex.δ (2 : Fin 3) ≫ T_X =
      ((SliceAdjunction.unitPullbackComposite η (SSet.const tX) r ≫
        pullback.fst (arrowEndpoint X 1) (SSet.const tX) ≫ arrowEndpoint X 0) ▷
          (Δ[1] : SSet.{w})) ≫ η.h)
    (hTx0 : SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) ◁
        stdSimplex.δ (0 : Fin 3) ≫ T_X =
      v.h ≫ pullback.fst (arrowEndpoint Y 1) ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) ≫
        arrowEndpoint Y 0 ≫ fUpper)
    (hTx1 : SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) ◁
        stdSimplex.δ (1 : Fin 3) ≫ T_X =
      ((SliceAdjunction.arrowSliceMap ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower) fUpper ≫
        eqToHom (congrArg SliceAdjunction.ArrowSlice
          (SliceAdjunction.unitEdge_target η (SSet.const tX)).symm)) ▷
          (Δ[1] : SSet.{w})) ≫ pull.squares ≫ arrowEndpoint X 0)
    (a : (SliceAdjunction.ArrowSlice ((SSet.const tX : (Δ[0] : SSet.{w}) ⟶ X) ≫ fLower)) _⦋0⦌) :
    IsIso (homMk (v.component a)) := by
  let c : (Δ[0] : SSet.{w}) ⟶ X := SSet.const tX
  let T := SliceAdjunction.ArrowSlice (c ≫ fLower)
  let R_arr : T ⟶ SliceAdjunction.ArrowSlice c := SliceAdjunction.unitPullbackComposite η c r
  let G := SliceAdjunction.arrowSliceMap (c ≫ fLower) fUpper ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (SliceAdjunction.unitEdge_target η c).symm)
  let H := (G ▷ (Δ[1] : SSet.{w})) ≫ pull.squares
  let uProj := pullback.fst (arrowEndpoint Y 1) (c ≫ fLower)
  let arrSrc_c : SliceAdjunction.ArrowSlice c ⟶ X :=
    pullback.fst (arrowEndpoint X 1) c ≫ arrowEndpoint X 0
  let arrSrc_U : T ⟶ Y := uProj ≫ arrowEndpoint Y 0
  have hArrSrcNat : SliceAdjunction.arrowSliceMap c fLower ≫ arrSrc_U = arrSrc_c ≫ fLower := by
    dsimp only [arrSrc_U, uProj, arrSrc_c]
    rw [← Category.assoc, SliceAdjunction.arrowSliceMap_fst, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, Category.assoc]
  let F_a : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X :=
    IntervalCorrespondence.intervalEdge a ≫ H
  let s_a : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X := SliceAdjunction.arrowCylinder F_a
  let u_a : (Δ[1] : SSet.{w}) ⟶ Y :=
    lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})) (𝟙 (Δ[1] : SSet.{w})) ≫
      SliceAdjunction.arrowCylinder (SSet.yonedaEquiv.symm a ≫ uProj)
  obtain ⟨σ, hσL, hσR, hu_a_src, hTopOuterEq⟩ :=
    exists_pushPull_prism_top_equiv η hη ε hε hPP tX pull a
  -- Now project the triangle `T_X` at `a`!
  let P_a : X _⦋0⦌ := (R_arr ≫ arrSrc_c).app (op ⦋0⦌) a
  let A_a : Y _⦋0⦌ := arrSrc_U.app (op ⦋0⦌) a
  let τ_a : (Δ[2] : SSet.{w}) ⟶ X := lift (SSet.const a) (𝟙 (Δ[2] : SSet.{w})) ≫ T_X
  have hτ_face (i : Fin 3) :
      stdSimplex.δ i ≫ τ_a =
        IntervalCorrespondence.intervalEdge a ≫ (T ◁ stdSimplex.δ i) ≫ T_X := by
    dsimp only [τ_a]
    rw [← Category.assoc, face_eval_comm, Category.assoc]
  have hSrcEq : arrSrc_U.app (op ⦋0⦌)
      ((R_arr ≫ SliceAdjunction.arrowSliceMap c fLower).app (op ⦋0⦌) a) =
      fLower.app (op ⦋0⦌) P_a := by
    change (R_arr ≫ SliceAdjunction.arrowSliceMap c fLower ≫ arrSrc_U).app (op ⦋0⦌) a = _
    rw [hArrSrcNat]
    rfl
  let eV : SSet.Edge (fLower.app (op ⦋0⦌) P_a) A_a :=
    SSet.Edge.mk ((v.component a).map arrSrc_U).edge
      (((v.component a).map arrSrc_U).src_eq.trans hSrcEq)
      ((v.component a).map arrSrc_U).tgt_eq
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ_a = SSet.yonedaEquiv.symm (η.component P_a).edge := by
    rw [hτ_face 2, hTx2, ← Category.assoc]
    have hedge : IntervalCorrespondence.intervalEdge a ≫
        ((R_arr ≫ arrSrc_c) ▷ (Δ[1] : SSet.{w})) =
        IntervalCorrespondence.intervalEdge P_a :=
      intervalEdge_whiskerRight (R_arr ≫ arrSrc_c) a
    rw [hedge, ← η.component_yoneda]
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ_a =
      SSet.yonedaEquiv.symm (eV.map fUpper).edge := by
    have hvComp : IntervalCorrespondence.intervalEdge a ≫ v.h =
        SSet.yonedaEquiv.symm (v.component a).edge := (v.component_yoneda a).symm
    rw [hτ_face 0, hTx0, ← Category.assoc, ← Category.assoc, ← Category.assoc, hvComp]
    change (SSet.yonedaEquiv.symm (v.component a).edge ≫ arrSrc_U) ≫ fUpper = _
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ_a = SSet.ι₀ ≫ s_a := by
    rw [hτ_face 1, hTx1]
    dsimp only [s_a, F_a, H]
    change IntervalCorrespondence.intervalEdge a ≫
        (G ▷ (Δ[1] : SSet.{w})) ≫ pull.squares ≫ arrowEndpoint X 0 =
      IntervalCorrespondence.intervalFace (Δ[1] : SSet.{w}) 0 ≫
        SliceAdjunction.arrowCylinder
          (IntervalCorrespondence.intervalEdge a ≫ (G ▷ Δ[1]) ≫ pull.squares)
    rw [SliceAdjunction.arrowCylinder_endpoint, Category.assoc, Category.assoc]
  obtain ⟨p₁_a, hp₁_a, hCompX⟩ := edge_comp_of_simplex2 τ_a
    (η.component P_a) (eV.map fUpper) (SSet.ι₀ ≫ s_a) hτ2 hτ0 hτ1
  -- Top triangle of `σ` shows `homMk (p₁_a.map fLower) ≫ homMk (ε.component A_a)` is an iso!
  have hRhsIso : IsIso (homMk (p₁_a.map fLower) ≫ homMk (ε.component A_a)) :=
    isIso_top_of_prism σ (p₁_a.map fLower) (ε.component A_a)
      (by
        rw [hσL, ← Category.assoc, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hp₁_a,
          Equiv.symm_apply_apply, Category.assoc])
      (by
        rw [hσR]
        change lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          ε.counitSquare u_a = _
        rw [ε.counitSquare_left, hu_a_src])
      hTopOuterEq
  -- Combine `hCompX`, naturality of `ε`, and the triangle-iso lemma at `P_a`!
  have hEqHo : (homMk ((η.component P_a).map fLower) ≫
      homMk (ε.component (fLower.app (op ⦋0⦌) P_a))) ≫ homMk eV =
      homMk (p₁_a.map fLower) ≫ homMk (ε.component A_a) := by
    have hnat' : homMk ((eV.map fUpper).map fLower) ≫ homMk (ε.component A_a) =
        homMk (ε.component (fLower.app (op ⦋0⦌) P_a)) ≫ homMk eV := by
      have he : eV.map (fUpper ≫ fLower) = (eV.map fUpper).map fLower := rfl
      have hid : eV.map (𝟙 Y) = eV := by ext; rfl
      rw [← he, ← hid]
      exact (SSet.HomotopyCategory.homMk_comp_homMk
        (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy eV)).trans
        (SSet.HomotopyCategory.homMk_comp_homMk
          (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy' ε.toSimplicialObjectHomotopy eV)).symm
    have hYeq : homMk ((η.component P_a).map fLower) ≫ homMk ((eV.map fUpper).map fLower) =
        homMk (p₁_a.map fLower) := by
      have h := congrArg (mapHomotopyCategory fLower).map hCompX
      rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_map_homMk] at h
      exact h
    calc (homMk ((η.component P_a).map fLower) ≫
            homMk (ε.component (fLower.app (op ⦋0⦌) P_a))) ≫ homMk eV
      _ = homMk ((η.component P_a).map fLower) ≫
            (homMk (ε.component (fLower.app (op ⦋0⦌) P_a)) ≫ homMk eV) := Category.assoc _ _ _
      _ = homMk ((η.component P_a).map fLower) ≫
            (homMk ((eV.map fUpper).map fLower) ≫ homMk (ε.component A_a)) :=
            congrArg (homMk ((η.component P_a).map fLower) ≫ ·) hnat'.symm
      _ = (homMk ((η.component P_a).map fLower) ≫ homMk ((eV.map fUpper).map fLower)) ≫
            homMk (ε.component A_a) := (Category.assoc _ _ _).symm
      _ = homMk (p₁_a.map fLower) ≫ homMk (ε.component A_a) :=
            congrArg (· ≫ homMk (ε.component A_a)) hYeq
  have hTriIso : IsIso (homMk ((η.component P_a).map fLower) ≫
      homMk (ε.component (fLower.app (op ⦋0⦌) P_a))) :=
    isIso_triangle_comp_of_unit_counit η hη ε hε P_a
  have heVIso : IsIso (homMk eV) := by
    have hCompIso : IsIso ((homMk ((η.component P_a).map fLower) ≫
        homMk (ε.component (fLower.app (op ⦋0⦌) P_a))) ≫ homMk eV) := by
      rw [hEqHo]; exact hRhsIso
    exact IsIso.of_isIso_comp_left
      (homMk ((η.component P_a).map fLower) ≫
        homMk (ε.component (fLower.app (op ⦋0⦌) P_a))) (homMk eV)
  have hArrIso : IsIso (homMk ((v.component a).map arrSrc_U)) :=
    isIso_homMk_of_edge_eq eV ((v.component a).map arrSrc_U) rfl heVIso
  exact isConservative_arrowSliceSource hY (c ≫ fLower) (v.component a) hArrIso

/-- **HTT Proposition 6.3.5.11 (backward direction).** If `f.inverseImage` admits a conservative
left adjoint `fLower` with counit `ε` satisfying the push-pull formula, then `f` is étale. -/
theorem GeometricMorphism.isEtale_of_pushPull {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y)
    (fLower : X ⟶ Y) (ε : AdjunctionCounitTransformation fLower f.inverseImage)
    (hε : letI : Y.Quasicategory := f.targetTopos.quasicategory; ε.IsCounit)
    (hCons : IsConservative fLower)
    (hPP : SatisfiesPushPullFormula ε) :
    f.IsEtale := by
  have : X.Quasicategory := f.sourceTopos.quasicategory
  have : Y.Quasicategory := f.targetTopos.quasicategory
  have hε' : ε.IsCounit := hε
  have hAdj : IsQuasicategoryLeftAdjoint fLower f.inverseImage :=
    (isQuasicategoryLeftAdjoint_iff_exists_counitTransformation fLower f.inverseImage).2 ⟨ε, hε'⟩
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation fLower f.inverseImage).1 hAdj
  obtain ⟨tX, htX⟩ := f.sourceTopos.exists_isFinal
  let c : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X := SSet.const tX
  let U : Y _⦋0⦌ := fLower.app (op ⦋0⦌) tX
  have hX : ∀ p : (Λ[2, 2] : SSet.{max (u + 1) v}) ⟶ X, ∃ lim, IsInfinityLimit p lim :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.1 f.sourceTopos.isCartesianFibration_arrowTarget
  have hY : ∀ p : (Λ[2, 2] : SSet.{max (u + 1) v}) ⟶ Y, ∃ lim, IsInfinityLimit p lim :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.1 f.targetTopos.isCartesianFibration_arrowTarget
  have : InnerFibration (pullback.snd (arrowEndpoint X 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hX)).innerFibration
  have : (SliceAdjunction.ArrowSlice c).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ c)
  have : InnerFibration (pullback.snd (arrowEndpoint Y 1) (c ≫ fLower)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint Y 1) (c ≫ fLower))
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hY)).innerFibration
  have : (SliceAdjunction.ArrowSlice (c ≫ fLower)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ (c ≫ fLower))
  obtain ⟨r, pull, u_N, v, T_X, hu_N, hv, hTx2, hTx0, hTx1⟩ :=
    exists_sliceAdjunction_unit_counit_proj η hη hX c
  let T := SliceAdjunction.ArrowSlice (c ≫ fLower)
  let R_arr : T ⟶ SliceAdjunction.ArrowSlice c := SliceAdjunction.unitPullbackComposite η c r
  let arrSrc_c : SliceAdjunction.ArrowSlice c ⟶ X :=
    pullback.fst (arrowEndpoint X 1) c ≫ arrowEndpoint X 0
  let arrSrc_U : T ⟶ Y :=
    pullback.fst (arrowEndpoint Y 1) (c ≫ fLower) ≫ arrowEndpoint Y 0
  have hArrSrcNat : SliceAdjunction.arrowSliceMap c fLower ≫ arrSrc_U = arrSrc_c ≫ fLower := by
    dsimp only [arrSrc_U, arrSrc_c]
    rw [← Category.assoc, SliceAdjunction.arrowSliceMap_fst, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, Category.assoc]
  have hvIso : ∀ a : T _⦋0⦌, IsIso (homMk (v.component a)) :=
    fun a ↦ isIso_counit_component_of_pushPull η hη ε hε' hPP hY tX pull v T_X hTx2 hTx0 hTx1 a
  -- Deduce `u_N` is pointwise an equivalence!
  have hu_NIso : ∀ z : (SliceAdjunction.ArrowSlice c) _⦋0⦌, IsIso (homMk (u_N.component z)) := by
    intro z
    have hTri := isIso_triangle_comp_of_unit_counit u_N hu_N v hv z
    have hvz : IsIso (homMk (v.component
        ((SliceAdjunction.arrowSliceMap c fLower).app (op ⦋0⦌) z))) := hvIso _
    have hMapIso : IsIso (homMk ((u_N.component z).map (SliceAdjunction.arrowSliceMap c fLower))) :=
      IsIso.of_isIso_comp_right
        (homMk ((u_N.component z).map (SliceAdjunction.arrowSliceMap c fLower)))
        (homMk (v.component ((SliceAdjunction.arrowSliceMap c fLower).app (op ⦋0⦌) z)))
    have hSrcIso : IsIso (homMk (((u_N.component z).map
        (SliceAdjunction.arrowSliceMap c fLower)).map arrSrc_U)) := by
      have h := Functor.map_isIso (mapHomotopyCategory arrSrc_U)
        (homMk ((u_N.component z).map (SliceAdjunction.arrowSliceMap c fLower)))
      rwa [mapHomotopyCategory_map_homMk] at h
    have hEqEdge : (((u_N.component z).map (SliceAdjunction.arrowSliceMap c fLower)).map arrSrc_U).edge =
        (((u_N.component z).map arrSrc_c).map fLower).edge := by
      change (SliceAdjunction.arrowSliceMap c fLower ≫ arrSrc_U).app (op ⦋1⦌)
          (u_N.component z).edge =
        (arrSrc_c ≫ fLower).app (op ⦋1⦌) (u_N.component z).edge
      rw [hArrSrcNat]
    have hfLowerIso : IsIso (homMk (((u_N.component z).map arrSrc_c).map fLower)) :=
      isIso_homMk_of_edge_eq _ _ hEqEdge hSrcIso
    have harrSrcIso : IsIso (homMk ((u_N.component z).map arrSrc_c)) :=
      hCons _ hfLowerIso
    exact isConservative_arrowSliceSource hX c (u_N.component z) harrSrcIso
  -- Also `mapHomotopyCategory (arrowSliceMap c fLower)` is essentially surjective!
  have hEssSurj : (mapHomotopyCategory (SliceAdjunction.arrowSliceMap c fLower)).EssSurj := by
    refine ⟨fun y ↦ ?_⟩
    induction y using SSet.HomotopyCategory.rec with
    | mk a =>
      exact ⟨SSet.HomotopyCategory.mk (R_arr.app (op ⦋0⦌) a),
        ⟨@asIso _ _ _ _ (homMk (v.component a)) (hvIso a)⟩⟩
  -- Hence `arrowSliceMap c fLower` is a categorical equivalence!
  have hArrEq : SSet.categoricalEquivalences (SliceAdjunction.arrowSliceMap c fLower) :=
    AdjunctionUnitTransformation.categoricalEquivalences_of_isIso_unit_and_essSurj
      u_N hu_N hu_NIso hEssSurj
  -- Transport to the join slice `simplicialOvercategoryPostcomp c fLower`.
  have hPostEq : SSet.categoricalEquivalences (simplicialOvercategoryPostcomp c fLower) := by
    have hComp : SSet.categoricalEquivalences
        (simplicialOvercategoryPostcomp c fLower ≫ SliceAdjunction.toArrowSlice (c ≫ fLower)) := by
      rw [SliceAdjunction.toArrowSlice_natural]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SliceAdjunction.categoricalEquivalences_toArrowSlice c) hArrEq
    exact SSet.categoricalEquivalences.of_postcomp
      (simplicialOvercategoryPostcomp c fLower) (SliceAdjunction.toArrowSlice (c ≫ fLower))
      (SliceAdjunction.categoricalEquivalences_toArrowSlice (c ≫ fLower)) hComp
  -- Strict section `sX : X ⟶ simplicialOvercategory c` using `htX : IsFinal tX`.
  have hFinTriv : trivialKanFibrations (simplicialOvercategoryProjection c) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection tX).1 htX
  have hFinRlp : (MorphismProperty.monomorphisms SSet.{max (u + 1) v}).rlp
      (simplicialOvercategoryProjection c) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hFinTriv
  let sqSX : CommSq (initial.to _) (initial.to X)
      (simplicialOvercategoryProjection c) (𝟙 X) := ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨sX, -, hsX⟩⟩ :=
    (hFinRlp (initial.to X) (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sqSX
  have hsXEq : SSet.categoricalEquivalences sX := by
    have hProjEq : SSet.categoricalEquivalences (simplicialOvercategoryProjection c) := by
      have h := hFinTriv
      rw [trivialKanFibrations_eq_rlp_monomorphisms,
        ← SSet.categoricalFibrations_inf_categoricalEquivalences] at h
      exact h.2
    exact SSet.categoricalEquivalences.of_postcomp sX (simplicialOvercategoryProjection c)
      hProjEq (by rw [hsX]; exact SSet.categoricalEquivalences.id_mem X)
  -- Assemble the equivalence `e : X ⟶ Y_{/U}` with `e ≫ π_U = fLower`.
  have heqU : c ≫ fLower = SSet.const U := SSet.const_comp tX fLower
  let e : X ⟶ simplicialOvercategory (SSet.const U) :=
    sX ≫ simplicialOvercategoryPostcomp c fLower ≫
      eqToHom (congrArg simplicialOvercategory heqU)
  have heEq : SSet.categoricalEquivalences e :=
    SSet.categoricalEquivalences.comp_mem _ _ hsXEq
      (SSet.categoricalEquivalences.comp_mem _ _ hPostEq
        (SSet.categoricalEquivalences.of_isIso _))
  have heProj : e ≫ simplicialOvercategoryProjection (SSet.const U) = fLower := by
    have hEqProj : ∀ {a b : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y} (h : a = b),
        eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryProjection b =
          simplicialOvercategoryProjection a := by
      intro a b h; subst h; simp
    dsimp only [e]
    rw [Category.assoc, Category.assoc, hEqProj heqU,
      simplicialOvercategoryPostcomp_projection, ← Category.assoc, hsX, Category.id_comp]
  -- Define `pUpper` and `pPush` directly from `f.inverseImage` and `f.pushforward` via `eInv`!
  have : (simplicialOvercategory
      (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y)
  obtain ⟨eInv, he1, he2⟩ := exists_homotopyInverse heEq
  have heInvEq : SSet.categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he2,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he1⟩
  let pUpper : Y ⟶ simplicialOvercategory (SSet.const U) := f.inverseImage ≫ e
  let pPush : simplicialOvercategory (SSet.const U) ⟶ Y := eInv ≫ f.pushforward
  have hpUpperAdj :
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const U)) pUpper := by
    refine hAdj.of_categoricalEquivalences heInvEq (SSet.categoricalEquivalences.id_mem Y) ?_ ?_
    · rw [Category.comp_id, ← heProj, ← Category.assoc]
      have h := (he2.comp_right (simplicialOvercategoryProjection
        (SSet.const U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y))).symm
      rwa [Category.id_comp] at h
    · rw [Category.id_comp]
      dsimp only [pUpper]
      rw [Category.assoc]
      simpa only [Category.comp_id] using he1.comp_left f.inverseImage
  have hpPushAdj : IsQuasicategoryLeftAdjoint pUpper pPush := by
    refine f.adjunction.of_categoricalEquivalences (SSet.categoricalEquivalences.id_mem Y) heInvEq ?_ ?_
    · rw [Category.id_comp]
      dsimp only [pUpper]
      rw [Category.assoc]
      simpa only [Category.comp_id] using he1.comp_left f.inverseImage
    · rw [Category.comp_id]
      exact AreHomotopic.refl _
  have hFactor : AreHomotopic f.pushforward (e ≫ pPush) := by
    dsimp only [pPush]
    rw [← Category.assoc]
    simpa only [Category.id_comp] using (he1.comp_right f.pushforward).symm
  exact ⟨U, e, pUpper, pPush, heEq, hpUpperAdj, hpPushAdj, hFactor⟩

/-- **HTT Proposition 6.3.5.11** (printed pp. 622–623, PDF pp. 640–641).
A geometric morphism `f : GeometricMorphism X Y` between ∞-topoi is étale if and only if its
inverse image `f.inverseImage : Y ⟶ X` admits a left adjoint `fLower : X ⟶ Y` (with counit `ε`)
such that `fLower` is conservative and the push-pull formula holds for `ε`. -/
theorem GeometricMorphism.isEtale_iff {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) :
    f.IsEtale ↔
      letI : Y.Quasicategory := f.targetTopos.quasicategory
      ∃ (fLower : X ⟶ Y) (ε : AdjunctionCounitTransformation fLower f.inverseImage),
        ε.IsCounit ∧ IsConservative fLower ∧ SatisfiesPushPullFormula ε :=
  ⟨fun h ↦ h.exists_pushPull, fun ⟨fLower, ε, hε, hCons, hPP⟩ ↦
    f.isEtale_of_pushPull fLower ε hε hCons hPP⟩

end

end HigherToposTheory
