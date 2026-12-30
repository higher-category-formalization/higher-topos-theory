/-
The vertex-path argument in `mapComponents_homotopy` is adapted from
`ComponentSubcomplexComparisonTests.lean` in lean-formalizations
at add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.LeftFibrationTransportFunctor
public import Mathlib.CategoryTheory.Endomorphism
public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.HomotopyGroupoids
import LeanFormalizations.Quasicategories.TriangleEndpointEvaluation
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Hemisphere restriction for relative homotopy sets

The equator and hemispheres in [HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(April 2017, printed p. 660) can be taken to be the standard boundary, its
left cone, and the full base simplex. Their inclusions preserve the chosen last
vertex on the equator and sphere. The restriction is pointed before truncation
in the Kan model. The loop-transport action on components of a Kan fiber
has orbits given by the fibers of the component map to the total space.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
open SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The equator of the sphere in degree `i + 1`. In degree zero this is the
two-vertex simplicial set. -/
abbrev Equator (i : ℕ) : SSet.{u} := ∂Δ[i + 1]

/-- The sphere whose boundary lowers the homotopy degree by one. -/
abbrev Sphere (i : ℕ) : SSet.{u} := ∂Δ[i + 2]

/-- The hemisphere on which the lift is specified. -/
abbrev Lower (i : ℕ) : SSet.{u} := simplicialJoin Δ[0] (Equator i)

/-- The remaining hemisphere, whose map is retained after restriction. -/
abbrev Upper (i : ℕ) : SSet.{u} := Δ[i + 1]

abbrev equatorLower (i : ℕ) : Equator.{u} i ⟶ Lower i := simplicialJoinInr _ _
abbrev equatorUpper (i : ℕ) : Equator.{u} i ⟶ Upper i := (boundary (i + 1)).ι
abbrev lowerSphere (i : ℕ) : Lower.{u} i ⟶ Sphere i :=
  prefixPointJoinBoundaryToBoundary (i + 1)
abbrev upperSphere (i : ℕ) : Upper.{u} i ⟶ Sphere i := boundary.ι 0

/-- The same pushout supplies the two actual hemispheres and their common equator. -/
theorem isPushout_hemispheres (i : ℕ) :
    IsPushout (equatorLower.{u} i) (equatorUpper i) (lowerSphere i) (upperSphere i) :=
  prefixPointJoinBoundary_isPushout (i + 1)

/-- The hemisphere decomposition is a homotopy pushout in the Kan–Quillen model. -/
theorem isHomotopyPushout_hemispheres (i : ℕ) :
    IsHomotopyPushout (isPushout_hemispheres.{u} i).toCommSq :=
  by
    let : Cofibration (equatorUpper.{u} i) := (SSet.modelCategoryQuillen.cofibration_iff _).2
      inferInstance
    have cofibrant (A : SSet.{u}) : IsCofibrant A :=
      (isCofibrant_iff_of_isInitial (initial.to A) initialIsInitial).2
        ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    exact isHomotopyPushout_of_isPushout (isPushout_hemispheres i)
      (Or.inl ⟨cofibrant _, cofibrant _⟩)

/-- The last vertex on the equator is the last vertex of the full base simplex. -/
theorem equatorLastVertex_upper (i : ℕ) :
    (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ≫ equatorUpper i =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (i + 1))) := by
  rw [SSet.const_comp]
  rfl

/-- The upper hemisphere takes the chosen equatorial point to the chosen sphere point. -/
theorem equatorLastVertex_sphere (i : ℕ) :
    (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ≫
      equatorUpper i ≫ upperSphere i = SSet.const (boundaryLastVertex (i + 1)) := by
  apply (cancel_mono (boundary (i + 2)).ι).1
  rw [Category.assoc, Category.assoc, boundary.ι_ι, ← Category.assoc, equatorLastVertex_upper,
    SSet.const_comp, SSet.const_comp]
  apply congrArg SSet.const
  apply stdSimplex.obj₀Equiv.injective
  change (0 : Fin (i + 3)).succAbove (Fin.last (i + 1)) = Fin.last (i + 2)
  rw [Fin.succAbove_zero, Fin.succ_last]

/-- The lower hemisphere gives the same restriction at the specified sphere point. -/
theorem equatorLastVertex_lowerSphere (i : ℕ) :
    (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ≫
      equatorLower i ≫ lowerSphere i = SSet.const (boundaryLastVertex (i + 1)) := by
  rw [(isPushout_hemispheres i).w]
  exact equatorLastVertex_sphere i

/-- For the literal constant diagrams in the ambient quasicategory, restriction of
cones with a fixed apex yields the hemisphere pullback. This is the cone model
used by the sphere cotensor in the source slice. -/
theorem isPullback_hemisphereConeFibers (i : ℕ) {C : SSet.{u}} (x a : C _⦋0⦌) :
    IsPullback
      (coneFiberRestrictTo (lowerSphere i) (SSet.comp_const _ x) a)
      (coneFiberRestrictTo (upperSphere i) (SSet.comp_const _ x) a)
      (coneFiberRestrictTo (equatorLower i) (SSet.comp_const _ x) a)
      (coneFiberRestrictTo (equatorUpper i) (SSet.comp_const _ x) a) :=
  isPullback_coneFiberRestrictTo_of_isPushout (isPushout_hemispheres i) _ _ _ _ a

section Spaces

variable {X Y Z A B K : SSet.{u}}

private theorem pre_comp_app (a : A ⟶ B) (b : B ⟶ K) (X : SSet.{u}) :
    (pre (a ≫ b)).app X = (pre b).app X ≫ (pre a).app X := by
  apply uncurry_injective
  rw [uncurry_pre, ← curry_uncurry ((pre b).app X), curry_pre_app, uncurry_curry,
    uncurry_pre, ← Category.assoc, ← comp_whiskerRight]

/-- Evaluation on the last vertex is base change along the actual vertex
inclusion, expressed using `X^Δ[0]`. -/
abbrev pointEvaluation (b : (Δ[0] : SSet.{u}) ⟶ K) (X : SSet.{u}) :
    (ihom K).obj X ⟶ (ihom (Δ[0] : SSet.{u})).obj X := (pre b).app X

/-- Constant (K)-diagrams in a space, parametrized by (X^{Delta[0]}). -/
abbrev constantFamily (K X : SSet.{u}) :
    (ihom (Δ[0] : SSet.{u})).obj X ⟶ (ihom K).obj X :=
  (pre (stdSimplex.isTerminalObj₀.from K)).app X

/-- Strict model of the cotensor in the slice over `Y` for a Kan fibration
`p : X ⟶ Y` between Kan complexes. The second coordinate records the
constant base diagram. -/
abbrev relativeCotensor (p : X ⟶ Y) (K : SSet.{u}) : SSet.{u} :=
  pullback ((ihom K).map p) (constantFamily K Y)

/-- The printed source before truncation, with the lift of the lower hemisphere
as its first coordinate and the relative sphere of the second map as its second. -/
abbrev liftedSphere (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) : SSet.{u} :=
  pullback ((ihom (Lower i)).map f)
    (pullback.fst ((ihom (Sphere i)).map g) (constantFamily (Sphere i) Z) ≫
      (pre (lowerSphere i)).app Y)

/-- The printed target before replacing the upper hemisphere by a point.
It records the lifted equator and the map on the upper hemisphere. -/
abbrev liftedEquator (f : X ⟶ Y) (i : ℕ) : SSet.{u} :=
  pullback ((ihom (Equator i)).map f) ((pre (equatorUpper i)).app Y)

/-- Restrict the lift to the equator and the sphere to its upper hemisphere. -/
def restriction (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) : liftedSphere f g i ⟶ liftedEquator f i :=
  pullback.lift
    (pullback.fst _ _ ≫ (pre (equatorLower i)).app X)
    (pullback.snd _ _ ≫ pullback.fst _ _ ≫ (pre (upperSphere i)).app Y)
    (by
      simp only [Category.assoc, ← (pre (equatorLower i)).naturality f]
      rw [← Category.assoc, pullback.condition]
      simp only [Category.assoc, ← pre_comp_app, (isPushout_hemispheres i).w])

/-- The first projection of the boundary is restriction of the supplied lift. -/
@[reassoc (attr := simp)]
theorem restriction_fst (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    restriction f g i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre (equatorLower i)).app X :=
  pullback.lift_fst _ _ _

/-- The second projection of the boundary is restriction of the supplied sphere. -/
@[reassoc (attr := simp)]
theorem restriction_snd (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    restriction f g i ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ (pre (upperSphere i)).app Y :=
  pullback.lift_snd _ _ _

/-- The chosen point of the lower hemisphere is the same equatorial point used
by the target sphere evaluation. -/
abbrev lowerPoint (i : ℕ) : (Δ[0] : SSet.{u}) ⟶ Lower i :=
  SSet.const (boundaryLastVertex i) ≫ equatorLower i

/-- Restriction lies over the literal evaluation at the chosen point in `X`. -/
theorem restriction_over_point (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    restriction f g i ≫ pullback.fst _ _ ≫
      pointEvaluation (SSet.const (boundaryLastVertex i)) X =
    pullback.fst _ _ ≫ pointEvaluation (lowerPoint i) X := by
  rw [restriction_fst_assoc]
  simp only [pointEvaluation, lowerPoint, pre_comp_app]

private theorem constantFamily_pre (k : A ⟶ B) (X : SSet.{u}) :
    constantFamily B X ≫ (pre k).app X = constantFamily A X := by
  rw [← pre_comp_app]
  exact congrArg (fun h ↦ (pre h).app X) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem constantFamily_pointEvaluation (b : (Δ[0] : SSet.{u}) ⟶ K) (X : SSet.{u}) :
    constantFamily K X ≫ pointEvaluation b X = 𝟙 _ := by
  rw [constantFamily_pre]
  simp [constantFamily, pre]

/-- The constant diagrams give the distinguished point in the relative cotensor. -/
def relativeCotensorPoint (p : X ⟶ Y) (K : SSet.{u}) :
    (ihom (Δ[0] : SSet.{u})).obj X ⟶ relativeCotensor p K :=
  pullback.lift (constantFamily K X) ((ihom (Δ[0] : SSet.{u})).map p)
    ((pre (stdSimplex.isTerminalObj₀.from K)).naturality p).symm

@[reassoc]
private theorem relativeCotensorPoint_fst (p : X ⟶ Y) (K : SSet.{u}) :
    relativeCotensorPoint p K ≫ pullback.fst _ _ = constantFamily K X :=
  pullback.lift_fst _ _ _

/-- The constant lift and constant sphere give the point in the boundary source. -/
def liftedSpherePoint (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    (ihom (Δ[0] : SSet.{u})).obj X ⟶ liftedSphere f g i :=
  pullback.lift (constantFamily (Lower i) X)
    ((ihom (Δ[0] : SSet.{u})).map f ≫ relativeCotensorPoint g (Sphere i))
    (by
      simp only [Category.assoc, relativeCotensorPoint, pullback.lift_fst_assoc,
        constantFamily_pre]
      exact ((pre (stdSimplex.isTerminalObj₀.from (Lower i))).naturality f).symm)

/-- The constant maps on the equator and upper hemisphere give the target point. -/
def liftedEquatorPoint (f : X ⟶ Y) (i : ℕ) :
    (ihom (Δ[0] : SSet.{u})).obj X ⟶ liftedEquator f i :=
  pullback.lift (constantFamily (Equator i) X)
    ((ihom (Δ[0] : SSet.{u})).map f ≫ constantFamily (Upper i) Y)
    (by
      simp only [Category.assoc, constantFamily_pre]
      exact ((pre (stdSimplex.isTerminalObj₀.from (Equator i))).naturality f).symm)

/-- The restriction preserves the specified points, uniformly also at the
two-vertex equator. -/
theorem restriction_point (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    liftedSpherePoint f g i ≫ restriction f g i = liftedEquatorPoint f i := by
  apply pullback.hom_ext
  · simp [liftedSpherePoint, liftedEquatorPoint, Category.assoc, constantFamily_pre]
  · simp [liftedSpherePoint, liftedEquatorPoint, relativeCotensorPoint, Category.assoc,
      constantFamily_pre]

/-- Evaluation in the strict relative cotensor used at the source. -/
abbrev relativeEvaluation (g : Y ⟶ Z) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    relativeCotensor g K ⟶ (ihom (Δ[0] : SSet.{u})).obj Y :=
  pullback.fst _ _ ≫ pointEvaluation b Y

/-- Forget the lower-hemisphere lift while keeping its value at the chosen point. -/
def sourceComparison (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    liftedSphere f g i ⟶
      pullback ((ihom (Δ[0] : SSet.{u})).map f)
        (relativeEvaluation g (SSet.const (boundaryLastVertex (i + 1)))) :=
  pullback.lift (pullback.fst _ _ ≫ pointEvaluation (lowerPoint i) X) (pullback.snd _ _) (by
    simp only [pointEvaluation, Category.assoc, ← (pre (lowerPoint i)).naturality f]
    rw [← Category.assoc, pullback.condition]
    simp only [relativeEvaluation, pointEvaluation, Category.assoc, ← pre_comp_app,
      lowerPoint, Category.assoc, equatorLastVertex_lowerSphere])

/-- Fill the upper hemisphere with the constant map recorded by the relative
equator. -/
def targetComparison (f : X ⟶ Y) (i : ℕ) : relativeCotensor f (Equator i) ⟶ liftedEquator f i :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ constantFamily (Upper i) Y)
    (by rw [Category.assoc, constantFamily_pre, pullback.condition])

/-- The target comparison changes the upper hemisphere by base change, leaving
the equator lift fixed. -/
theorem isPullback_targetComparison (f : X ⟶ Y) (i : ℕ) :
    IsPullback (targetComparison f i) (pullback.snd _ _) (pullback.snd _ _)
      (constantFamily (Upper i) Y) := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback ((ihom (Equator i)).map f) ((pre (equatorUpper i)).app Y))
  simp only [pullback.lift_fst, constantFamily_pre]
  exact IsPullback.of_hasPullback _ _

private theorem anodyne_lowerPoint (i : ℕ) : anodyneExtensions (lowerPoint.{u} i) := by
  let apex : (Δ[0] : SSet.{u}) ⟶ Lower i := simplicialJoinInl _ _
  let p := stdSimplex.isTerminalObj₀.from (Lower.{u} i)
  have hApex : anodyneExtensions apex :=
    leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_simplicialJoinInl_point _)
  have hApexWeak := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hApex
  let : WeakEquivalence apex := (weakEquivalence_iff _).2 hApexWeak.2
  let : WeakEquivalence p :=
    weakEquivalence_of_precomp_of_fac (stdSimplex.isTerminalObj₀.hom_ext
      (apex ≫ p) (𝟙 _))
  have h : WeakEquivalence (lowerPoint i) :=
    weakEquivalence_of_postcomp_of_fac (stdSimplex.isTerminalObj₀.hom_ext
      (lowerPoint i ≫ p) (𝟙 _))
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
    ⟨stdSimplex.isTerminalObj₀.mono_from _, (weakEquivalence_iff _).1 h⟩

private theorem trivialFibrations_pullbackHom_of_anodyne (a : A ⟶ B) (f : X ⟶ Y)
    [Fibration f] (ha : anodyneExtensions a)
    (sq : MonoidalClosed.internalHom.PullbackObjObj a f) : trivialFibrations SSet.{u} sq.π := by
  rw [← cofibrations_rlp]
  intro U V b hb
  let : Mono b := (SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 hb)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) a b
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff pp]
  exact anodyneExtensions_pushoutObjObjι' pp ha f ((fibration_iff _).1 inferInstance)

/-- The lower-hemisphere evaluation comparison is a trivial fibration
for a Kan fibration, even with the indicated value of the lift fixed. -/
theorem trivialFibrations_sourceComparison (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] (i : ℕ) :
    trivialFibrations SSet.{u} (sourceComparison f g i) := by
  let leibniz := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (lowerPoint i) f
  let r : relativeCotensor g (Sphere i) ⟶ (ihom (Lower i)).obj Y :=
    pullback.fst _ _ ≫ (pre (lowerSphere i)).app Y
  let e := relativeEvaluation g (SSet.const (boundaryLastVertex (i + 1)))
  let f₀ := (ihom (Δ[0] : SSet.{u})).map f
  let eLower := pointEvaluation (lowerPoint i) Y
  have hEval : r ≫ eLower = e := by
    simp only [r, eLower, e, pointEvaluation, relativeEvaluation, Category.assoc,
      ← pre_comp_app, lowerPoint, equatorLastVertex_lowerSphere]
  let k : pullback f₀ e ⟶ leibniz.pt :=
    leibniz.isPullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ r)
      (by
        change pullback.fst f₀ e ≫ f₀ = (pullback.snd f₀ e ≫ r) ≫ eLower
        rw [Category.assoc, hEval, pullback.condition])
  have hk₁ : k ≫ leibniz.fst = pullback.fst f₀ e := leibniz.isPullback.lift_fst _ _ _
  have hk₂ : k ≫ leibniz.snd = pullback.snd f₀ e ≫ r := leibniz.isPullback.lift_snd _ _ _
  have hBase : IsPullback k (pullback.snd f₀ e) leibniz.snd r := by
    apply IsPullback.of_right _ hk₂ leibniz.isPullback
    rw [hk₁]
    change IsPullback (pullback.fst f₀ e) (pullback.snd f₀ e) f₀ (r ≫ eLower)
    rw [hEval]
    exact IsPullback.of_hasPullback _ _
  let fLower := (ihom (Lower i)).map f
  let π : (ihom (Lower i)).obj X ⟶ leibniz.pt := leibniz.π
  have hπ₁ : π ≫ leibniz.fst = pointEvaluation (lowerPoint i) X := leibniz.π_fst
  have hπ₂ : π ≫ leibniz.snd = fLower := leibniz.π_snd
  have hComp₁ : sourceComparison f g i ≫ pullback.fst f₀ e =
      pullback.fst fLower r ≫ pointEvaluation (lowerPoint i) X := pullback.lift_fst _ _ _
  have hComp₂ : sourceComparison f g i ≫ pullback.snd f₀ e = pullback.snd fLower r :=
    pullback.lift_snd _ _ _
  have hSquare : IsPullback (pullback.fst fLower r) (sourceComparison f g i) π k := by
    apply IsPullback.of_bot _ _ hBase
    · rw [hComp₂, hπ₂]
      exact IsPullback.of_hasPullback _ _
    · apply leibniz.hom_ext
      · rw [Category.assoc, Category.assoc, hπ₁, hk₁]
        exact hComp₁.symm
      · rw [Category.assoc, Category.assoc, hπ₂, hk₂]
        exact pullback.condition.trans
          ((congrArg (· ≫ r) hComp₂).symm.trans (Category.assoc _ _ _))
  exact (trivialFibrations _).of_isPullback hSquare
    (trivialFibrations_pullbackHom_of_anodyne _ _ (anodyne_lowerPoint i) leibniz)

private theorem anodyne_pullback_of_fibration (a : A ⟶ B) (p : K ⟶ B) [Fibration p]
    (ha : anodyneExtensions a) : anodyneExtensions (pullback.snd a p) := by
  let j : Over.mk a ⟶ Over.mk (𝟙 B) := Over.homMk a (Category.comp_id _)
  have hj := anodyneExtensions_slicePullback_of_kanFibration p j ha
  let : IsIso (pullback.snd (𝟙 B) p) := (IsPullback.of_hasPullback (𝟙 B) p).isIso_snd_of_isIso
  have h : ((Over.pullback p).map j).left ≫ pullback.snd (𝟙 B) p = pullback.snd a p := by
    exact pullback.lift_snd _ _ _
  rw [← h]
  exact anodyneExtensions.comp_mem _ _ hj (anodyneExtensions.of_isIso _)

private theorem anodyne_constantUpper [Y.KanComplex] (i : ℕ) :
    anodyneExtensions (constantFamily (Upper i) Y) := by
  let b : (Δ[0] : SSet.{u}) ⟶ Upper i := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (i + 1)))
  let p := terminal.from Y
  let : Fibration p := inferInstance
  let sq := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom b p terminalIsTerminal
  have hb : anodyneExtensions b :=
    rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_stdSimplex_lastVertex _)
  let : WeakEquivalence (pointEvaluation b Y) :=
    ((mem_trivialFibrations_iff _).1 (trivialFibrations_pullbackHom_of_anodyne b p hb sq)).2
  have h := constantFamily_pointEvaluation b Y
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
    ⟨mono_of_mono_fac h, (weakEquivalence_iff _).1 (weakEquivalence_of_postcomp_of_fac h)⟩

/-- Replacing the contractible upper hemisphere by its constant family, with
the actual value retained in the slice, gives an anodyne comparison. -/
theorem anodyne_targetComparison (f : X ⟶ Y) [Fibration f] [Y.KanComplex] (i : ℕ) :
    anodyneExtensions (targetComparison f i) := by
  let p := pullback.snd ((ihom (Equator i)).map f) ((pre (equatorUpper i)).app Y)
  let : Fibration p := inferInstanceAs (Fibration (pullback.snd _ _))
  let sq := (isPullback_targetComparison f i).flip
  have h := sq.isoPullback_hom_snd
  rw [← h]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyne_pullback_of_fibration _ p (anodyne_constantUpper i))

/-- The two comparison arrows for hemisphere restriction are weak equivalences
in the strict Kan model before truncation. -/
theorem boundary_comparisons (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Y.KanComplex] (i : ℕ) :
    WeakEquivalence (sourceComparison f g i) ∧ WeakEquivalence (targetComparison f i) :=
  ⟨((mem_trivialFibrations_iff _).1 (trivialFibrations_sourceComparison f g i)).2,
    (weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyne_targetComparison f i)).2⟩

/-- The upper-hemisphere lift with its constant image in the third space still
recorded. The equator itself and both restriction maps are unchanged. -/
abbrev liftedEquatorOver (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) : SSet.{u} :=
  pullback ((ihom (Equator i)).map f)
    (pullback.fst ((ihom (Upper i)).map g) (constantFamily (Upper i) Z) ≫
      (pre (equatorUpper i)).app Y)

/-- Forget the constant image of the upper hemisphere in the third space. -/
def forgetUpperImage (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    liftedEquatorOver f g i ⟶ liftedEquator f i :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition])

/-- Restriction of a relative cotensor also restricts its original lift and
retains its constant value in the base. -/
def relativeCotensorRestrict (p : X ⟶ Y) (a : A ⟶ B) :
    relativeCotensor p B ⟶ relativeCotensor p A :=
  pullback.lift (pullback.fst _ _ ≫ (pre a).app X) (pullback.snd _ _) (by
    rw [Category.assoc, ← (pre a).naturality p, pullback.condition_assoc, constantFamily_pre])

@[reassoc]
private theorem relativeCotensorRestrict_fst (p : X ⟶ Y) (a : A ⟶ B) :
    relativeCotensorRestrict p a ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre a).app X := pullback.lift_fst _ _ _

/-- Restriction with the constant image in the third space retained. -/
def restrictionOver (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    liftedSphere f g i ⟶ liftedEquatorOver f g i :=
  pullback.lift (pullback.fst _ _ ≫ (pre (equatorLower i)).app X)
    (pullback.snd _ _ ≫ relativeCotensorRestrict g (upperSphere i)) (by
      simp only [Category.assoc, ← (pre (equatorLower i)).naturality f, pullback.condition_assoc,
        relativeCotensorRestrict, pullback.lift_fst_assoc, ← pre_comp_app,
        (isPushout_hemispheres i).w])

@[reassoc]
theorem restrictionOver_forgetUpperImage (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    restrictionOver f g i ≫ forgetUpperImage f g i = restriction f g i := by
  apply pullback.hom_ext
  · simp [restrictionOver, forgetUpperImage]
  · simp [restrictionOver, forgetUpperImage, relativeCotensorRestrict]

/-- Postcomposition of the lift, with the original constant image retained. -/
def relativeCotensorPostcompose (f : X ⟶ Y) (g : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensor (f ≫ g) K ⟶ relativeCotensor g K :=
  pullback.lift (pullback.fst _ _ ≫ (ihom K).map f) (pullback.snd _ _) (by
    rw [Category.assoc, ← Functor.map_comp, pullback.condition])

@[reassoc]
private theorem relativeCotensorPostcompose_fst (f : X ⟶ Y) (g : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorPostcompose f g K ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (ihom K).map f := pullback.lift_fst _ _ _

/-- The comparison into the boundary source from the term of the composite,
given by the lower restriction and postcomposition over the third space. -/
def compositeSphereMap (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    relativeCotensor (f ≫ g) (Sphere i) ⟶ liftedSphere f g i :=
  pullback.lift (pullback.fst _ _ ≫ (pre (lowerSphere i)).app X)
    (relativeCotensorPostcompose f g (Sphere i)) (by
      rw [Category.assoc, ← (pre (lowerSphere i)).naturality f,
        relativeCotensorPostcompose_fst_assoc])

/-- The target point, retaining its constant value in the third space. -/
def liftedEquatorOverPoint (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    (ihom (Δ[0] : SSet.{u})).obj X ⟶ liftedEquatorOver f g i :=
  pullback.lift (constantFamily (Equator i) X)
    ((ihom (Δ[0] : SSet.{u})).map f ≫ relativeCotensorPoint g (Upper i)) (by
      simp only [Category.assoc, relativeCotensorPoint, pullback.lift_fst_assoc, constantFamily_pre]
      exact ((pre (stdSimplex.isTerminalObj₀.from (Equator i))).naturality f).symm)

/-- Restriction of a composite lift to its upper hemisphere supplies both
parts of the enhanced equator term. -/
def compositeUpperMap (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    relativeCotensor (f ≫ g) (Upper i) ⟶ liftedEquatorOver f g i :=
  pullback.lift (pullback.fst _ _ ≫ (pre (equatorUpper i)).app X)
    (relativeCotensorPostcompose f g (Upper i)) (by
      rw [Category.assoc, ← (pre (equatorUpper i)).naturality f, relativeCotensorPostcompose_fst_assoc])

@[reassoc]
theorem compositeSphereMap_restrictionOver (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    compositeSphereMap f g i ≫ restrictionOver f g i =
      relativeCotensorRestrict (f ≫ g) (upperSphere i) ≫ compositeUpperMap f g i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, restrictionOver, compositeSphereMap, compositeUpperMap,
      relativeCotensorRestrict, pullback.lift_fst, pullback.lift_fst_assoc, ← pre_comp_app,
      (isPushout_hemispheres i).w]
  · apply pullback.hom_ext
    · simp only [Category.assoc, restrictionOver, compositeSphereMap, compositeUpperMap,
        pullback.lift_snd_assoc, relativeCotensorRestrict_fst, relativeCotensorRestrict_fst_assoc,
        relativeCotensorPostcompose_fst, relativeCotensorPostcompose_fst_assoc,
        (pre (upperSphere i)).naturality f]
    · simp [Category.assoc, restrictionOver, compositeSphereMap, compositeUpperMap,
        relativeCotensorRestrict, relativeCotensorPostcompose]

@[reassoc]
theorem relativeCotensorPoint_compositeUpperMap (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    relativeCotensorPoint (f ≫ g) (Upper i) ≫ compositeUpperMap f g i =
      liftedEquatorOverPoint f g i := by
  apply pullback.hom_ext
  · simp [Category.assoc, relativeCotensorPoint, compositeUpperMap, liftedEquatorOverPoint,
      constantFamily_pre]
  · apply pullback.hom_ext
    · simp only [Category.assoc, compositeUpperMap, pullback.lift_snd_assoc,
        relativeCotensorPostcompose_fst, relativeCotensorPoint_fst, relativeCotensorPoint_fst_assoc,
        liftedEquatorOverPoint, constantFamily,
        ← (pre (stdSimplex.isTerminalObj₀.from (Upper i))).naturality f]
    · simp [Category.assoc, relativeCotensorPoint, compositeUpperMap, liftedEquatorOverPoint,
        relativeCotensorPostcompose, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- On the strict fiber of the enhanced restriction over a constant family,
glue the lower lift to the constant upper hemisphere in the original
source. The resulting lift belongs to the term of the composite. -/
theorem exists_compositeSphereLift_of_constant_restriction
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) {T : SSet.{u}}
    (a : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) (p : T ⟶ liftedSphere f g i)
    (hp : p ≫ restrictionOver f g i = a ≫ liftedEquatorOverPoint f g i) :
    ∃ l : T ⟶ relativeCotensor (f ≫ g) (Sphere i), l ≫ compositeSphereMap f g i = p := by
  let hbX := isPullback_pre_of_isPushout (isPushout_hemispheres i) X
  let hbY := isPullback_pre_of_isPushout (isPushout_hemispheres i) Y
  let hbZ := isPullback_pre_of_isPushout (isPushout_hemispheres i) Z
  have he := congrArg (· ≫ pullback.fst _ _) hp
  have he' : p ≫ pullback.fst _ _ ≫ (pre (equatorLower i)).app X =
      a ≫ constantFamily (Equator i) X := by
    simpa only [Category.assoc, restrictionOver, liftedEquatorOverPoint, pullback.lift_fst] using he
  have hu := congrArg (· ≫ pullback.snd _ _ ≫ pullback.fst _ _) hp
  have hu' : p ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ (pre (upperSphere i)).app Y =
      a ≫ (ihom (Δ[0] : SSet.{u})).map f ≫ constantFamily (Upper i) Y := by
    simpa only [Category.assoc, restrictionOver, liftedEquatorOverPoint, relativeCotensorRestrict,
      relativeCotensorPoint, pullback.lift_snd_assoc, pullback.lift_fst_assoc, pullback.lift_fst]
      using hu
  let lower := p ≫ pullback.fst _ _
  let upper := a ≫ constantFamily (Upper i) X
  let base := p ≫ pullback.snd _ _ ≫ pullback.snd _ _
  let s := hbX.lift lower upper (by simpa only [lower, upper, Category.assoc, constantFamily_pre]
    using he')
  have hlower : s ≫ (pre (lowerSphere i)).app X = lower := hbX.lift_fst _ _ _
  have hupper : s ≫ (pre (upperSphere i)).app X = upper := hbX.lift_snd _ _ _
  have hY : s ≫ (ihom (Sphere i)).map f = p ≫ pullback.snd _ _ ≫ pullback.fst _ _ := by
    apply hbY.hom_ext
    · simp only [Category.assoc, (pre (lowerSphere i)).naturality f, reassoc_of% hlower]
      exact congrArg (p ≫ ·) (pullback.condition (f := (ihom (Lower i)).map f))
    · simp only [Category.assoc, (pre (upperSphere i)).naturality f, reassoc_of% hupper]
      change (a ≫ constantFamily (Upper i) X) ≫ (ihom (Upper i)).map f = _
      rw [Category.assoc, ← (pre (stdSimplex.isTerminalObj₀.from (Upper i))).naturality f]
      exact hu'.symm
  have hZ : s ≫ (ihom (Sphere i)).map (f ≫ g) = base ≫ constantFamily (Sphere i) Z := by
    rw [Functor.map_comp, ← Category.assoc, hY]
    simp only [Category.assoc, base, pullback.condition]
  refine ⟨pullback.lift s base hZ, ?_⟩
  apply pullback.hom_ext
  · simp [compositeSphereMap, Category.assoc, hlower, lower]
  · apply pullback.hom_ext
    · simp [compositeSphereMap, relativeCotensorPostcompose_fst, Category.assoc, hY]
    · simp [compositeSphereMap, relativeCotensorPostcompose, Category.assoc, base]

/-- The equator and the constant image of the lower hemisphere specify a
lifting problem against the composite. -/
def lowerHemisphereLiftingData (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    liftedEquatorOver f g i ⟶
      pullback ((ihom (Equator i)).map (f ≫ g)) ((pre (equatorLower i)).app Z) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.snd _ _ ≫ constantFamily (Lower i) Z) (by
      rw [Functor.map_comp, pullback.condition_assoc]
      simp only [Category.assoc, ← (pre (equatorUpper i)).naturality g,
        pullback.condition_assoc, constantFamily_pre])

/-- The cotensor lifting map for the lower hemisphere and its equator. -/
abbrev lowerHemisphereLeibniz (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :=
  Functor.PullbackObjObj.ofHasPullback internalHom (equatorLower i) (f ≫ g)

set_option backward.isDefEq.respectTransparency false in
/-- A lower lift against the composite glues with the given upper hemisphere
to give the original sphere lift. This square keeps the actual hemispheres
and the actual restriction in every degree. -/
theorem isPullback_restrictionOver (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    IsPullback (pullback.fst _ _ : liftedSphere f g i ⟶ (ihom (Lower i)).obj X)
      (restrictionOver f g i)
      (lowerHemisphereLeibniz f g i).π (lowerHemisphereLiftingData f g i) := by
  let leibniz : MonoidalClosed.internalHom.PullbackObjObj (equatorLower i) (f ≫ g) :=
    lowerHemisphereLeibniz f g i
  let hbY := isPullback_pre_of_isPushout (isPushout_hemispheres i) Y
  let hbZ := isPullback_pre_of_isPushout (isPushout_hemispheres i) Z
  let p := (ihom (Equator i)).map (f ≫ g)
  let q := (pre (equatorLower i)).app Z
  have hπ₁ : leibniz.π ≫ pullback.fst p q = (pre (equatorLower i)).app X := leibniz.π_fst
  have hπ₂ : leibniz.π ≫ pullback.snd p q = (ihom (Lower i)).map (f ≫ g) := leibniz.π_snd
  have hDataFst : lowerHemisphereLiftingData f g i ≫ pullback.fst p q =
      pullback.fst _ _ := pullback.lift_fst _ _ _
  have hDataSnd : lowerHemisphereLiftingData f g i ≫ pullback.snd p q =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫ constantFamily (Lower i) Z :=
    pullback.lift_snd _ _ _
  have comm : (pullback.fst _ _ : liftedSphere f g i ⟶ _) ≫ leibniz.π =
      restrictionOver f g i ≫ lowerHemisphereLiftingData f g i := by
    apply (IsPullback.of_hasPullback p q).hom_ext
    · simp [Category.assoc, hπ₁, hDataFst, restrictionOver]
    · simp only [Category.assoc, hπ₂, hDataSnd, restrictionOver, pullback.lift_snd_assoc,
        relativeCotensorRestrict, Functor.map_comp, pullback.condition_assoc]
      rw [← (pre (lowerSphere i)).naturality g]
      simp only [pullback.condition_assoc, constantFamily_pre]
  have hConeFst (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      s.fst ≫ (pre (equatorLower i)).app X = s.snd ≫ pullback.fst _ _ := by
    simpa only [Category.assoc, hπ₁, hDataFst] using congrArg (· ≫ pullback.fst p q) s.condition
  have hConeSnd (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      s.fst ≫ (ihom (Lower i)).map (f ≫ g) =
        s.snd ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ constantFamily (Lower i) Z := by
    simpa only [Category.assoc, hπ₂, hDataSnd] using congrArg (· ≫ pullback.snd p q) s.condition
  let liftSphere : ∀ s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i),
      s.pt ⟶ (ihom (Sphere i)).obj Y := fun s ↦
    hbY.lift (s.fst ≫ (ihom (Lower i)).map f)
      (s.snd ≫ pullback.snd _ _ ≫ pullback.fst _ _) (by
        rw [Category.assoc, (pre (equatorLower i)).naturality f, ← Category.assoc,
          hConeFst, Category.assoc, pullback.condition]
        simp only [Category.assoc])
  have hlower (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      liftSphere s ≫ (pre (lowerSphere i)).app Y = s.fst ≫ (ihom (Lower i)).map f :=
    hbY.lift_fst _ _ _
  have hupper (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      liftSphere s ≫ (pre (upperSphere i)).app Y =
        s.snd ≫ pullback.snd _ _ ≫ pullback.fst _ _ := hbY.lift_snd _ _ _
  let liftRelative (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      s.pt ⟶ relativeCotensor g (Sphere i) :=
    pullback.lift (liftSphere s) (s.snd ≫ pullback.snd _ _ ≫ pullback.snd _ _) (by
      apply hbZ.hom_ext
      · simpa only [Category.assoc, (pre (lowerSphere i)).naturality g,
          reassoc_of% (hlower s), constantFamily_pre, Functor.map_comp] using hConeSnd s
      · simp only [Category.assoc, (pre (upperSphere i)).naturality g, reassoc_of% (hupper s),
          constantFamily_pre]
        exact congrArg (fun k ↦ s.snd ≫ pullback.snd _ _ ≫ k)
          (pullback.condition (f := (ihom (Upper i)).map g) (g := constantFamily (Upper i) Z)))
  let lift (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      s.pt ⟶ liftedSphere f g i :=
    pullback.lift s.fst (liftRelative s) (by
      have h : liftRelative s ≫ pullback.fst _ _ = liftSphere s := pullback.lift_fst _ _ _
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (pre (lowerSphere i)).app Y) h).trans (hlower s))).symm)
  have hf (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      lift s ≫ pullback.fst _ _ = s.fst := pullback.lift_fst _ _ _
  have hs (s : PullbackCone leibniz.π (lowerHemisphereLiftingData f g i)) :
      lift s ≫ restrictionOver f g i = s.snd := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, restrictionOver, pullback.lift_fst,
        reassoc_of% (hf s)] using hConeFst s
    · apply pullback.hom_ext
      · simp [restrictionOver, relativeCotensorRestrict, lift, liftRelative, Category.assoc, hupper]
      · simp [restrictionOver, relativeCotensorRestrict, lift, liftRelative, Category.assoc]
  refine IsPullback.of_isLimit' ⟨comm⟩
    (PullbackCone.IsLimit.mk comm lift hf hs (fun s m hm₁ hm₂ ↦ ?_))
  apply pullback.hom_ext
  · exact hm₁.trans (hf s).symm
  · apply pullback.hom_ext
    · apply hbY.hom_ext
      · simp only [lift, liftRelative, Category.assoc, pullback.lift_snd_assoc,
          pullback.lift_fst_assoc, hlower]
        have h : (pullback.fst _ _ : liftedSphere f g i ⟶ _) ≫ (ihom (Lower i)).map f =
            pullback.snd _ _ ≫ (pullback.fst _ _ ≫ (pre (lowerSphere i)).app Y) :=
          pullback.condition
        exact ((Category.assoc _ _ _).symm.trans
          ((congrArg (m ≫ ·) h.symm).trans ((reassoc_of% hm₁) ((ihom (Lower i)).map f))))
      · have h := congrArg (· ≫ pullback.snd _ _ ≫ pullback.fst _ _) hm₂
        simpa [restrictionOver, relativeCotensorRestrict, lift, liftRelative,
          Category.assoc, hupper] using h
    · have h := congrArg (· ≫ pullback.snd _ _ ≫ pullback.snd _ _) hm₂
      simpa only [restrictionOver, relativeCotensorRestrict, lift, liftRelative,
        Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd] using h

theorem mono_equatorLower (i : ℕ) : Mono (equatorLower.{u} i) := by
  have h : Mono (equatorLower.{u} i ≫ lowerSphere i) := by
    rw [(isPushout_hemispheres i).w]
    infer_instance
  exact mono_of_mono_fac (rfl : equatorLower i ≫ lowerSphere i = _)

/-- The enhanced restriction is a Kan fibration when the composite is. -/
theorem fibration_restrictionOver (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration (f ≫ g)] (i : ℕ) :
    Fibration (restrictionOver f g i) := by
  let : Mono (equatorLower.{u} i) := mono_equatorLower i
  apply (HomotopicalAlgebra.fibration_iff _).2
  exact (fibrations _).of_isPullback (isPullback_restrictionOver f g i)
    ((HomotopicalAlgebra.fibration_iff _).1 (fibration_pullbackObjObjπ _))

/-- The enhanced restriction is a trivial fibration when the composite
models an equivalence. -/
theorem trivialFibrations_restrictionOver (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : trivialFibrations SSet.{u} (f ≫ g)) (i : ℕ) :
    trivialFibrations SSet.{u} (restrictionOver f g i) := by
  let : Mono (equatorLower.{u} i) := mono_equatorLower i
  apply (trivialFibrations _).of_isPullback (isPullback_restrictionOver f g i)
  rw [← cofibrations_rlp] at h ⊢
  have hMono : cofibrations SSet.{u} = MorphismProperty.monomorphisms SSet.{u} := by
    ext A B a
    exact (HomotopicalAlgebra.cofibration_iff _).symm.trans (SSet.modelCategoryQuillen.cofibration_iff _)
  rw [hMono] at h ⊢
  exact rlp_monomorphisms_leibnizCotensor h _

/-- Forgetting the constant image of the upper hemisphere is a pullback. -/
theorem isPullback_forgetUpperImage (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    IsPullback (forgetUpperImage f g i) (pullback.snd _ _)
      (pullback.snd _ _) (pullback.fst _ _) := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback ((ihom (Equator i)).map f) ((pre (equatorUpper i)).app Y))
  have h : forgetUpperImage f g i ≫
      pullback.fst ((ihom (Equator i)).map f) ((pre (equatorUpper i)).app Y) =
      pullback.fst _ _ := pullback.lift_fst _ _ _
  change IsPullback (forgetUpperImage f g i ≫ _) _ _ _
  rw [h]
  exact IsPullback.of_hasPullback _ _

/-- The upper hemisphere is contractible. Forgetting the constant image
therefore preserves the relative equator up to an anodyne extension. -/
theorem anodyne_forgetUpperImage (f : X ⟶ Y) (g : Y ⟶ Z)
    [Fibration f] [Fibration g] [Z.KanComplex] (i : ℕ) :
    anodyneExtensions (forgetUpperImage f g i) := by
  have h : anodyneExtensions
      (pullback.fst ((ihom (Upper i)).map g) (constantFamily (Upper i) Z)) := by
    let hb := (IsPullback.of_hasPullback ((ihom (Upper i)).map g)
      (constantFamily (Upper i) Z)).flip
    rw [← hb.isoPullback_hom_snd]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
      (anodyne_pullback_of_fibration _ _ (anodyne_constantUpper i))
  let hb := (isPullback_forgetUpperImage f g i).flip
  rw [← hb.isoPullback_hom_snd]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyne_pullback_of_fibration _ _ h)

private theorem weakEquivalence_relativeCotensorPoint_upper (p : X ⟶ Y)
    [Fibration p] [X.KanComplex] [Y.KanComplex] (i : ℕ) :
    WeakEquivalence (relativeCotensorPoint p (Upper i)) := by
  let b := (ihom (Upper i)).map p
  let a := constantFamily (Upper i) Y
  let sq := (IsPullback.of_hasPullback b a).flip
  have h : anodyneExtensions (pullback.fst b a) := by
    rw [← sq.isoPullback_hom_snd]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
      (anodyne_pullback_of_fibration _ _ (anodyne_constantUpper i))
  let : WeakEquivalence (pullback.fst b a) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h).2
  let : WeakEquivalence (constantFamily (Upper i) X) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_constantUpper i)).2
  exact weakEquivalence_of_postcomp_of_fac (show
    relativeCotensorPoint p (Upper i) ≫ pullback.fst b a = constantFamily (Upper i) X from
    pullback.lift_fst _ _ _)

private theorem relativeCotensorPoint_evaluation (p : X ⟶ Y)
    (b : (Δ[0] : SSet.{u}) ⟶ K) :
    relativeCotensorPoint p K ≫ relativeEvaluation p b = 𝟙 _ := by
  rw [relativeEvaluation, ← Category.assoc,
    show relativeCotensorPoint p K ≫ pullback.fst _ _ =
      constantFamily K X from pullback.lift_fst _ _ _, constantFamily_pointEvaluation]

private theorem kanComplex_liftedEquatorOver (f : X ⟶ Y) (g : Y ⟶ Z)
    [Fibration f] [Fibration g] [Z.KanComplex] (i : ℕ) :
    (liftedEquatorOver f g i).KanComplex := by
  let : (relativeCotensor g (Upper i)).KanComplex :=
    isFibrant_of_fibration
      (pullback.snd ((ihom (Upper i)).map g) (constantFamily (Upper i) Z))
  exact isFibrant_of_fibration (pullback.snd ((ihom (Equator i)).map f)
    (pullback.fst ((ihom (Upper i)).map g) (constantFamily (Upper i) Z) ≫
      (pre (equatorUpper i)).app Y))

/-- When the long edge is a trivial Kan fibration, the hemisphere boundary
itself is a weak equivalence, including for the two-vertex equator. -/
theorem weakEquivalence_restriction_of_trivialComposite (f : X ⟶ Y) (g : Y ⟶ Z)
    [Fibration f] [Fibration g] [Z.KanComplex]
    (h : trivialFibrations SSet.{u} (f ≫ g)) (i : ℕ) :
    WeakEquivalence (restriction f g i) := by
  rw [← restrictionOver_forgetUpperImage]
  let : WeakEquivalence (restrictionOver f g i) :=
    ((mem_trivialFibrations_iff _).1 (trivialFibrations_restrictionOver f g h i)).2
  let : WeakEquivalence (forgetUpperImage f g i) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_forgetUpperImage f g i)).2
  infer_instance

private theorem bijective_mapComponents_of_weakEquivalence {A B : SSet.{u}}
    (a : A ⟶ B) [WeakEquivalence a] : Function.Bijective (mapπ₀ a) := by
  apply (isIso_iff_bijective (π₀Functor.map a)).1
  apply simplicialGeometricWeakEquivalences_invertedBy_components
  exact (weakEquivalence_iff _).1 (show WeakEquivalence a from inferInstance)

/-- The component map induced by the printed restriction and its two
specified comparison arrows. -/
def boundaryComponents (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Y.KanComplex] (i : ℕ) :
    π₀ (pullback ((ihom (Δ[0] : SSet.{u})).map f)
      (relativeEvaluation g (SSet.const (boundaryLastVertex (i + 1))))) →
      π₀ (relativeCotensor f (Equator i)) := by
  let : WeakEquivalence (sourceComparison f g i) := (boundary_comparisons f g i).1
  let : WeakEquivalence (targetComparison f i) := (boundary_comparisons f g i).2
  exact (Equiv.ofBijective _ (bijective_mapComponents_of_weakEquivalence
    (targetComparison f i))).symm ∘ mapπ₀ (restriction f g i) ∘
    (Equiv.ofBijective _ (bijective_mapComponents_of_weakEquivalence (sourceComparison f g i))).symm

/-- Both comparisons identify the induced map with the actual restriction
on every component of the hemisphere lift. -/
theorem boundaryComponents_apply (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Y.KanComplex]
    (i : ℕ) (c : π₀ (liftedSphere f g i)) :
    mapπ₀ (targetComparison f i) (boundaryComponents f g i (mapπ₀ (sourceComparison f g i) c)) =
      mapπ₀ (restriction f g i) c := by
  simp [boundaryComponents, Function.comp_apply, Equiv.ofBijective_apply_symm_apply]

/-- The split comparison on components is the actual boundary map in every
degree. Its inverse goes from the equator term to the sphere term. -/
theorem bijective_boundaryComponents_of_trivialComposite (f : X ⟶ Y) (g : Y ⟶ Z)
    [Fibration f] [Fibration g] [Y.KanComplex] [Z.KanComplex]
    (h : trivialFibrations SSet.{u} (f ≫ g)) (i : ℕ) :
    Function.Bijective (boundaryComponents f g i) := by
  let : WeakEquivalence (restriction f g i) := weakEquivalence_restriction_of_trivialComposite f g h i
  exact (Equiv.bijective _).comp
    ((bijective_mapComponents_of_weakEquivalence (restriction f g i)).comp (Equiv.bijective _))

end Spaces

section PointedSetTail

open KanHomotopyCategory

-- An interval homotopy gives a path on each vertex, hence equality on components.
private theorem mapComponents_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  induction c using π₀.rec with | mk x => ?_
  rw [mapπ₀_mk, mapπ₀_mk]
  have path : π₀.mk ((ι₀ (X := X)).app _ x) = π₀.mk ((ι₁ (X := X)).app _ x) :=
    π₀.sound (Edge.mk ((Edge.id x).edge, stdSimplex.edge 1 0 1 (by decide))
      (Prod.ext (Edge.id x).src_eq (stdSimplex.obj₀Equiv.injective rfl))
      (Prod.ext (Edge.id x).tgt_eq (stdSimplex.obj₀Equiv.injective rfl)))
  have image := congrArg (mapπ₀ H.h) path
  change π₀.mk (((ι₀ (X := X)) ≫ H.h).app _ x) =
    π₀.mk (((ι₁ (X := X)) ≫ H.h).app _ x) at image
  rwa [H.h₀, H.h₁] at image

/-- Take connected components of a Kan complex and of an actual homotopy class. -/
@[expose]
def kanComponents : KanHomotopyCategory.{u} ⥤ Type u where
  obj X := π₀ X.obj
  map {X Y} := Quot.lift (fun f : X.obj ⟶ Y.obj ↦ π₀Functor.map f)
    (fun _ _ ⟨H⟩ ↦ by
      apply ConcreteCategory.hom_ext
      intro c
      change mapπ₀ _ c = mapπ₀ _ c
      exact congrFun (mapComponents_homotopy H) c)
  map_id _ := π₀Functor.map_id _
  map_comp f g := by
    induction f using Quot.inductionOn
    induction g using Quot.inductionOn
    exact π₀Functor.map_comp _ _

/-- The action on components of a Kan fiber uses transport of the original
left fibration along loops in the base. When the base is Kan, its loop group
is the automorphism group of the basepoint in its homotopy category. -/
@[instance_reducible]
def fiberComponentAction {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (y : Y _⦋0⦌) : MulAction (Aut (SSet.HomotopyCategory.mk y))
      (π₀ (pullback p (SSet.yonedaEquiv.symm y))) := by
  let T := leftFibrationTransportFunctor p hp ⋙ kanComponents
  exact
    { smul := fun a c ↦ T.map a.asIso.hom c
      one_smul := fun c ↦ by
        change T.map (𝟙 (SSet.HomotopyCategory.mk y)) c = c
        rw [T.map_id]
        rfl
      mul_smul := fun a b c ↦ by
        change T.map (b.asIso.hom ≫ a.asIso.hom) c = T.map a.asIso.hom (T.map b.asIso.hom c)
        rw [T.map_comp]
        rfl }

private theorem sourceComponent_bijective {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    {y y' : Y _⦋0⦌} (e : Edge y y') :
    Function.Bijective (mapπ₀ (edgeSourceEvaluation p e)) := by
  let q := edgeSectionEvaluation p (SSet.yonedaEquiv.symm e.edge) 1
  have hq := rlp_monomorphisms_edgeSectionEvaluation_source p hp (SSet.yonedaEquiv.symm e.edge)
  let : Fibration q := (SSet.modelCategoryQuillen.fibration_iff q).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hq)
  have hWeak := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration q).1 hq
  let : WeakEquivalence q := (weakEquivalence_iff _).2 hWeak
  apply (isIso_iff_bijective (π₀Functor.map (edgeSourceEvaluation p e))).1
  apply simplicialGeometricWeakEquivalences_invertedBy_components
  have h : WeakEquivalence (edgeSourceEvaluation p e) := by
    unfold edgeSourceEvaluation
    change WeakEquivalence (q ≫ eqToHom _)
    infer_instance
  exact (weakEquivalence_iff _).1 h

/-- On the components represented by any lift of the edge, the transport
functor sends its source component to its target component. -/
theorem transport_component_of_lift {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    {y y' : Y _⦋0⦌} (e : Edge y y')
    (z : π₀ (sectionSpace p (SSet.yonedaEquiv.symm e.edge))) :
    ((leftFibrationTransportFunctor p hp ⋙ kanComponents).map (SSet.HomotopyCategory.homMk e))
      (mapπ₀ (edgeSourceEvaluation p e) z) = mapπ₀ (edgeTargetEvaluation p e) z := by
  let q := edgeSectionEvaluation p (SSet.yonedaEquiv.symm e.edge) 1
  obtain ⟨s, hs⟩ := exists_section_edgeSectionEvaluation_source p hp (SSet.yonedaEquiv.symm e.edge)
  let r := eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) (edgeMap_source e).symm) ≫ s
  have hr : r ≫ edgeSourceEvaluation p e = 𝟙 _ := by
    simp only [r, edgeSourceEvaluation, Category.assoc]
    erw [← Category.assoc s, hs, Category.id_comp, eqToHom_trans]
    rfl
  change kanComponents.map ((leftFibrationTransportFunctor p hp).map (SSet.HomotopyCategory.homMk e)) _ = _
  rw [leftFibrationTransportFunctor_map_homMk, ← transportOnEdge_eq_of_sourceSection p hp e r hr]
  change mapπ₀ (r ≫ edgeTargetEvaluation p e) (mapπ₀ (edgeSourceEvaluation p e) z) = _
  rw [mapπ₀_comp_apply]
  congr 1
  apply (sourceComponent_bijective p hp e).1
  rw [← mapπ₀_comp_apply, hr, mapπ₀_id_apply]

@[reassoc]
private theorem pointRestriction (i : Fin 2) :
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[0] : SSet.{u})) ≫ stdSimplex.δ i ▷ (Δ[0] : SSet.{u}) =
    stdSimplex.δ i ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from _) := by
  have hPoint : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id, hPoint, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem homMk_surjective {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : Edge x y, SSet.HomotopyCategory.homMk e = f := by
  let I := homotopyCategoryIsoEdgeHomotopyCategory X
  let F := I.hom.toFunctor
  let : F.IsEquivalence := (Cat.equivOfIso I).isEquivalence_functor
  obtain ⟨e, he⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    (X := (SSet.truncation 2).obj X) (x₀ := x) (x₁ := y) (F.map f)
  refine ⟨Edge.ofTruncated e, F.map_injective ?_⟩
  exact (homotopyCategoryIsoEdgeHomotopyCategory_hom_map (Edge.ofTruncated e)).trans he

private theorem mapComponents_totalEndpoints {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (c : π₀ (sectionSpace p g)) :
    mapπ₀ (edgeSectionEvaluationToTotal p g 1) c = mapπ₀ (edgeSectionEvaluationToTotal p g 0) c := by
  induction c using π₀.rec with | mk x => ?_
  let z := SSet.yonedaEquiv.symm x
  let A := (sectionSpaceHomEquiv p g Δ[0] z).val
  let k := CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ A
  have hk (i : Fin 2) : stdSimplex.δ i ≫ k = z ≫ edgeSectionEvaluationToTotal p g i := by
    rw [edgeSectionEvaluationToTotal_comp, pointRestriction_assoc]
  have hfaces (i : Fin 2) : X.δ i (SSet.yonedaEquiv k) =
      (edgeSectionEvaluationToTotal p g i).app _ x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hk, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [mapπ₀_mk, mapπ₀_mk]
  exact π₀.sound (Edge.mk (SSet.yonedaEquiv k) (hfaces 1) (hfaces 0))

/-- The component map from the fiber to the total space is constant on each
orbit of the actual loop action. -/
theorem fiberComponentAction_preserves_total {X Y : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (y : Y _⦋0⦌) (a : Aut (SSet.HomotopyCategory.mk y))
    (c : π₀ (pullback p (SSet.yonedaEquiv.symm y))) :
    mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) ((fiberComponentAction p hp y).smul a c) =
      mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) c := by
  obtain ⟨loop, hLoop⟩ := homMk_surjective a.asIso.hom
  obtain ⟨z, rfl⟩ := (sourceComponent_bijective p hp loop).2 c
  change mapπ₀ _ (((leftFibrationTransportFunctor p hp ⋙ kanComponents).map a.asIso.hom) _) = _
  have h := transport_component_of_lift p hp loop z
  rw [hLoop] at h
  let j := mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y))
  refine (congrArg j h).trans ?_
  dsimp only [j]
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, edgeTargetEvaluation_fst, edgeSourceEvaluation_fst]
  exact (mapComponents_totalEndpoints p _ z).symm

private theorem exists_edge_of_sameComponent {X : SSet.{u}} [X.KanComplex] {x x' : X _⦋0⦌}
    (h : π₀.mk x = π₀.mk x') : Nonempty (Edge x x') := by
  let : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hRel := (π₀.mk_eq_mk_iff x x').1 h
  clear h
  have hHom : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x') := by
    induction hRel with
    | rel _ _ he =>
      obtain ⟨e⟩ := he
      exact ⟨SSet.HomotopyCategory.homMk e⟩
    | refl _ => exact ⟨𝟙 _⟩
    | symm _ _ _ he =>
      obtain ⟨e⟩ := he
      exact ⟨inv e⟩
    | trans _ _ _ _ _ h₁ h₂ =>
      obtain ⟨e⟩ := h₁
      obtain ⟨f⟩ := h₂
      exact ⟨e ≫ f⟩
  obtain ⟨f⟩ := hHom
  obtain ⟨e, _⟩ := homMk_surjective f
  exact ⟨e⟩

private theorem projected_fiberVertex {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌)
    (v : (pullback p (SSet.yonedaEquiv.symm y)) _⦋0⦌) :
    p.app _ ((pullback.fst p (SSet.yonedaEquiv.symm y)).app _ v) = y := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := p) (g := SSet.yonedaEquiv.symm y)) (op ⦋0⦌)) v
  change _ = (SSet.yonedaEquiv.symm y).app _ ((pullback.snd p (SSet.yonedaEquiv.symm y)).app _ v) at h
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  let t := (pullback.snd p (SSet.yonedaEquiv.symm y)).app (op ⦋0⦌) v
  have ht : (SSet.yonedaEquiv.symm y).app (op ⦋0⦌) t = y := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
    have hid : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    simp [hid]
  exact h.trans ht

/-- In the Kan model the fibers of the map on components to the total space
are exactly the orbits of the loop action. This uses actual edge lifts, including
when neither component is the chosen base component. -/
theorem fiberComponentAction_orbit_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (y : Y _⦋0⦌)
    (c d : π₀ (pullback p (SSet.yonedaEquiv.symm y))) :
    mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) c =
      mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) d ↔
      ∃ a : Aut (SSet.HomotopyCategory.mk y), (fiberComponentAction p hp y).smul a c = d := by
  constructor
  · obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    obtain ⟨w, rfl⟩ := π₀.mk_surjective d
    let b := SSet.yonedaEquiv.symm y
    let proj := pullback.fst p b
    intro h
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using h)
    let loop : Edge y y := Edge.mk (e.map p).edge
      ((e.map p).src_eq.trans (projected_fiberVertex p y v))
      ((e.map p).tgt_eq.trans (projected_fiberVertex p y w))
    let g := SSet.yonedaEquiv.symm loop.edge
    let eMap := SSet.yonedaEquiv.symm e.edge
    have hg : eMap ≫ p = g := SSet.yonedaEquiv_symm_comp _ _
    let eFamily := CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ eMap
    have hFamily : eFamily ≫ p = CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) ≫ g := by
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hg)
    let z := (sectionSpaceHomEquiv p g Δ[0]).symm ⟨eFamily, hFamily⟩
    have hEnds (i : Fin 2) : z ≫ edgeSectionEvaluationToTotal p g i = stdSimplex.δ i ≫ eMap := by
      rw [edgeSectionEvaluationToTotal_comp, Equiv.apply_symm_apply, ← Category.assoc,
        pointRestriction, Category.assoc]
      simp only [eFamily, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have hv : z ≫ edgeSourceEvaluation p loop = SSet.yonedaEquiv.symm v := by
      apply pullback.hom_ext
      · rw [Category.assoc, edgeSourceEvaluation_fst]
        change z ≫ edgeSectionEvaluationToTotal p g 1 = SSet.yonedaEquiv.symm v ≫ proj
        rw [hEnds, SSet.yonedaEquiv_symm_comp]
        exact e.δ_one_yonedaEquiv_symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hw : z ≫ edgeTargetEvaluation p loop = SSet.yonedaEquiv.symm w := by
      apply pullback.hom_ext
      · rw [Category.assoc, edgeTargetEvaluation_fst]
        change z ≫ edgeSectionEvaluationToTotal p g 0 = SSet.yonedaEquiv.symm w ≫ proj
        rw [hEnds, SSet.yonedaEquiv_symm_comp]
        exact e.δ_zero_yonedaEquiv_symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let : IsGroupoid Y.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
    refine ⟨Aut.of (asIso (SSet.HomotopyCategory.homMk loop)), ?_⟩
    have hSource : mapπ₀ (edgeSourceEvaluation p loop) (π₀.mk (SSet.yonedaEquiv z)) = π₀.mk v := by
      rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]
    have hTarget : mapπ₀ (edgeTargetEvaluation p loop) (π₀.mk (SSet.yonedaEquiv z)) = π₀.mk w := by
      rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply]
    change ((leftFibrationTransportFunctor p hp ⋙ kanComponents).map
      (SSet.HomotopyCategory.homMk loop)) (π₀.mk v) = π₀.mk w
    let act : π₀ (pullback p b) → π₀ (pullback p b) :=
      (leftFibrationTransportFunctor p hp ⋙ kanComponents).map (SSet.HomotopyCategory.homMk loop)
    change act (π₀.mk v) = π₀.mk w
    exact (congrArg act hSource.symm).trans ((transport_component_of_lift p hp loop _).trans hTarget)
  · rintro ⟨a, rfl⟩
    exact (fiberComponentAction_preserves_total p hp y a c).symm

/-- Exactness at the components of the total space. The preimage of the base
component consists exactly of the components represented in the strict fiber. -/
theorem mapComponents_fiber_range_iff {X Y : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (y : Y _⦋0⦌) (c : π₀ X) :
    (∃ d, mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) d = c) ↔
      mapπ₀ p c = π₀.mk y := by
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨v, rfl⟩ := π₀.mk_surjective d
    rw [mapπ₀_mk, mapπ₀_mk, projected_fiberVertex]
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    intro h
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using h)
    let a := p.app (op ⦋0⦌) x
    let v₀ : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.yonedaEquiv.symm a) :=
      pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 _)
        (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])
    let v := SSet.yonedaEquiv v₀
    obtain ⟨z, hz⟩ := (sourceComponent_bijective p hp e).2 (π₀.mk v)
    refine ⟨mapπ₀ (edgeTargetEvaluation p e) z, ?_⟩
    rw [← mapπ₀_comp_apply, edgeTargetEvaluation_fst, ← mapComponents_totalEndpoints,
      ← edgeSourceEvaluation_fst, mapπ₀_comp_apply, hz, mapπ₀_mk]
    congr 1
    rw [← SSet.yonedaEquiv_comp,
      show v₀ ≫ pullback.fst p (SSet.yonedaEquiv.symm a) = SSet.yonedaEquiv.symm x from
      pullback.lift_fst _ _ _, Equiv.apply_symm_apply]

/-- Exactness at the chosen component of the fiber is an orbit statement.
The map out of the acting group sends a loop to its transport of the
specified fiber component. -/
theorem fiberComponentAction_orbitMap_range_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (y : Y _⦋0⦌)
    (base c : π₀ (pullback p (SSet.yonedaEquiv.symm y))) :
    (∃ a : Aut (SSet.HomotopyCategory.mk y), (fiberComponentAction p hp y).smul a base = c) ↔
      mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) c =
        mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm y)) base :=
  (fiberComponentAction_orbit_iff p hp y base c).symm.trans eq_comm

/-- Equality of two values of the connecting map is detected by the strict
fiber of the hemisphere lifting fibration over the specified value. -/
theorem boundaryComponents_fiber_range_iff {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Fibration g] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (q : (liftedEquatorOver f g i) _⦋0⦌) (c : π₀ (liftedSphere f g i)) :
    (∃ d, mapπ₀ (pullback.fst (restrictionOver f g i) (SSet.yonedaEquiv.symm q)) d = c) ↔
      mapπ₀ (targetComparison f i) (boundaryComponents f g i (mapπ₀ (sourceComparison f g i) c)) =
        mapπ₀ (forgetUpperImage f g i) (π₀.mk q) := by
  let : (liftedEquatorOver f g i).KanComplex := kanComplex_liftedEquatorOver f g i
  let : Fibration (restrictionOver f g i) := fibration_restrictionOver f g i
  have hp : leftFibrations (restrictionOver f g i) :=
    (kanFibrations_eq_left_inf_right.le _
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)).1
  rw [mapComponents_fiber_range_iff _ hp, boundaryComponents_apply,
    ← restrictionOver_forgetUpperImage, mapπ₀_comp_apply]
  let : WeakEquivalence (forgetUpperImage f g i) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_forgetUpperImage f g i)).2
  exact ((bijective_mapComponents_of_weakEquivalence (forgetUpperImage f g i)).1.eq_iff).symm

/-- A class killed by the actual boundary comes from the actual sphere term
of the composite. The constant family is taken at the specified source point. -/
theorem exists_compositeSphereComponent_of_boundary_eq {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Fibration g] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : ((ihom (Δ[0] : SSet.{u})).obj X) _⦋0⦌) (c : π₀ (liftedSphere f g i))
    (hc : mapπ₀ (targetComparison f i) (boundaryComponents f g i
        (mapπ₀ (sourceComparison f g i) c)) =
      mapπ₀ (forgetUpperImage f g i) (mapπ₀ (liftedEquatorOverPoint f g i) (π₀.mk a))) :
    ∃ d : π₀ (relativeCotensor (f ≫ g) (Sphere i)), mapπ₀ (compositeSphereMap f g i) d = c := by
  let q := (liftedEquatorOverPoint f g i).app (op ⦋0⦌) a
  obtain ⟨d, hd⟩ := (boundaryComponents_fiber_range_iff f g i q c).2
    (by simpa only [q, mapπ₀_mk] using hc)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective d
  let b := SSet.yonedaEquiv.symm a
  let v := SSet.yonedaEquiv.symm w
  let r := restrictionOver f g i
  let p := v ≫ pullback.fst r (SSet.yonedaEquiv.symm q)
  have hp : p ≫ r = b ≫ liftedEquatorOverPoint f g i := by
    have hq : SSet.yonedaEquiv.symm q = b ≫ liftedEquatorOverPoint f g i :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [← hq]
    change (v ≫ pullback.fst r (SSet.yonedaEquiv.symm q)) ≫ r = _
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (v ≫ pullback.snd r (SSet.yonedaEquiv.symm q)) (𝟙 _),
      Category.id_comp]
  obtain ⟨l, hl⟩ := exists_compositeSphereLift_of_constant_restriction f g i b p hp
  refine ⟨π₀.mk (SSet.yonedaEquiv l), ?_⟩
  rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hl]
  simpa only [p, v, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, mapπ₀_mk] using hd

set_option backward.isDefEq.respectTransparency false in
/-- At the sphere term immediately preceding the boundary, the image of the
composite term is its kernel. The base component is specified by evaluation
at the original last vertex. -/
theorem compositeSphereComponent_range_iff {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] [Fibration g]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : ((ihom (Δ[0] : SSet.{u})).obj X) _⦋0⦌) (c : π₀ (liftedSphere f g i))
    (ha : mapπ₀ (pullback.fst _ _ ≫ pointEvaluation (lowerPoint i) X) c = π₀.mk a) :
    (∃ d : π₀ (relativeCotensor (f ≫ g) (Sphere i)), mapπ₀ (compositeSphereMap f g i) d = c) ↔
      mapπ₀ (targetComparison f i)
        (boundaryComponents f g i (mapπ₀ (sourceComparison f g i) c)) =
      mapπ₀ (forgetUpperImage f g i) (mapπ₀ (liftedEquatorOverPoint f g i) (π₀.mk a)) := by
  refine ⟨?_, exists_compositeSphereComponent_of_boundary_eq f g i a c⟩
  rintro ⟨d, rfl⟩
  let b : (Δ[0] : SSet.{u}) ⟶ Upper i :=
    SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (i + 1)))
  let r := relativeCotensorRestrict (f ≫ g) (upperSphere i)
  let p := relativeCotensorPoint (f ≫ g) (Upper i)
  let e := relativeEvaluation (f ≫ g) b
  have hEval : r ≫ e = compositeSphereMap f g i ≫
      pullback.fst _ _ ≫ pointEvaluation (lowerPoint i) X := by
    have hb : b = (SSet.const (boundaryLastVertex i)) ≫ equatorUpper i :=
      (equatorLastVertex_upper i).symm
    simp only [r, e, relativeEvaluation, Category.assoc, relativeCotensorRestrict_fst_assoc,
      compositeSphereMap, pullback.lift_fst_assoc, pointEvaluation, ← pre_comp_app, hb, lowerPoint,
      equatorLastVertex_lowerSphere, Category.assoc, equatorLastVertex_sphere]
  let : WeakEquivalence p := weakEquivalence_relativeCotensorPoint_upper (f ≫ g) i
  have hp : p ≫ e = 𝟙 _ := relativeCotensorPoint_evaluation _ _
  have hBase : mapπ₀ r d = mapπ₀ p (π₀.mk a) := by
    let : WeakEquivalence e := weakEquivalence_of_precomp_of_fac hp
    apply (bijective_mapComponents_of_weakEquivalence e).1
    simpa only [← mapπ₀_comp_apply, hEval, hp, mapπ₀_id_apply] using ha
  rw [boundaryComponents_apply, ← restrictionOver_forgetUpperImage,
    ← mapπ₀_comp_apply, compositeSphereMap_restrictionOver_assoc, mapπ₀_comp_apply, hBase,
    ← mapπ₀_comp_apply, ← mapπ₀_comp_apply, relativeCotensorPoint_compositeUpperMap_assoc,
    mapπ₀_comp_apply]

end PointedSetTail

end

end HigherToposTheory.RelativeHomotopyBoundary
