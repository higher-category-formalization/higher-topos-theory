module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.ArrowPullbacks
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointedEvaluationTriangles
import HigherToposTheory.Chapter4.PointedYonedaTriangles
import HigherToposTheory.Chapter5.KappaClosed
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CoherentSquareShapes
import LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Truncated morphisms of ∞-categories

[HTT §5.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=512) (April 9, 2017 edition,
printed pp. 494–496, PDF pp. 512–514): Remark 5.5.6.4, Definition 5.5.6.8, Remark 5.5.6.9,
Remark 5.5.6.10, Lemma 5.5.6.11, Remark 5.5.6.12, Example 5.5.6.13, Lemma 5.5.6.14,
Lemma 5.5.6.15, and Proposition 5.5.6.16.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  boundaryLastVertex cylinderMappingFiber cylinderMappingFiberHomEquiv
  hasSimplicialHomotopyInverse_of_iso_square hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  isIso_toKanHomotopyCategory_map_iff_of_kan iteratedOvercategoryIso
  iteratedOvercategoryIso_hom_comp_restrict kanComplex_standardPoint
  kanFibration_pullback_fst kanFibration_pullback_snd
  leftJoinExtensions leftJoinExtensionsProjection leftJoinExtensionsRestrict
  overcategoryConeDiagram quasicategory_op rightFibrations_rightMappingSpaceOverEdgeToTarget
  rightMappingSpaceOverEdge rightMappingSpaceOverEdgeSection rightMappingSpaceOverEdgeSection_comp
  rightMappingSpaceOverEdgeToSource rightMappingSpaceOverEdgeToTarget
  rightMappingSpacePostcompose rightMappingSpaceToCylinderFiber
  rlp_monomorphisms_of_fibration_of_homotopyInverse rlp_rightMappingSpaceOverEdgeToSource
  toKanHomotopyCategory)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: `k`-truncated maps of Kan complexes (Definition 5.5.6.8) -/

/-- **HTT Definition 5.5.6.8 (for Kan complexes).** A map `f : X ⟶ Y` of Kan complexes is
`k`-truncated if every homotopy fiber of `f` (realized as the strict fiber of any Kan fibration
replacement `R : KanFibrationReplacement f` over any vertex `y : Y _⦋0⦌`) is `k`-truncated. -/
@[expose] def IsTruncatedKanMap (k : ℤ) {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R : KanFibrationReplacement f) (y : Y _⦋0⦌),
    IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))

/-- Defining criterion of `IsTruncatedKanMap` (HTT Definition 5.5.6.8). -/
theorem isTruncatedKanMap_iff (k : ℤ) {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsTruncatedKanMap k f ↔
      ∀ (R : KanFibrationReplacement f) (y : Y _⦋0⦌),
        IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) :=
  Iff.rfl

private theorem kanComplex_vertexFiber {E Y : SSet.{u}} [Y.KanComplex]
    (p : E ⟶ Y) [Fibration p] (y : Y _⦋0⦌) :
    (pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration (pullback.snd p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) :=
    kanFibration_pullback_snd p _
  exact isFibrant_of_fibration (pullback.snd p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))

private theorem hasSimplicialHomotopyInverse_comp_of_kan {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  have : IsIso (toKanHomotopyCategory.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have : IsIso (toKanHomotopyCategory.map g) := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (f ≫ g)).1
    (by rw [Functor.map_comp]; infer_instance)

private theorem hasSimplicialHomotopyInverse_of_comp_right {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  have : IsIso (toKanHomotopyCategory.map g) := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  have h1 : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem hasSimplicialHomotopyInverse_of_comp_left {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g := by
  have : IsIso (toKanHomotopyCategory.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have h1 : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem hasSimplicialHomotopyInverse_iff_of_homotopy {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] {f g : A ⟶ B}
    (h : Nonempty (SSet.Homotopy f g)) :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse g := by
  let U : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let V : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  have heq : LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := U) (Y := V) f =
      LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := U) (Y := V) g :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_eq_iff_homotopy
      (X := U) (Y := V) f g).2 h
  rw [← LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V),
    ← LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V),
    heq]

private theorem anodyneExtensions_δ_zero_local :
    SSet.anodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  intro X Y p hp
  have hfib : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  have h1 : HasLiftingProperty (horn.{u} 1 1).ι p :=
    ((SSet.modelCategoryQuillen.fibration_iff p).1 hfib) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J 1 1)
  have h10 : Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) = horn.{u} 1 1 := by
    ext ⟨⟨m⟩⟩ x
    simp only [Subfunctor.range_obj, Set.mem_range, mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨0, by decide, ?_⟩
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne (0 : Fin 2) (y j) hj
    · rintro ⟨i, hi, hne⟩
      have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0
      refine ⟨stdSimplex.isTerminalObj₀.from _ |>.app _ x, ?_⟩
      apply stdSimplex.ext
      intro j
      have hne0 : x j ≠ 0 := fun h ↦ hne ⟨j, h⟩
      have hx1 : x j = 1 := Fin.ext (by have := (x j).isLt; omega)
      rw [hx1]; rfl
  let l : (Δ[0] : SSet.{u}) ⟶ (horn.{u} 1 1 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (le_of_eq h10)
  have hl_ι : l ≫ (horn.{u} 1 1).ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
  let r : (horn.{u} 1 1 : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hlr : l ≫ r = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hrl : r ≫ l = 𝟙 _ := (cancel_mono (horn.{u} 1 1).ι).1 (by
    rw [Category.assoc, hl_ι, Category.id_comp]
    apply SSet.hom_ext; intro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨z, hz⟩ : x.val ∈ (Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2))).obj _ := by
      rw [h10]; exact x.property
    change ((stdSimplex.δ (0 : Fin 2)).app _ (r.app _ x)) = x.val
    rw [← hz]
    have hrz : r.app (op ⦋m⦌) x = z := by
      apply stdSimplex.ext; intro j
      exact Fin.ext (by omega)
    rw [hrz])
  have : IsIso l := ⟨r, hlr, hrl⟩
  rw [← hl_ι]
  infer_instance

private theorem stdSimplex_δ_zero_eq_const :
    stdSimplex.δ.{u} (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem stdSimplex_δ_one_eq_const :
    stdSimplex.δ.{u} (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem whiskerLeft_δ_zero_eq_local (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X (Δ[0] : SSet.{u}) ≫ (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · simp [SSet.ι₁, stdSimplex_δ_zero_eq_const, SSet.comp_const]

/-- Any two Kan fibration replacements of the same map between Kan complexes have
homotopy-equivalent vertex fibers, so `IsHomotopyTruncated k` agrees on them. -/
private theorem isHomotopyTruncated_vertexFiber_iff_of_replacement
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (R₁ R₂ : KanFibrationReplacement f) (y : Y _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (pullback R₁.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
      IsHomotopyTruncated k (pullback R₂.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  have key : ∀ (R₀ : KanFibrationReplacement f), SSet.anodyneExtensions R₀.i →
      ∀ (R : KanFibrationReplacement f),
        IsHomotopyTruncated k (pullback R₀.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
          IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
    intro R₀ h₀ R
    have : R₀.obj.KanComplex := R₀.kanComplex_obj
    have : R.obj.KanComplex := R.kanComplex_obj
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback R₀.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_vertexFiber R₀.p y
    have : (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_vertexFiber R.p y
    have sq : CommSq R.i R₀.i R.p R₀.p := ⟨by rw [R.fac, R₀.fac]⟩
    obtain ⟨l⟩ := ((h₀ R.p (mem_fibrations R.p)).sq_hasLift sq).exists_lift
    have hl : HasSimplicialHomotopyInverse l.l :=
      hasSimplicialHomotopyInverse_of_comp_left R₀.hasSimplicialHomotopyInverse
        (by rw [l.fac_left]; exact R.hasSimplicialHomotopyInverse)
    have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := R₀.p) (t := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))
      (p' := R.p) (t' := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))
      (𝟙 Δ[0]) l.l (𝟙 Y) (by simp) (by simpa using l.fac_right)
      (hasSimplicialHomotopyInverse_of_isIso _) hl (hasSimplicialHomotopyInverse_of_isIso _)
    exact isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hm k
  obtain ⟨R₀, h₀⟩ := KanFibrationReplacement.exists_anodyne f
  exact (key R₀ h₀ R₁).symm.trans (key R₀ h₀ R₂)

theorem IsTruncatedKanMap.mono {X Y : SSet.{u}} [Y.KanComplex] {f : X ⟶ Y} {k l : ℤ}
    (hkl : k ≤ l) (hf : IsTruncatedKanMap k f) : IsTruncatedKanMap l f := fun R y ↦ by
  have : (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
    kanComplex_vertexFiber R.p y
  exact (hf R y).mono hkl

/-- For a map between Kan complexes, `IsTruncatedKanMap` can be tested on any single
`KanFibrationReplacement`. -/
theorem isTruncatedKanMap_iff_exists {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (k : ℤ) (f : X ⟶ Y) :
    IsTruncatedKanMap k f ↔
      ∃ R : KanFibrationReplacement f, ∀ y : Y _⦋0⦌,
        IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  constructor
  · intro hf
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
    exact ⟨R, hf R⟩
  · rintro ⟨R, hR⟩ R' y
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R R' y k).1 (hR y)

/-- For a Kan fibration between Kan complexes, `IsTruncatedKanMap` is tested directly on
strict vertex fibers. -/
theorem isTruncatedKanMap_iff_of_fibration {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (k : ℤ) (f : X ⟶ Y) [Fibration f] :
    IsTruncatedKanMap k f ↔
      ∀ y : Y _⦋0⦌, IsHomotopyTruncated k (pullback f (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  constructor
  · intro hf y
    exact hf (KanFibrationReplacement.ofFibration f) y
  · intro hf
    exact (isTruncatedKanMap_iff_exists k f).2 ⟨KanFibrationReplacement.ofFibration f, hf⟩

private theorem leftFibrations_of_fibration {E Y : SSet.{u}} (p : E ⟶ Y) [Fibration p] :
    LeanFormalizations.Quasicategories.leftFibrations p := by
  intro A B i hi
  cases hi with
  | intro j _ =>
    exact ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ j)

/-- Two vertices of a Kan complex connected by an edge have homotopy-equivalent fibers under
any Kan fibration. -/
private theorem isHomotopyTruncated_vertexFiber_of_edge {E Y : SSet.{u}} [Y.KanComplex]
    (p : E ⟶ Y) [Fibration p] {y₀ y₁ : Y _⦋0⦌} (e : SSet.Edge y₀ y₁) (k : ℤ) :
    IsHomotopyTruncated k (pullback p (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
      IsHomotopyTruncated k (pullback p (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  let hp := leftFibrations_of_fibration p
  let α : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const y₀ :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y₀)
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const y₁ :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y₁)
  obtain ⟨s, -, hIso⟩ :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.fibration_iff_isIso_edgeTransportClass
      p hp).1 inferInstance α
  have hInv : HasSimplicialHomotopyInverse
      (s ≫ LeanFormalizations.Quasicategories.edgeSectionEvaluation p α 0) :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      _).1 hIso
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ α)) := kanFibration_pullback_snd p _
  let : Fibration (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ α)) := kanFibration_pullback_snd p _
  have : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ α)).KanComplex :=
    isFibrant_of_fibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ α))
  have : (pullback p (stdSimplex.δ (0 : Fin 2) ≫ α)).KanComplex :=
    isFibrant_of_fibration (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ α))
  have htr := isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hInv k
  let e0 : pullback p (stdSimplex.δ (1 : Fin 2) ≫ α) ≅
      pullback p (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y) :=
    pullback.congrHom rfl h0
  let e1 : pullback p (stdSimplex.δ (0 : Fin 2) ≫ α) ≅
      pullback p (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y) :=
    pullback.congrHom rfl h1
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso e0.hom) k).symm.trans
    (htr.trans (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso e1.hom) k))

/-- Two vertices in the same path component of a Kan complex `Y` have homotopy-equivalent fibers
under any Kan fibration `p : E ⟶ Y`. -/
private theorem isHomotopyTruncated_vertexFiber_of_pathComponent {E Y : SSet.{u}} [Y.KanComplex]
    (p : E ⟶ Y) [Fibration p] {y₀ y₁ : Y _⦋0⦌}
    (h : Nonempty (SSet.Homotopy (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const y₁)))
    (k : ℤ) :
    IsHomotopyTruncated k (pullback p (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
      IsHomotopyTruncated k (pullback p (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  obtain ⟨H⟩ := h
  let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
  let eMap : (Δ[1] : SSet.{u}) ⟶ Y := diag ≫ H.h
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.const y₀ := by
    have hι : stdSimplex.δ (1 : Fin 2) ≫ diag =
        (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₀,
          CartesianMonoidalCategory.lift_snd]
        exact stdSimplex_δ_one_eq_const
    rw [← Category.assoc, hι, H.h₀]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.const y₁ := by
    have hι : stdSimplex.δ (0 : Fin 2) ≫ diag =
        (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₁,
          CartesianMonoidalCategory.lift_snd]
        exact stdSimplex_δ_zero_eq_const
    rw [← Category.assoc, hι, H.h₁]
  let e : SSet.Edge y₀ y₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv eMap)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h0, SSet.yonedaEquiv_const])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h1, SSet.yonedaEquiv_const])
  exact isHomotopyTruncated_vertexFiber_of_edge p e k

/-- `IsTruncatedKanMap` is invariant under homotopy-commutative squares whose horizontal maps
are simplicial homotopy equivalences between Kan complexes. -/
theorem isTruncatedKanMap_iff_of_homotopySquare
    {X Y X' Y' : SSet.{u}} [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : HasSimplicialHomotopyInverse a) (hb : HasSimplicialHomotopyInverse b)
    (hsq : Nonempty (SSet.Homotopy (f ≫ b) (a ≫ f'))) (k : ℤ) :
    IsTruncatedKanMap k f ↔ IsTruncatedKanMap k f' := by
  obtain ⟨R'⟩ := KanFibrationReplacement.nonempty f'
  have : R'.obj.KanComplex := R'.kanComplex_obj
  obtain ⟨H⟩ := hsq
  have hp' := (HomotopicalAlgebra.fibration_iff R'.p).1 inferInstance
  let sqLift : CommSq (fst X (Δ[0] : SSet.{u}) ≫ a ≫ R'.i)
      (X ◁ stdSimplex.δ (0 : Fin 2)) R'.p H.h := ⟨by
    rw [whiskerLeft_δ_zero_eq_local, Category.assoc (fst X (Δ[0] : SSet.{u})) SSet.ι₁ H.h,
      H.h₁]
    simp only [Category.assoc, R'.fac]⟩
  obtain ⟨L⟩ := ((anodyneExtensions_δ_zero_local.whiskerLeft X R'.p hp').sq_hasLift sqLift).exists_lift
  let a' : X ⟶ R'.obj := SSet.ι₀ ≫ L.l
  have ha'_p : a' ≫ R'.p = f ≫ b := by
    rw [Category.assoc, L.fac_right, H.h₀]
  have ha'_1 : SSet.ι₁ ≫ L.l = a ≫ R'.i := by
    have h : fst X (Δ[0] : SSet.{u}) ≫ (SSet.ι₁ ≫ L.l) =
        fst X (Δ[0] : SSet.{u}) ≫ a ≫ R'.i := by
      rw [← Category.assoc, ← whiskerLeft_δ_zero_eq_local]
      exact L.fac_left
    let e : X ⟶ X ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    have he : e ≫ fst X (Δ[0] : SSet.{u}) = 𝟙 X := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  have ha'_hom : Nonempty (SSet.Homotopy a' (a ≫ R'.i)) :=
    ⟨⟨L.l, rfl, ha'_1, by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨z, _⟩; exact z.property.elim⟩⟩
  have ha' : HasSimplicialHomotopyInverse a' :=
    (hasSimplicialHomotopyInverse_iff_of_homotopy ha'_hom).2
      (hasSimplicialHomotopyInverse_comp_of_kan ha R'.hasSimplicialHomotopyInverse)
  obtain ⟨R₀, h₀⟩ := KanFibrationReplacement.exists_anodyne f
  have : R₀.obj.KanComplex := R₀.kanComplex_obj
  have sq0 : CommSq a' R₀.i R'.p (R₀.p ≫ b) := ⟨by rw [ha'_p, R₀.fac_assoc]⟩
  obtain ⟨l⟩ := ((h₀ R'.p (mem_fibrations R'.p)).sq_hasLift sq0).exists_lift
  have hl : HasSimplicialHomotopyInverse l.l :=
    hasSimplicialHomotopyInverse_of_comp_left R₀.hasSimplicialHomotopyInverse
      (by rw [l.fac_left]; exact ha')
  have fiber_eq (y : Y _⦋0⦌) :
      IsHomotopyTruncated k (pullback R₀.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
        IsHomotopyTruncated k
          (pullback R'.p (SSet.const (b.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y')) := by
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback R₀.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_vertexFiber R₀.p y
    have : (pullback R'.p (SSet.const (b.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y')).KanComplex :=
      kanComplex_vertexFiber R'.p (b.app (op ⦋0⦌) y)
    have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := R₀.p) (t := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))
      (p' := R'.p) (t' := (SSet.const (b.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y'))
      (𝟙 Δ[0]) l.l b (by simp [SSet.const_comp]) l.fac_right
      (hasSimplicialHomotopyInverse_of_isIso _) hl hb
    exact isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hm k
  rw [isTruncatedKanMap_iff_exists k f, isTruncatedKanMap_iff_exists k f']
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R', fun y' ↦ ?_⟩
    obtain ⟨g, -, ⟨Hg⟩⟩ := hb
    let y : Y _⦋0⦌ := g.app (op ⦋0⦌) y'
    have hcomp : Nonempty (SSet.Homotopy
        (SSet.const (b.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y') (SSet.const y')) := by
      have hh := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
        (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ Y') Hg
      simpa [SSet.const_comp, y] using hh
    rw [← isHomotopyTruncated_vertexFiber_of_pathComponent R'.p hcomp k, ← fiber_eq y]
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R R₀ y k).1 (hR y)
  · rintro ⟨R, hR⟩
    refine ⟨R₀, fun y ↦ ?_⟩
    rw [fiber_eq y]
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R R' (b.app (op ⦋0⦌) y) k).1
      (hR (b.app (op ⦋0⦌) y))

/-- Simplicially homotopic maps between Kan complexes are `k`-truncated together. -/
theorem isTruncatedKanMap_iff_of_homotopy {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f g : X ⟶ Y} (h : Nonempty (SSet.Homotopy f g)) (k : ℤ) :
    IsTruncatedKanMap k f ↔ IsTruncatedKanMap k g :=
  isTruncatedKanMap_iff_of_homotopySquare
    (hasSimplicialHomotopyInverse_of_isIso (𝟙 X)) (hasSimplicialHomotopyInverse_of_isIso (𝟙 Y))
    (by simpa using h) k

/-- Inductive lifting helper along a countable chain of maps with the left lifting property. -/
private def liftNatChain {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    (n : ℕ) : { l : F.obj n ⟶ X // l ≫ p = incl.app n ≫ g } :=
  match n with
  | 0 => ⟨l0, hl0⟩
  | n + 1 =>
    let prev := liftNatChain incl g l0 hl0 hstep n
    have hsq : CommSq prev.1 (F.map (homOfLE (Nat.le_succ n))) p (incl.app (n + 1) ≫ g) :=
      ⟨by
        rw [prev.2, ← Category.assoc]
        have hnat : F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n := by
          have h1 := incl.naturality (homOfLE (Nat.le_succ n))
          change F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n ≫ 𝟙 B at h1
          exact h1.trans (Category.comp_id _)
        rw [hnat]⟩
    let fill := ((hstep n).sq_hasLift hsq).exists_lift.some
    ⟨fill.l, fill.fac_right⟩

private theorem liftNatChain_succ {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) (n : ℕ) :
    F.map (homOfLE (Nat.le_succ n)) ≫ (liftNatChain incl g l0 hl0 hstep (n + 1)).1 =
      (liftNatChain incl g l0 hl0 hstep n).1 :=
  (((hstep n).sq_hasLift _).exists_lift.some).fac_left

private theorem liftNatChain_le {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    {a b : ℕ} (hab : a ≤ b) :
    F.map (homOfLE hab) ≫ (liftNatChain incl g l0 hl0 hstep b).1 =
      (liftNatChain incl g l0 hl0 hstep a).1 := by
  induction hab with
  | refl =>
    have h1 : homOfLE (le_refl a) = 𝟙 a := Subsingleton.elim _ _
    rw [h1, F.map_id, Category.id_comp]
  | @step k hle ih =>
    rw [← homOfLE_comp hle (Nat.le_succ k), F.map_comp, Category.assoc, liftNatChain_succ, ih]

/-- A map `p : X ⟶ Y` that has the right lifting property against `(boundary k).ι` for every
`k ≥ m` has the right lifting property against any monomorphism `i : A ⟶ B` that is surjective
in degrees `< m`. -/
private theorem hasLiftingProperty_of_mono_of_forall_boundary
    {X Y A B : SSet.{u}} (p : X ⟶ Y) (m : ℕ)
    (hp : ∀ k : ℕ, m ≤ k → HasLiftingProperty (boundary k).ι p)
    (i : A ⟶ B) [Mono i]
    (hi : ∀ k : ℕ, k < m → ∀ x : B _⦋k⦌, x ∈ (Subcomplex.range i).obj (op ⦋k⦌)) :
    HasLiftingProperty i p := by
  let R := SSet.relativeCellComplexOfMono i
  have hstep (n : ℕ) : HasLiftingProperty (R.F.map (homOfLE (Nat.le_succ n))) p := by
    have hpo := SSet.relativeCellComplexOfMono.isPushout i n
    have hl : HasLiftingProperty (SSet.relativeCellComplexOfMono.l i n) p := by
      refine ⟨fun {f g} sq ↦ ?_⟩
      by_cases hnm : n < m
      · have hEmpty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i n) :=
          ⟨fun c ↦ c.notMem (hi n hnm c.simplex)⟩
        have hInit : IsInitial (∐ fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
            (Δ[n] : SSet.{u})) :=
          IsInitial.ofUniqueHom (fun Z ↦ Sigma.desc fun c ↦ hEmpty.elim c)
            (fun Z k ↦ Sigma.hom_ext _ _ fun c ↦ hEmpty.elim c)
        refine CommSq.HasLift.mk' ⟨hInit.to X, ?_, hInit.hom_ext _ _⟩
        apply Sigma.hom_ext; intro c; exact hEmpty.elim c
      · have hbn : HasLiftingProperty (boundary n).ι p := hp n (Nat.le_of_not_lt hnm)
        have hlift (c : SSet.relativeCellComplexOfMono.Cell i n) :
            CommSq.HasLift ⟨show (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                (boundary.{u} n : SSet.{u})) c ≫ f) ≫ p =
              (boundary n).ι ≫
                (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                  (Δ[n] : SSet.{u})) c ≫ g) by
              rw [Category.assoc, sq.w, ← Category.assoc]
              exact congrArg (· ≫ g) (Sigma.ι_map _ c) |>.trans (Category.assoc _ _ _)⟩ :=
          hbn.sq_hasLift _
        refine CommSq.HasLift.mk'
          ⟨Sigma.desc (fun c ↦ (hlift c).exists_lift.some.l), ?_, ?_⟩
        · apply Sigma.hom_ext; intro c
          change Sigma.ι _ c ≫ Limits.Sigma.map _ ≫ _ = _
          rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          exact (hlift c).exists_lift.some.fac_left
        · apply Sigma.hom_ext; intro c
          rw [Sigma.ι_comp_desc_assoc]
          exact (hlift c).exists_lift.some.fac_right
    -- `R.F.map (homOfLE (Nat.le_succ n))` is definitionally `SSet.relativeCellComplexOfMono.r i n`
    change HasLiftingProperty (SSet.relativeCellComplexOfMono.r i n) p
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hsq1 : CommSq (SSet.relativeCellComplexOfMono.t i n ≫ f)
        (SSet.relativeCellComplexOfMono.l i n) p
        (SSet.relativeCellComplexOfMono.b i n ≫ g) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hpo.w, Category.assoc]⟩
    obtain ⟨fill⟩ := (hl.sq_hasLift hsq1).exists_lift
    let L := hpo.desc f fill.l fill.fac_left.symm
    refine CommSq.HasLift.mk' ⟨L, hpo.inl_desc _ _ _, hpo.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hpo.inl_desc, sq.w]
    · rw [← Category.assoc, hpo.inr_desc, fill.fac_right]
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e0 : A ≅ R.F.obj 0 := R.isoBot.symm
  have he0 : e0.hom ≫ R.incl.app 0 = i := R.fac
  have hl0 : (e0.inv ≫ f) ≫ p = R.incl.app 0 ≫ g := by
    rw [Category.assoc, sq.w]
    have h1 : e0.inv ≫ i = R.incl.app 0 := (Iso.inv_comp_eq e0).2 he0.symm
    rw [← Category.assoc, h1]
  let cX : Cocone R.F :=
    { pt := X
      ι :=
        { app := fun n ↦ (liftNatChain R.incl g (e0.inv ≫ f) hl0 hstep n).1
          naturality := fun a b h ↦ by
            change R.F.map h ≫ (liftNatChain R.incl g (e0.inv ≫ f) hl0 hstep b).1 =
              (liftNatChain R.incl g (e0.inv ≫ f) hl0 hstep a).1 ≫ 𝟙 X
            rw [Category.comp_id]
            exact liftNatChain_le R.incl g (e0.inv ≫ f) hl0 hstep (leOfHom h) } }
  let L : B ⟶ X := R.isColimit.desc cX
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · rw [← he0, Category.assoc, R.isColimit.fac cX 0]
    dsimp only [cX, liftNatChain]
    rw [Iso.hom_inv_id_assoc]
  · exact R.isColimit.hom_ext fun n ↦ by
      rw [← Category.assoc, R.isColimit.fac cX n]
      exact (liftNatChain R.incl g (e0.inv ≫ f) hl0 hstep n).2

/-- A map between Kan complexes is `(-2)`-truncated if and only if it is a simplicial homotopy
equivalence. -/
theorem isTruncatedKanMap_neg_two_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) :
    IsTruncatedKanMap (-2) f ↔ HasSimplicialHomotopyInverse f := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have : R.obj.KanComplex := R.kanComplex_obj
  constructor
  · intro hf
    have hp_bdry : ∀ m : ℕ, HasLiftingProperty (boundary m).ι R.p := fun m ↦
      hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers R.p
        (fun v ↦ by
          have hv : v = SSet.const (SSet.yonedaEquiv v) := by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          rw [hv]; exact hf R (SSet.yonedaEquiv v))
        m (by omega)
    have htriv : (monomorphisms SSet.{u}).rlp R.p := fun _ _ i hi ↦ by
      have : Mono i := hi
      exact hasLiftingProperty_of_mono_of_forall_boundary R.p 0 (fun k _ ↦ hp_bdry k) i
        (fun k hk ↦ (Nat.not_lt_zero k hk).elim)
    have htriv' : trivialKanFibrations R.p := by
      rwa [trivialKanFibrations_eq_rlp_monomorphisms]
    have hweq : simplicialGeometricWeakEquivalences R.p :=
      simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv'
    have hRp : HasSimplicialHomotopyInverse R.p :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan R.p).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map R.p).1 hweq)
    rw [← R.fac]
    exact hasSimplicialHomotopyInverse_comp_of_kan R.hasSimplicialHomotopyInverse hRp
  · intro hf
    have hRp : HasSimplicialHomotopyInverse R.p :=
      hasSimplicialHomotopyInverse_of_comp_left R.hasSimplicialHomotopyInverse
        (by rw [R.fac]; exact hf)
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hRp
    have htriv : (monomorphisms SSet.{u}).rlp R.p :=
      rlp_monomorphisms_of_fibration_of_homotopyInverse R.p g H₁ H₂
    refine (isTruncatedKanMap_iff_exists (-2) f).2 ⟨R, fun y ↦ ?_⟩
    have : (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_vertexFiber R.p y
    have hfibTriv : (monomorphisms SSet.{u}).rlp
        (pullback.snd R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) :=
      (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) htriv
    have hweq : simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
        (pullback.snd R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))]
      apply simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      rwa [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence hweq (-2)).2
      (isHomotopyTruncated_stdSimplex_zero (-2))

/-- If the target `Y` of a map `f : X ⟶ Y` between Kan complexes is `k`-truncated, then `X` is
`k`-truncated if and only if `f` is `k`-truncated. -/
theorem isHomotopyTruncated_source_iff_isTruncatedKanMap
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {k : ℤ}
    (hY : IsHomotopyTruncated k Y) (f : X ⟶ Y) :
    IsHomotopyTruncated k X ↔ IsTruncatedKanMap k f := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have : R.obj.KanComplex := R.kanComplex_obj
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence R.hasSimplicialHomotopyInverse k,
    isTruncatedKanMap_iff_exists k f]
  constructor
  · intro hR
    refine ⟨R, fun y ↦ ?_⟩
    exact isHomotopyTruncated_pullback_of_fibration
      (IsPullback.of_hasPullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))
      hR (isHomotopyTruncated_stdSimplex_zero k) hY
  · rintro ⟨R', hR'⟩
    refine isHomotopyTruncated_of_fibration_of_truncated_vertexFibers R.p hY fun v ↦ ?_
    have hv : v = SSet.const (SSet.yonedaEquiv v) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [hv]
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R' R (SSet.yonedaEquiv v) k).1
      (hR' (SSet.yonedaEquiv v))

private def uliftBoundaryIso (m : ℕ) :
    (SSet.uliftFunctor.{u + 1, u}).obj (boundary.{u} m : SSet.{u}) ≅ (boundary.{u + 1} m : SSet.{u + 1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem uliftBoundaryIso_ι (m : ℕ) :
    (uliftBoundaryIso.{u} m).hom ≫ (boundary.{u + 1} m).ι =
      (SSet.uliftFunctor.{u + 1, u}).map (boundary.{u} m).ι ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋m⦌).hom := rfl

/-- Simplicial universe lift preserves and reflects `IsHomotopyTruncated`. -/
theorem isHomotopyTruncated_ulift_iff (X : SSet.{u}) [X.KanComplex] (k : ℤ) :
    IsHomotopyTruncated k ((SSet.uliftFunctor.{u + 1, u}).obj X) ↔ IsHomotopyTruncated k X := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have : (L.obj X).KanComplex := inferInstance
  rw [isHomotopyTruncated_iff_exists_simplex_extension,
    isHomotopyTruncated_iff_exists_simplex_extension]
  refine forall₂_congr fun m _ ↦ ?_
  let eB : L.obj (boundary.{u} m) ≅ boundary.{u + 1} m := uliftBoundaryIso.{u} m
  let eS : L.obj (Δ[m] : SSet.{u}) ≅ (Δ[m] : SSet.{u + 1}) :=
    LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋m⦌
  have he : L.map (boundary.{u} m).ι ≫ eS.hom = eB.hom ≫ (boundary.{u + 1} m).ι :=
    (uliftBoundaryIso_ι.{u} m).symm
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (eB.inv ≫ L.map f)
    refine ⟨ff.preimage (eS.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, he, Category.assoc, hg,
      Iso.hom_inv_id_assoc]
  · intro h f
    obtain ⟨g, hg⟩ := h (ff.preimage (eB.hom ≫ f))
    refine ⟨eS.inv ≫ L.map g, ?_⟩
    have h1 : (boundary.{u + 1} m).ι ≫ eS.inv = eB.inv ≫ L.map (boundary.{u} m).ι := by
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp, hg, ff.map_preimage,
      Iso.inv_hom_id_assoc]

/-- Simplicial universe lift preserves and reflects `IsTruncatedKanMap`. -/
theorem isTruncatedKanMap_ulift_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (k : ℤ) :
    IsTruncatedKanMap k ((SSet.uliftFunctor.{u + 1, u}).map f) ↔ IsTruncatedKanMap k f := by
  let L := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have : R.obj.KanComplex := R.kanComplex_obj
  have : Fibration (L.map R.p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    let eH := LeanFormalizations.Quasicategories.uliftHornIso.{u, u + 1} (n + 1) i
    let eS := LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋n + 1⦌
    have he : L.map (horn.{u} (n + 1) i).ι ≫ eS.hom = eH.hom ≫ (horn.{u + 1} (n + 1) i).ι :=
      (LeanFormalizations.Quasicategories.uliftHornIso_ι.{u, u + 1} (n + 1) i).symm
    let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
    have hRp : HasLiftingProperty (horn.{u} (n + 1) i).ι R.p :=
      ((SSet.modelCategoryQuillen.fibration_iff R.p).1 inferInstance) _
        (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hsq : CommSq (ff.preimage (eH.hom ≫ a)) (horn.{u} (n + 1) i).ι R.p
        (ff.preimage (eS.hom ≫ b)) := ⟨ff.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
        Category.assoc, sq.w, ← Category.assoc, ← he, Category.assoc])⟩
    obtain ⟨l⟩ := (hRp.sq_hasLift hsq).exists_lift
    refine CommSq.HasLift.mk' ⟨eS.inv ≫ L.map l.l, ?_, ?_⟩
    · have h1 : (horn.{u + 1} (n + 1) i).ι ≫ eS.inv = eH.inv ≫ L.map (horn.{u} (n + 1) i).ι := by
        rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp, l.fac_left, ff.map_preimage,
        Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← Functor.map_comp, l.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]
  have hLi : HasSimplicialHomotopyInverse (L.map R.i) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan (L.map R.i)).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff R.i).2
          ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map R.i).2
            ((isIso_toKanHomotopyCategory_map_iff_of_kan R.i).2 R.hasSimplicialHomotopyInverse))))
  let RL : KanFibrationReplacement (L.map f) :=
    { obj := L.obj R.obj
      i := L.map R.i
      p := L.map R.p
      fac := by rw [← L.map_comp, R.fac]
      fibration := inferInstance
      hasSimplicialHomotopyInverse := hLi }
  rw [isTruncatedKanMap_iff_exists k (L.map f), isTruncatedKanMap_iff_exists k f]
  have hfib (y : Y _⦋0⦌) :
      IsHomotopyTruncated k (pullback RL.p (SSet.const (ULift.up y) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj Y)) ↔
        IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
    let : PreservesLimitsOfSize.{0, 0} L := by unfold L SSet.uliftFunctor; infer_instance
    let e0 : L.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u + 1}) :=
      LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋0⦌
    have hc : e0.inv ≫ L.map (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) =
        (SSet.const (ULift.up y : (L.obj Y) _⦋0⦌) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj Y) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    have hpb : IsPullback (L.map (pullback.fst R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)))
        (L.map (pullback.snd R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) ≫ e0.hom)
        RL.p (SSet.const (ULift.up y) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj Y) := by
      refine ((IsPullback.of_hasPullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).map L).of_iso
        (Iso.refl _) (Iso.refl _) e0 (Iso.refl _)
        (by simp) (by simp) (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl) ?_
      simp only [Iso.refl_hom, Category.comp_id]
      exact (Iso.eq_inv_comp e0).1 hc.symm
    have : (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_vertexFiber R.p y
    have htr := isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso hpb.isoPullback.hom) k
    exact htr.symm.trans (isHomotopyTruncated_ulift_iff _ k)
  constructor
  · rintro ⟨R', hR'⟩
    refine ⟨R, fun y ↦ ?_⟩
    rw [← hfib y]
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R' RL (ULift.up y) k).1
      (hR' (ULift.up y))
  · rintro ⟨R', hR'⟩
    refine ⟨RL, fun ⟨y⟩ ↦ ?_⟩
    rw [hfib y]
    exact (isHomotopyTruncated_vertexFiber_iff_of_replacement R' R y k).1 (hR' y)

/-- Exponentiating a `k`-truncated Kan fibration by any simplicial set `A` yields a `k`-truncated
Kan fibration. -/
theorem isTruncatedKanMap_ihom {A E Y : SSet.{u}} [Y.KanComplex]
    (p : E ⟶ Y) [Fibration p] {k : ℤ} (hp : IsTruncatedKanMap k p) :
    IsTruncatedKanMap k ((ihom A).map p) := by
  have : E.KanComplex := isFibrant_of_fibration p
  have : Fibration ((ihom A).map p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro U V j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    have : HasLiftingProperty (A ◁ (horn.{u} (n + 1) i).ι) p :=
      ((SSet.anodyneExtensions.horn_ι i).whiskerLeft A) p
        ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
    exact ((ihom.adjunction A).hasLiftingProperty_iff (horn.{u} (n + 1) i).ι p).1 this
  have : ((ihom A).obj Y).KanComplex := inferInstance
  have : ((ihom A).obj E).KanComplex := inferInstance
  rw [isTruncatedKanMap_iff_of_fibration k ((ihom A).map p)]
  intro g
  have : (pullback ((ihom A).map p) (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y)).KanComplex :=
    kanComplex_vertexFiber ((ihom A).map p) g
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  have hp_bdry : ∀ q : ℕ, m ≤ q → HasLiftingProperty (boundary q).ι p := fun q hq ↦
    hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p
      (fun v ↦ by
        have hv : v = SSet.const (SSet.yonedaEquiv v) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        rw [hv]; exact hp (KanFibrationReplacement.ofFibration p) (SSet.yonedaEquiv v))
      q (by omega)
  have hmono : Mono (A ◁ (boundary.{u} m).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [CategoryTheory.mono_iff_injective]
    intro x y hxy
    change (x.1, x.2.val) = (y.1, y.2.val) at hxy
    exact Prod.ext (Prod.mk.inj hxy).1 (Subtype.ext (Prod.mk.inj hxy).2)
  have hsurj : ∀ q : ℕ, q < m → ∀ x : (A ⊗ (Δ[m] : SSet.{u})) _⦋q⦌,
      x ∈ (Subcomplex.range (A ◁ (boundary.{u} m).ι)).obj (op ⦋q⦌) := by
    intro q hq x
    let y : (Δ[m] : SSet.{u}) _⦋q⦌ := x.2
    have hnot : ¬ Function.Surjective y.down.toOrderHom := by
      intro hsurj
      have hcard := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), j ∉ Set.range y.down.toOrderHom := by
      by_contra hall
      push Not at hall
      exact hnot hall
    have hx2 : y ∈ (boundary.{u} m).obj (op ⦋q⦌) := by
      rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj]
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      rw [stdSimplex.mem_face_iff]
      intro a
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact fun ha ↦ hj ⟨a, ha⟩
    exact ⟨(x.1, ⟨y, hx2⟩), rfl⟩
  have hliftA : HasLiftingProperty (A ◁ (boundary.{u} m).ι) p :=
    hasLiftingProperty_of_mono_of_forall_boundary p m hp_bdry (A ◁ (boundary.{u} m).ι) hsurj
  have hlift : HasLiftingProperty (boundary.{u} m).ι ((ihom A).map p) :=
    ((ihom.adjunction A).hasLiftingProperty_iff (boundary.{u} m).ι p).1 hliftA
  have hfibLift : HasLiftingProperty (boundary.{u} m).ι
      (pullback.snd ((ihom A).map p) (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y)) :=
    (IsPullback.of_hasPullback ((ihom A).map p) _).hasLiftingProperty (boundary.{u} m).ι
  let sq : CommSq a (boundary.{u} m).ι
      (pullback.snd ((ihom A).map p) (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y))
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := (hfibLift.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- Exponentiating a `k`-truncated Kan complex by any simplicial set `A` yields a `k`-truncated
Kan complex. -/
theorem isHomotopyTruncated_ihom {A X : SSet.{u}} [X.KanComplex] {k : ℤ}
    (hX : IsHomotopyTruncated k X) : IsHomotopyTruncated k ((ihom A).obj X) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let p : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  have : Fibration p := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have hp : IsTruncatedKanMap k p :=
    (isHomotopyTruncated_source_iff_isTruncatedKanMap (isHomotopyTruncated_stdSimplex_zero k) p).1 hX
  have hihom := isTruncatedKanMap_ihom (A := A) p hp
  have hTerm : IsTerminal ((ihom A).obj (Δ[0] : SSet.{u})) :=
    IsTerminal.isTerminalObj (ihom A) _ stdSimplex.isTerminalObj₀
  exact (isHomotopyTruncated_source_iff_isTruncatedKanMap
    (isHomotopyTruncated_of_isTerminal hTerm k) ((ihom A).map p)).2 hihom

/-! ### Section 2: `k`-truncated objects in the ∞-category of spaces (Remark 5.5.6.4) -/

private def ihomPointIso (X : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj X ≅ X := by
  refine NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun g ↦ SSet.yonedaEquiv ((lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g)))
      invFun := fun x ↦ SSet.yonedaEquiv
        (MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) _ ≫ SSet.yonedaEquiv.symm x))
      left_inv := fun g ↦ by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        apply ((ihom.adjunction (Δ[0] : SSet.{u})).homEquiv _ _).symm.injective
        change snd (Δ[0] : SSet.{u}) _ ≫
            lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g) =
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g)
        have hcomp : snd (Δ[0] : SSet.{u}) (stdSimplex.obj n.unop) ≫
            lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
        rw [← Category.assoc, hcomp, Category.id_comp]
      right_inv := fun x ↦ by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        change lift _ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
        rw [MonoidalClosed.uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.id_comp] }) ?_
  intro m n u
  apply ConcreteCategory.hom_ext; intro g
  change SSet.yonedaEquiv ((lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X).map u g))) =
    X.map u (SSet.yonedaEquiv ((lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g)))
  have hnat_y : X.map u (SSet.yonedaEquiv ((lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g))) =
      SSet.yonedaEquiv (stdSimplex.map u.unop ≫ (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g)) :=
    SSet.yonedaEquiv_naturality u.unop _
  rw [hnat_y]
  apply congrArg SSet.yonedaEquiv
  have hmap : SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X).map u g) =
      stdSimplex.map u.unop ≫ SSet.yonedaEquiv.symm g :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
  have hnat : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X).map u g)) =
      ((Δ[0] : SSet.{u}) ◁ stdSimplex.map u.unop) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g) := by
    rw [hmap, MonoidalClosed.uncurry_natural_left]
  rw [hnat, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, CartesianMonoidalCategory.lift_snd,
      Category.comp_id]

/-- **HTT Remark 5.5.6.4.** A Kan complex `X` is `k`-truncated if and only if it is `k`-truncated
when regarded as an object of the ∞-category `spaces` of spaces. -/
theorem isTruncatedObject_spaces_iff (k : ℤ) (X : SSet.{u}) [X.KanComplex] :
    IsTruncatedObject k (spaces.ofKan (KanCat.of X)) ↔ IsHomotopyTruncated k X := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  constructor
  · intro hX
    let pt : KanCat.{u} := KanCat.of (Δ[0] : SSet.{u})
    have : (rightMappingSpace (spaces.ofKan pt) (spaces.ofKan (KanCat.of X))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hmap : IsHomotopyTruncated k
        (rightMappingSpace (spaces.ofKan pt) (spaces.ofKan (KanCat.of X))) :=
      hX (spaces.ofKan pt)
    have hcomp := spacesInternalHomToRightMapping_homotopyInverse pt (KanCat.of X)
    have htrLift : IsHomotopyTruncated k
        ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom (Δ[0] : SSet.{u})).obj X)) :=
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hcomp k).2 hmap
    have htr : IsHomotopyTruncated k ((ihom (Δ[0] : SSet.{u})).obj X) :=
      (isHomotopyTruncated_ulift_iff _ k).1 htrLift
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (ihomPointIso X).hom) k).1 htr
  · intro hX a
    have ha : a = spaces.ofKan (spaces.vertexEquiv a) := (spaces.ofKan_vertexEquiv a).symm
    rw [ha]
    let A := spaces.vertexEquiv a
    have : (rightMappingSpace (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hcomp := spacesInternalHomToRightMapping_homotopyInverse A (KanCat.of X)
    have : ((ihom A.obj).obj X).KanComplex := KanCat.kanComplex_sHom A (KanCat.of X)
    have htr : IsHomotopyTruncated k ((ihom A.obj).obj X) := isHomotopyTruncated_ihom hX
    have htrLift : IsHomotopyTruncated k
        ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X)) :=
      (isHomotopyTruncated_ulift_iff _ k).2 htr
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hcomp k).1 htrLift

/-! ### Section 3: `k`-truncated morphisms in an ∞-category (5.5.6.8, 5.5.6.10–5.5.6.14) -/

/-- Postcomposition `Map_C(x, c) → Map_C(x, d)` by a morphism `f : c → d` in a quasicategory `C`,
defined transparently as the chosen section of `rightMappingSpaceOverEdgeToSource x f` followed
by `rightMappingSpaceOverEdgeToTarget x f`. -/
@[expose] def edgePostcompose {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    LeanFormalizations.Quasicategories.rightMappingSpace x c ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace x d :=
  rightMappingSpaceOverEdgeSection x f ≫ rightMappingSpaceOverEdgeToTarget x f

/-- **HTT Definition 5.5.6.8 (for morphisms in an ∞-category).** A morphism `f : c → d` in an
∞-category `C` is `k`-truncated if postcomposition `Map_C(x, c) → Map_C(x, d)` with `f` is a
`k`-truncated map of Kan complexes for every object `x ∈ C`. -/
@[expose] def IsTruncatedMorphism {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) : Prop :=
  ∀ x : C _⦋0⦌, IsTruncatedKanMap k (edgePostcompose x f)

/-- Defining criterion of `IsTruncatedMorphism` (HTT Definition 5.5.6.8). -/
theorem isTruncatedMorphism_iff {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsTruncatedMorphism k f ↔ ∀ x : C _⦋0⦌, IsTruncatedKanMap k (edgePostcompose x f) :=
  Iff.rfl

/-- Every `k`-truncated morphism is `l`-truncated for `k ≤ l`. -/
theorem IsTruncatedMorphism.mono {C : SSet.{u}} [C.Quasicategory] {k l : ℤ}
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hkl : k ≤ l) (hf : IsTruncatedMorphism k f) :
    IsTruncatedMorphism l f := fun x ↦ by
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x d).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x d
  exact (hf x).mono hkl

/-- The canonical Kan fibration replacement of `edgePostcompose x f`: its total space
is `rightMappingSpaceOverEdge x f`, its weak equivalence is the chosen section
`rightMappingSpaceOverEdgeSection x f`, and its Kan fibration is
`rightMappingSpaceOverEdgeToTarget x f`. -/
def edgePostcomposeReplacement {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    KanFibrationReplacement (edgePostcompose x f) := by
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x c).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x c
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x d).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x d
  have hRF : IsRightFibration (rightMappingSpaceOverEdgeToTarget x f) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations_rightMappingSpaceOverEdgeToTarget x f)
  have hFib : Fibration (rightMappingSpaceOverEdgeToTarget x f) :=
    fibration_of_isRightFibration_of_kanComplex _ hRF
  have : (rightMappingSpaceOverEdge x f).KanComplex :=
    isFibrant_of_fibration (rightMappingSpaceOverEdgeToTarget x f)
  have hTriv : trivialKanFibrations (rightMappingSpaceOverEdgeToSource x f) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_rightMappingSpaceOverEdgeToSource x f
  have hSrcWeq : HasSimplicialHomotopyInverse (rightMappingSpaceOverEdgeToSource x f) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hTriv))
  have hSec : HasSimplicialHomotopyInverse (rightMappingSpaceOverEdgeSection x f) :=
    hasSimplicialHomotopyInverse_of_comp_right hSrcWeq
      (by rw [rightMappingSpaceOverEdgeSection_comp]; exact hasSimplicialHomotopyInverse_of_isIso _)
  exact
    { obj := rightMappingSpaceOverEdge x f
      i := rightMappingSpaceOverEdgeSection x f
      p := rightMappingSpaceOverEdgeToTarget x f
      fac := rfl
      fibration := hFib
      hasSimplicialHomotopyInverse := hSec }

/-- A morphism `f : c → d` in `C` viewed as a vertex of the shared overcategory
`leftJoinExtensions (SSet.const d : Δ[0] ⟶ C)`. -/
def sharedOvercategoryVertex {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    (leftJoinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌).symm
    ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.yonedaEquiv.symm f.edge, by
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
          stdSimplex.δ (0 : Fin 2) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
      rw [h0, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩

/-- A morphism `f : c → d` in `C` viewed as a vertex of the Book overcategory `C_{/d}`. -/
def overcategoryVertex {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).inv.app (op ⦋0⦌)
    (sharedOvercategoryVertex f)

private theorem sharedOvercategoryVertex_simplexEquiv_val {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌) (sharedOvercategoryVertex f)).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.yonedaEquiv.symm f.edge :=
  congrArg Subtype.val
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌).apply_symm_apply _)

private theorem overcategoryConeDiagram_sharedOvercategoryVertex {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    overcategoryConeDiagram (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) (sharedOvercategoryVertex f) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.yonedaEquiv.symm f.edge := by
  rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
  exact sharedOvercategoryVertex_simplexEquiv_val f

private theorem sharedOvercategoryVertex_projection {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (sharedOvercategoryVertex f) = c := by
  have h0 : (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (sharedOvercategoryVertex f) =
      SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        overcategoryConeDiagram (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) (sharedOvercategoryVertex f)) := by
    rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
    rfl
  rw [h0, overcategoryConeDiagram_sharedOvercategoryVertex, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (1 : Fin 2) := by
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  rw [h1, f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

/-- The iterated overcategory `(C_{/d})_{/f}` (in the shared model) is isomorphic over `C_{/d}`
to `leftJoinExtensions (yonedaEquiv.symm f.edge)`. -/
private def sharedIteratedOvercategoryEdgeIso {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    leftJoinExtensions
        (SSet.const (sharedOvercategoryVertex f) :
          (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) ≅
      leftJoinExtensions (SSet.yonedaEquiv.symm f.edge) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let e1 := iteratedOvercategoryIso p (sharedOvercategoryVertex f)
  let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have : IsIso (leftJoinExtensionsRestrict eJ.inv
      (overcategoryConeDiagram p (sharedOvercategoryVertex f))) :=
    LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict eJ.inv _
  have hfac : eJ.inv ≫ overcategoryConeDiagram p (sharedOvercategoryVertex f) = q := by
    rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
  exact e1 ≪≫ asIso (leftJoinExtensionsRestrict eJ.inv _) ≪≫
    eqToIso (congrArg leftJoinExtensions hfac)

private theorem sharedIteratedOvercategoryEdgeIso_projection {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    (sharedIteratedOvercategoryEdgeIso f).hom ≫
        leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm f.edge) ≫
        eqToHom (congrArg leftJoinExtensions
          (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))) =
      leftJoinExtensionsProjection
        (SSet.const (sharedOvercategoryVertex f) :
          (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have hfac : eJ.inv ≫ overcategoryConeDiagram p (sharedOvercategoryVertex f) = q := by
    rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ eJ.inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  have htrans : ∀ {r₁ r₂ : (Δ[1] : SSet.{u}) ⟶ C} (hr : r₁ = r₂)
      (h2 : stdSimplex.δ (0 : Fin 2) ≫ r₂ = p),
      eqToHom (congrArg leftJoinExtensions hr) ≫
        leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) r₂ ≫
          eqToHom (congrArg leftJoinExtensions h2) =
        leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) r₁ ≫
          eqToHom (congrArg leftJoinExtensions (by rw [hr, h2])) := by
    rintro r₁ r₂ rfl h2; simp
  have hcomp := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_comp
    (stdSimplex.δ (0 : Fin 2)) eJ.inv (overcategoryConeDiagram p (sharedOvercategoryVertex f))
  have hEq : ∀ {m₁ m₂ : (Δ[0] : SSet.{u}) ⟶
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]}
      (hm : m₁ = m₂) (h2 : m₂ ≫ overcategoryConeDiagram p (sharedOvercategoryVertex f) = p),
      leftJoinExtensionsRestrict m₁ (overcategoryConeDiagram p (sharedOvercategoryVertex f)) ≫
        eqToHom (congrArg leftJoinExtensions (by rw [hm, h2])) =
      leftJoinExtensionsRestrict m₂ (overcategoryConeDiagram p (sharedOvercategoryVertex f)) ≫
        eqToHom (congrArg leftJoinExtensions h2) := by
    rintro m₁ m₂ rfl h2; simp
  have hcomp' : leftJoinExtensionsRestrict eJ.inv (overcategoryConeDiagram p (sharedOvercategoryVertex f)) ≫
      leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2))
        (eJ.inv ≫ overcategoryConeDiagram p (sharedOvercategoryVertex f)) ≫
        eqToHom (congrArg leftJoinExtensions
          (by rw [hfac, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])) =
      leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])
        (overcategoryConeDiagram p (sharedOvercategoryVertex f)) ≫
        eqToHom (congrArg leftJoinExtensions
          (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p
            (sharedOvercategoryVertex f))) := by
    have hstep := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions
      (show (stdSimplex.δ (0 : Fin 2) ≫ eJ.inv) ≫
          overcategoryConeDiagram p (sharedOvercategoryVertex f) = p by
        rw [Category.assoc, hfac, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))) hcomp
    simp only [Category.assoc, eqToHom_trans] at hstep
    rw [← hstep]
    exact hEq hδ (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p
      (sharedOvercategoryVertex f))
  dsimp only [sharedIteratedOvercategoryEdgeIso, Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [Category.assoc, Category.assoc,
    htrans hfac (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d)),
    hcomp']
  exact iteratedOvercategoryIso_hom_comp_restrict p (sharedOvercategoryVertex f)

/-- For any morphism `f : c → d` and any vertex `g` of `rightMappingSpace x d` (viewed as a vertex
`g'` of `C_{/d}`), the strict fiber of `rightMappingSpaceOverEdgeToTarget x f` over `g` is
strictly isomorphic to the shared right mapping space `Hom^R_{C_{/d}}(g', f)`. -/
private def overEdgeFiberIsoOvercategoryMapping {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (x : C _⦋0⦌)
    (g : (LeanFormalizations.Quasicategories.rightMappingSpace x d) _⦋0⦌) :
    pullback (rightMappingSpaceOverEdgeToTarget x f)
        (SSet.const g : (Δ[0] : SSet.{u}) ⟶
          LeanFormalizations.Quasicategories.rightMappingSpace x d) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) g)
        (sharedOvercategoryVertex f) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  have hδ0q : stdSimplex.δ (0 : Fin 2) ≫ q = p :=
    f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d)
  let rMap : leftJoinExtensions q ⟶ leftJoinExtensions p :=
    leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) q ≫
      eqToHom (congrArg leftJoinExtensions hδ0q)
  have hrProj : rMap ≫ leftJoinExtensionsProjection p = leftJoinExtensionsProjection q := by
    rw [Category.assoc,
      LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection hδ0q,
      LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_projection]
  let g' : (leftJoinExtensions p) _⦋0⦌ :=
    (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) g
  have hTargetEq : rightMappingSpaceOverEdgeToTarget x f =
      LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) hδ0q x :=
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo x f
  have hpb1' : IsPullback
      (pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) hδ0q x)
      rMap
      (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
    refine IsPullback.of_bot ?_
      (LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _)
    rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd, hrProj]
    exact IsPullback.of_hasPullback _ _
  have hpb1 : IsPullback
      (pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (rightMappingSpaceOverEdgeToTarget x f) rMap
      (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
    rw [hTargetEq]; exact hpb1'
  have hpbTotal : IsPullback
      (pullback.fst (rightMappingSpaceOverEdgeToTarget x f) (SSet.const g) ≫
        pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (pullback.snd (rightMappingSpaceOverEdgeToTarget x f) (SSet.const g))
      rMap (SSet.const g' : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) := by
    have hg' : (SSet.const g : (Δ[0] : SSet.{u}) ⟶ _) ≫
        pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) =
        SSet.const g' := SSet.const_comp g _
    rw [← hg']
    exact (IsPullback.of_hasPullback (rightMappingSpaceOverEdgeToTarget x f) (SSet.const g)).paste_horiz hpb1
  -- Compare `pullback rMap (const g')` with `pullback (leftJoinExtensionsProjection (const f)) (const g')`
  -- via `sharedIteratedOvercategoryEdgeIso f`!
  let e := sharedIteratedOvercategoryEdgeIso f
  have hpb2 : IsPullback
      (pullback.fst (leftJoinExtensionsProjection
          (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p))
        (SSet.const g') ≫ e.hom)
      (pullback.snd (leftJoinExtensionsProjection
          (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p))
        (SSet.const g'))
      rMap (SSet.const g' : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) := by
    refine (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    simp only [Iso.refl_hom, Category.comp_id]
    exact (sharedIteratedOvercategoryEdgeIso_projection f).symm
  exact hpbTotal.isoPullback ≪≫ hpb2.isoPullback.symm

/-- **HTT Remark 5.5.6.10.** A morphism `f : c → d` in an ∞-category `C` is `k`-truncated if and
only if it is `k`-truncated when regarded as an object of the overcategory `C_{/d}`. -/
theorem isTruncatedMorphism_iff_isTruncatedObject_overcategory
    {C : SSet.{u}} [C.Quasicategory] (k : ℤ) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsTruncatedMorphism k f ↔ IsTruncatedObject k (overcategoryVertex f) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let eOv := simplicialOvercategoryIsoShared p
  have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have : (leftJoinExtensions p).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions p
  have hEquiv : IsTruncatedObject k (overcategoryVertex f) ↔
      IsTruncatedObject k (sharedOvercategoryVertex f) := by
    have h1 := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
      (SSet.categoricalEquivalences.of_isIso eOv.hom) (overcategoryVertex f)
    have hv : eOv.hom.app (op ⦋0⦌) (overcategoryVertex f) = sharedOvercategoryVertex f := by
      change (eOv.inv ≫ eOv.hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
      rw [eOv.inv_hom_id]; rfl
    rw [hv] at h1
    exact h1.symm
  rw [hEquiv]
  constructor
  · intro hf g'
    let x : C _⦋0⦌ := (leftJoinExtensionsProjection p).app (op ⦋0⦌) g'
    have hpb : (SSet.const g' : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) ≫
        leftJoinExtensionsProjection p = 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const x := by
      rw [Category.id_comp, SSet.const_comp]
    let gMap : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x d :=
      pullback.lift (SSet.const g') (𝟙 Δ[0]) hpb
    let g : (LeanFormalizations.Quasicategories.rightMappingSpace x d) _⦋0⦌ := SSet.yonedaEquiv gMap
    have hg' : (pullback.fst (leftJoinExtensionsProjection p)
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) g = g' := by
      change (pullback.fst (leftJoinExtensionsProjection p)
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) (SSet.yonedaEquiv gMap) = g'
      rw [← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (pullback.lift (SSet.const g') (𝟙 Δ[0]) hpb ≫
        pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) = g'
      rw [pullback.lift_fst, SSet.yonedaEquiv_const]
    have hfib := hf x (edgePostcomposeReplacement x f) g
    have hiso := overEdgeFiberIsoOvercategoryMapping f x g
    have hshared : IsHomotopyTruncated k
        (LeanFormalizations.Quasicategories.rightMappingSpace g' (sharedOvercategoryVertex f)) := by
      have h1 := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso hiso.hom) k).1 hfib
      rwa [hg'] at h1
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (rightMappingSpaceIso g' (sharedOvercategoryVertex f)).hom) k).2 hshared
  · intro hf x
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x c).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x c
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x d).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x d
    refine (isTruncatedKanMap_iff_exists k (edgePostcompose x f)).2
      ⟨edgePostcomposeReplacement x f, fun g ↦ ?_⟩
    let g' := (pullback.fst (leftJoinExtensionsProjection p)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) g
    have hbook := hf g'
    have hshared : IsHomotopyTruncated k
        (LeanFormalizations.Quasicategories.rightMappingSpace g' (sharedOvercategoryVertex f)) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso
          (rightMappingSpaceIso g' (sharedOvercategoryVertex f)).hom) k).1 hbook
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (overEdgeFiberIsoOvercategoryMapping f x g).hom) k).2 hshared

/-- **HTT Lemma 5.5.6.11.** Let `p : C ⟶ D` be a right fibration of ∞-categories and let
`f : x → y` be a morphism in `C`. Then `f` is `n`-truncated in `C` if and only if `p(f)` is
`n`-truncated in `D`. -/
theorem IsRightFibration.isTruncatedMorphism_map_iff
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : IsRightFibration p) (n : ℤ) {x y : C _⦋0⦌} (f : SSet.Edge x y) :
    IsTruncatedMorphism n f ↔ IsTruncatedMorphism n (f.map p) := by
  let q : leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      leftJoinExtensions (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D) :=
    LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const y) p ≫
      eqToHom (congrArg leftJoinExtensions (SSet.const_comp y p))
  have hrlp : (monomorphisms SSet.{u}).rlp q :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
        ((isRightFibration_iff_rightFibrations p).1 hp) (SSet.const y))
      (rlp_of_isIso (monomorphisms SSet.{u}) _)
  have hEq : SSet.categoricalEquivalences q :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hrlp
  have : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have : (leftJoinExtensions (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have hv : q.app (op ⦋0⦌) (sharedOvercategoryVertex f) = sharedOvercategoryVertex (f.map p) := by
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
      (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D) ⦋0⦌).injective
    apply Subtype.ext
    have h3 : ∀ {r₁ r₂ : (Δ[0] : SSet.{u}) ⟶ D} (hr : r₁ = r₂) (v : (leftJoinExtensions r₁) _⦋0⦌),
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r₂ ⦋0⦌)
          ((eqToHom (congrArg leftJoinExtensions hr)).app (op ⦋0⦌) v)).val =
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r₁ ⦋0⦌) v).val := by
      rintro r₁ r₂ rfl v; rfl
    have hlhs : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D) ⦋0⦌)
        (q.app (op ⦋0⦌) (sharedOvercategoryVertex f))).val =
        overcategoryConeDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) (sharedOvercategoryVertex f) ≫ p := by
      have h1 : q.app (op ⦋0⦌) (sharedOvercategoryVertex f) =
          (eqToHom (congrArg leftJoinExtensions (SSet.const_comp y p))).app (op ⦋0⦌)
            ((LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const y) p).app (op ⦋0⦌)
              (sharedOvercategoryVertex f)) := rfl
      rw [h1, h3 (SSet.const_comp y p)]
      have h2 := LeanFormalizations.Quasicategories.overcategoryConeDiagram_postcomp
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) p (sharedOvercategoryVertex f)
      rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right,
        LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right] at h2
      change ((LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const y) p).app (op ⦋0⦌)
          (sharedOvercategoryVertex f)).right =
        overcategoryConeDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) (sharedOvercategoryVertex f) ≫ p
      rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
      exact h2.symm
    have hrhs : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D) ⦋0⦌)
        (sharedOvercategoryVertex (f.map p))).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
          SSet.yonedaEquiv.symm (f.map p).edge :=
      sharedOvercategoryVertex_simplexEquiv_val (f.map p)
    rw [hlhs, hrhs, overcategoryConeDiagram_sharedOvercategoryVertex, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have h1 := isTruncatedMorphism_iff_isTruncatedObject_overcategory n f
  have h2 := isTruncatedMorphism_iff_isTruncatedObject_overcategory n (f.map p)
  have h3 : IsTruncatedObject n (overcategoryVertex f) ↔
      IsTruncatedObject n (sharedOvercategoryVertex f) := by
    let eOv := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := n)
      (SSet.categoricalEquivalences.of_isIso eOv.hom) (overcategoryVertex f)
    have hEqv : eOv.hom.app (op ⦋0⦌) (overcategoryVertex f) = sharedOvercategoryVertex f := by
      change (eOv.inv ≫ eOv.hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
      rw [eOv.inv_hom_id]; rfl
    rw [hEqv] at h
    exact h.symm
  have h4 : IsTruncatedObject n (overcategoryVertex (f.map p)) ↔
      IsTruncatedObject n (sharedOvercategoryVertex (f.map p)) := by
    let eOv := simplicialOvercategoryIsoShared
      (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)
    have : (simplicialOvercategory
        (SSet.const (p.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := n)
      (SSet.categoricalEquivalences.of_isIso eOv.hom) (overcategoryVertex (f.map p))
    have hEqv : eOv.hom.app (op ⦋0⦌) (overcategoryVertex (f.map p)) =
        sharedOvercategoryVertex (f.map p) := by
      change (eOv.inv ≫ eOv.hom).app (op ⦋0⦌) (sharedOvercategoryVertex (f.map p)) = _
      rw [eOv.inv_hom_id]; rfl
    rw [hEqv] at h
    exact h.symm
  rw [h1, h2, h3, h4, ← hv]
  exact (isTruncatedObject_iff_of_categoricalEquivalence (k := n) hEq
    (sharedOvercategoryVertex f)).symm

/-- **HTT Lemma 5.5.6.14.** Let `f : x → y` be a morphism in an ∞-category `C`. If `y` is
`n`-truncated, then `x` is `n`-truncated if and only if `f` is `n`-truncated. -/
theorem isTruncatedObject_source_iff_isTruncatedMorphism
    {C : SSet.{u}} [C.Quasicategory] {n : ℤ} {x y : C _⦋0⦌}
    (hy : IsTruncatedObject n y) (f : SSet.Edge x y) :
    IsTruncatedObject n x ↔ IsTruncatedMorphism n f := by
  refine forall_congr' fun e ↦ ?_
  have : (LeanFormalizations.Quasicategories.rightMappingSpace e x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e x
  have : (LeanFormalizations.Quasicategories.rightMappingSpace e y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e y
  have hey : IsHomotopyTruncated n (LeanFormalizations.Quasicategories.rightMappingSpace e y) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e y).hom) n).1 (hy e)
  have hex : IsHomotopyTruncated n (rightMappingSpace e x) ↔
      IsHomotopyTruncated n (LeanFormalizations.Quasicategories.rightMappingSpace e x) :=
    isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e x).hom) n
  exact hex.trans (isHomotopyTruncated_source_iff_isTruncatedKanMap hey
    (edgePostcompose e f))

private theorem leftJoinExtensionsSimplexEquiv_map_val
    {K X : SSet.{u}} (p : K ⟶ X) {m n : SimplexCategory} (θ : m ⟶ n)
    (s : (leftJoinExtensions p).obj (op n)) :
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p m)
      ((leftJoinExtensions p).map θ.op s)).val =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.stdSimplex.map θ ×ₘ 𝟙 K) ≫
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p n) s).val := rfl

/-- **HTT Example 5.5.6.13 (first assertion).** A morphism `f : c → d` in an ∞-category `C` is
`(-2)`-truncated if and only if it is an equivalence (i.e. an isomorphism in the homotopy
category `hC`). -/
theorem isTruncatedMorphism_neg_two_iff_isIso
    {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsTruncatedMorphism (-2) f ↔ IsIso (SSet.HomotopyCategory.homMk f) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  have : (leftJoinExtensions p).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions p
  have hEquiv : IsTruncatedMorphism (-2) f ↔
      IsTruncatedObject (-2) (sharedOvercategoryVertex f) := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) f]
    let eOv := simplicialOvercategoryIsoShared p
    have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := -2)
      (SSet.categoricalEquivalences.of_isIso eOv.hom) (overcategoryVertex f)
    have hv : eOv.hom.app (op ⦋0⦌) (overcategoryVertex f) = sharedOvercategoryVertex f := by
      change (eOv.inv ≫ eOv.hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
      rw [eOv.inv_hom_id]; rfl
    rw [hv] at h
    exact h.symm
  have hidVertex : sharedOvercategoryVertex (SSet.Edge.id d) =
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity d := by
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
    apply Subtype.ext
    rw [sharedOvercategoryVertex_simplexEquiv_val]
    have hconst : SSet.yonedaEquiv.symm (SSet.Edge.id d).edge =
        (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h1 : (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.const d := (SSet.comp_const _ _).symm
      rw [h1, SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    rw [hconst, SSet.comp_const]
    exact (LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right d).symm
  have hidFinal : IsFinal (leftJoinExtensions p) (sharedOvercategoryVertex (SSet.Edge.id d)) := by
    rw [hidVertex]; exact LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity d
  rw [hEquiv, isTruncatedObject_neg_two_iff_isHFinal]
  constructor
  · intro hfHFinal
    have hidHFinal : SimplicialMap.IsHFinal (sharedOvercategoryVertex (SSet.Edge.id d)) :=
      (isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hidFinal)
    obtain ⟨hTermId⟩ := SimplicialMap.IsHFinal.isTerminal_homotopyCategory hidHFinal
    obtain ⟨hTermF⟩ := SimplicialMap.IsHFinal.isTerminal_homotopyCategory hfHFinal
    let eIso := hTermId.uniqueUpToIso hTermF
    obtain ⟨α, hα⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom eIso.hom
    let j1 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
    let σMap : (Δ[2] : SSet.{u}) ⟶ C :=
      j1.inv ≫ ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌) α.edge).val
    let σ : C _⦋2⦌ := SSet.yonedaEquiv σMap
    have hσ_d0 : C.δ (0 : Fin 3) σ = f.edge := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      have hjn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hjn
      have h0 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) =
          stdSimplex.δ (0 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      have hcomm : stdSimplex.δ (0 : Fin 3) ≫ j1.inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        apply (cancel_mono j1.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hjn, h0,
          Iso.inv_hom_id_assoc]
      rw [← Category.assoc, hcomm, Category.assoc]
      have hnat := leftJoinExtensionsSimplexEquiv_map_val p (SimplexCategory.δ (0 : Fin 2)) α.edge
      rw [← hnat]
      have htgt : (leftJoinExtensions p).δ (0 : Fin 2) α.edge = sharedOvercategoryVertex f := α.tgt_eq
      change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌)
          ((leftJoinExtensions p).δ (0 : Fin 2) α.edge)).val) = f.edge
      rw [htgt, sharedOvercategoryVertex_simplexEquiv_val, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    have hσ_d1 : C.δ (1 : Fin 3) σ = (SSet.Edge.id d).edge := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      have hjn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hjn
      have h1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) =
          stdSimplex.δ (1 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      have hcomm : stdSimplex.δ (1 : Fin 3) ≫ j1.inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        apply (cancel_mono j1.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hjn, h1,
          Iso.inv_hom_id_assoc]
      rw [← Category.assoc, hcomm, Category.assoc]
      have hnat := leftJoinExtensionsSimplexEquiv_map_val p (SimplexCategory.δ (1 : Fin 2)) α.edge
      rw [← hnat]
      have hsrc : (leftJoinExtensions p).δ (1 : Fin 2) α.edge =
          sharedOvercategoryVertex (SSet.Edge.id d) := α.src_eq
      change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌)
          ((leftJoinExtensions p).δ (1 : Fin 2) α.edge)).val) = (SSet.Edge.id d).edge
      rw [hsrc, sharedOvercategoryVertex_simplexEquiv_val, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    have hσ_d2 : C.δ (2 : Fin 3) σ = (α.map (leftJoinExtensionsProjection p)).edge := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ j1.inv =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
        apply (cancel_mono j1.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      rw [h2]; rfl
    have hIsoα : IsIso (SSet.HomotopyCategory.homMk α) := by rw [hα]; exact eIso.isIso_hom
    have hIsoProj : IsIso (SSet.HomotopyCategory.homMk (α.map (leftJoinExtensionsProjection p))) := by
      have hF : (SSet.hoFunctor.map (leftJoinExtensionsProjection p)).toFunctor.map
          (SSet.HomotopyCategory.homMk α) =
          SSet.HomotopyCategory.homMk (α.map (leftJoinExtensionsProjection p)) := rfl
      rw [← hF]
      exact Functor.map_isIso _ _
    have hs0 : (leftJoinExtensionsProjection p).app (op ⦋0⦌)
        (sharedOvercategoryVertex (SSet.Edge.id d)) = d :=
      sharedOvercategoryVertex_projection (SSet.Edge.id d)
    have hs1 : (leftJoinExtensionsProjection p).app (op ⦋0⦌)
        (sharedOvercategoryVertex f) = c :=
      sharedOvercategoryVertex_projection f
    let gEdge : SSet.Edge d c := SSet.Edge.mk (C.δ (2 : Fin 3) σ)
      (by rw [hσ_d2]; exact ((α.map (leftJoinExtensionsProjection p)).src_eq).trans hs0)
      (by rw [hσ_d2]; exact ((α.map (leftJoinExtensionsProjection p)).tgt_eq).trans hs1)
    have hIsoG : IsIso (SSet.HomotopyCategory.homMk gEdge) := by
      have aux : ∀ {a b : C _⦋0⦌} (ha : a = d) (hb : b = c) (e' : SSet.Edge a b),
          e'.edge = gEdge.edge → IsIso (SSet.HomotopyCategory.homMk e') →
            IsIso (SSet.HomotopyCategory.homMk gEdge) := by
        rintro a b rfl rfl e' he' hI
        have : e' = gEdge := SSet.Edge.ext he'
        rwa [← this]
      exact aux hs0 hs1 (α.map (leftJoinExtensionsProjection p)) hσ_d2.symm hIsoProj
    have hcs : SSet.Edge.CompStruct gEdge f (SSet.Edge.id d) :=
      SSet.Edge.CompStruct.mk σ rfl hσ_d0 hσ_d1
    have hgf : SSet.HomotopyCategory.homMk gEdge ≫ SSet.HomotopyCategory.homMk f = 𝟙 _ := by
      rw [SSet.HomotopyCategory.homMk_comp_homMk hcs, SSet.HomotopyCategory.homMk_id]
    have hIsoComp : IsIso (SSet.HomotopyCategory.homMk gEdge ≫ SSet.HomotopyCategory.homMk f) := by
      rw [hgf]; infer_instance
    exact IsIso.of_isIso_comp_left (SSet.HomotopyCategory.homMk gEdge)
      (SSet.HomotopyCategory.homMk f)
  · intro hIso
    let gHom : SSet.HomotopyCategory.mk d ⟶ SSet.HomotopyCategory.mk c :=
      inv (SSet.HomotopyCategory.homMk f)
    obtain ⟨g0, hg0⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom gHom
    let g : SSet.Edge d c := g0
    have hg : SSet.HomotopyCategory.homMk g = gHom := hg0
    have hRight : SSet.HomotopyCategory.homMk g ≫ SSet.HomotopyCategory.homMk f =
        SSet.HomotopyCategory.homMk (SSet.Edge.id d) := by
      rw [hg, SSet.HomotopyCategory.homMk_id]; exact IsIso.inv_hom_id _
    obtain ⟨τ⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      hRight
    let j1 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
    let αSimplex : (leftJoinExtensions p) _⦋1⦌ :=
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm
        ⟨j1.hom ≫ SSet.yonedaEquiv.symm τ.simplex, by
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          have h2 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            rw [CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
            congr 1; ext i : 3; fin_cases i; rfl
          rw [h2, Category.assoc]
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
            Equiv.apply_symm_apply, τ.d₀, SSet.yonedaEquiv_const]
          exact f.tgt_eq⟩
    have hα_src : (leftJoinExtensions p).δ (1 : Fin 2) αSimplex =
        sharedOvercategoryVertex (SSet.Edge.id d) := by
      apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
      apply Subtype.ext
      rw [sharedOvercategoryVertex_simplexEquiv_val]
      have hnat := leftJoinExtensionsSimplexEquiv_map_val p (SimplexCategory.δ (1 : Fin 2)) αSimplex
      change ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌)
        ((leftJoinExtensions p).map (SimplexCategory.δ (1 : Fin 2)).op αSimplex)).val = _
      rw [hnat]
      have hval : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌)
          αSimplex).val = j1.hom ≫ SSet.yonedaEquiv.symm τ.simplex := rfl
      rw [hval, ← Category.assoc]
      have hjn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hjn
      have h1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) =
          stdSimplex.δ (1 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      rw [show LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ j1.hom =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
            stdSimplex.δ (1 : Fin 3) by rw [hjn, h1]]
      rw [Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact τ.d₁
    have hα_tgt : (leftJoinExtensions p).δ (0 : Fin 2) αSimplex =
        sharedOvercategoryVertex f := by
      apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
      apply Subtype.ext
      rw [sharedOvercategoryVertex_simplexEquiv_val]
      have hnat := leftJoinExtensionsSimplexEquiv_map_val p (SimplexCategory.δ (0 : Fin 2)) αSimplex
      change ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌)
        ((leftJoinExtensions p).map (SimplexCategory.δ (0 : Fin 2)).op αSimplex)).val = _
      rw [hnat]
      have hval : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌)
          αSimplex).val = j1.hom ≫ SSet.yonedaEquiv.symm τ.simplex := rfl
      rw [hval, ← Category.assoc]
      have hjn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hjn
      have h0 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) =
          stdSimplex.δ (0 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      rw [show LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ j1.hom =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
            stdSimplex.δ (0 : Fin 3) by rw [hjn, h0]]
      rw [Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact τ.d₀
    let α : SSet.Edge (sharedOvercategoryVertex (SSet.Edge.id d)) (sharedOvercategoryVertex f) :=
      SSet.Edge.mk αSimplex hα_src hα_tgt
    have hα_proj : (α.map (leftJoinExtensionsProjection p)).edge = g.edge := by
      have hmap : (leftJoinExtensionsProjection p).app (op ⦋1⦌) αSimplex =
          SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
            (j1.hom ≫ SSet.yonedaEquiv.symm τ.simplex)) := by
        rfl
      change (leftJoinExtensionsProjection p).app (op ⦋1⦌) αSimplex = g.edge
      rw [hmap, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      have h2 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) =
          stdSimplex.δ (2 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      rw [h2, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact τ.d₂
    have hRF : IsRightFibration (leftJoinExtensionsProjection p) :=
      (isRightFibration_iff_rightFibrations _).2
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection p)
    have hIsoG : IsIso (SSet.HomotopyCategory.homMk (α.map (leftJoinExtensionsProjection p))) := by
      have hs0 : (leftJoinExtensionsProjection p).app (op ⦋0⦌)
          (sharedOvercategoryVertex (SSet.Edge.id d)) = d :=
        sharedOvercategoryVertex_projection (SSet.Edge.id d)
      have hs1 : (leftJoinExtensionsProjection p).app (op ⦋0⦌)
          (sharedOvercategoryVertex f) = c :=
        sharedOvercategoryVertex_projection f
      have hgIso : IsIso (SSet.HomotopyCategory.homMk g) := by
        rw [hg]; dsimp only [gHom]; infer_instance
      have aux : ∀ {a b : C _⦋0⦌} (ha : a = d) (hb : b = c) (e' : SSet.Edge a b),
          e'.edge = g.edge → IsIso (SSet.HomotopyCategory.homMk e') := by
        rintro a b rfl rfl e' he'
        have : e' = g := SSet.Edge.ext he'
        rwa [this]
      exact aux hs0 hs1 (α.map (leftJoinExtensionsProjection p)) hα_proj
    have hIsoα : IsIso (SSet.HomotopyCategory.homMk α) :=
      isIso_homMk_of_isRightFibration (leftJoinExtensionsProjection p) hRF α hIsoG
    have hTr := (isTruncatedObject_iff_of_iso (asIso (SSet.HomotopyCategory.homMk α)) (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hidFinal)
    exact (isTruncatedObject_neg_two_iff_isHFinal _).1 hTr

/-! ## Section 4: Monomorphisms (Example 5.5.6.13) and pullback stability (Remark 5.5.6.12) -/

/-- **HTT Example 5.5.6.13 (definition of monomorphism).** A morphism `f : c → d` in an ∞-category
`C` is a monomorphism if it is `(-1)`-truncated. -/
@[expose] def IsMonomorphism {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    Prop :=
  IsTruncatedMorphism (-1) f

/-- The canonical restriction functor `C_{/f} ⟶ C_{/d}` sending a triangle over `f : c → d`
to its edge over `d`. -/
@[expose] def overcategoryEdgeToTarget {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    simplicialOvercategory (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C) ⟶
      simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact f.tgt_eq)

/-- A nonempty `(-1)`-truncated Kan complex is weakly contractible (`(-2)`-truncated). -/
private theorem isHomotopyTruncated_neg_two_of_neg_one_of_nonempty
    {K : SSet.{u}} [K.KanComplex] (hK : IsHomotopyTruncated (-1) K)
    (hne : Nonempty (K _⦋0⦌)) : IsHomotopyTruncated (-2) K := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension] at hK ⊢
  intro m _ f
  cases m with
  | zero =>
    obtain ⟨v⟩ := hne
    refine ⟨SSet.const v, ?_⟩
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨sv, hs⟩
    exfalso
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range sv).1 hs
    exact hi ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero i).symm⟩
  | succ m =>
    exact hK (m + 1) (by omega) f

/-- An empty Kan complex is `(-1)`-truncated. -/
private theorem isHomotopyTruncated_neg_one_of_isEmpty
    {K : SSet.{u}} [K.KanComplex] (he : IsEmpty (K _⦋0⦌)) : IsHomotopyTruncated (-1) K := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm f
  have hm1 : 1 ≤ m := by omega
  cases m with
  | zero => omega
  | succ m =>
    exfalso
    exact he.false (f.app (op ⦋0⦌) (boundaryLastVertex m))

/-- Helper: domain of a Kan fibration over a Kan complex is a Kan complex. -/
private theorem kanComplex_of_fibration_to_kan {E B : SSet.{u}} [B.KanComplex]
    (p : E ⟶ B) [Fibration p] : E.KanComplex :=
  isFibrant_of_fibration p

/-- Helper: transport `KanComplex` along an isomorphism. -/
private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Y.KanComplex] :
    X.KanComplex := by
  have : Fibration e.hom := (HomotopicalAlgebra.fibration_iff e.hom).2 (rlp_of_isIso _ e.hom)
  exact isFibrant_of_fibration e.hom

/-- Helper: transport `Quasicategory` along an isomorphism. -/
private theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  have : InnerFibration e.hom := (innerFibration_iff e.hom).2 (rlp_of_isIso _ e.hom)
  exact SSet.quasicategory_of_innerFibration e.hom

/-- Helper: `(monomorphisms SSet).rlp p` implies `Fibration p`. -/
private theorem fibration_of_rlp_monomorphisms {E B : SSet.{u}}
    (p : E ⟶ B) (hp : (monomorphisms SSet.{u}).rlp p) : Fibration p :=
  fibration_of_trivialKanFibrations (by rwa [trivialKanFibrations_eq_rlp_monomorphisms])

/-- Helper: a trivial Kan fibration between Kan complexes has a simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    {E B : SSet.{u}} [E.KanComplex] [B.KanComplex]
    (p : E ⟶ B) (hp : (monomorphisms SSet.{u}).rlp p) :
    HasSimplicialHomotopyInverse p := by
  have htriv : trivialKanFibrations p := by rwa [trivialKanFibrations_eq_rlp_monomorphisms]
  have hweq : simplicialGeometricWeakEquivalences p :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan p).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p).1 hweq)

/-- A weakly contractible Kan complex admits a relative deformation retraction onto any chosen
vertex `b : B _⦋0⦌`. -/
private theorem exists_relativeDeformationRetraction_of_isWeaklyContractible
    {B : SSet.{u}} [B.KanComplex] (hB : IsHomotopyTruncated (-2) B) (b : B _⦋0⦌) :
    ∃ H : B ⊗ (Δ[1] : SSet.{u}) ⟶ B,
      SSet.ι₀ ≫ H = SSet.const b ∧
      SSet.ι₁ ≫ H = 𝟙 B ∧
      ((SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ▷ (Δ[1] : SSet.{u})) ≫ H =
        fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const b := by
  have hrlp : (monomorphisms SSet.{u}).rlp (terminal.from B) := by
    intro X Y i hi
    have : Mono i := hi
    refine hasLiftingProperty_of_mono_of_forall_boundary (terminal.from B) 0 (fun m _ => ?_) i
      (fun k hk => by omega)
    constructor
    intro f g sq
    obtain ⟨l, hl⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (K := B) (-2)).1 hB m (by omega) f
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩
  let A : B.Subcomplex := Subcomplex.range (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  have : Mono (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) := stdSimplex.isTerminalObj₀.mono_from _
  let eA : (Δ[0] : SSet.{u}) ≅ (A : SSet.{u}) :=
    { hom := Subcomplex.toRange (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := (cancel_mono A.ι).1 (by
        rw [Category.id_comp, Category.assoc, Subcomplex.toRange_ι]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨y, rfl⟩⟩
        change (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B).app n
          ((stdSimplex.isTerminalObj₀.from A.toSSet).app n ⟨_, ⟨y, rfl⟩⟩) =
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B).app n y
        congr 1; apply stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm) }
  have heA : eA.hom ≫ A.ι = SSet.const b := Subcomplex.toRange_ι _
  let P := Subcomplex.unionProd.pushoutObjObj A (boundary 1)
  have hPmono : Mono P.ι := by
    rw [Subcomplex.unionProd.pushoutObjObj_ι]
    exact inferInstanceAs (Mono (Subcomplex.ι _))
  -- Build the map `B ⊗ ∂Δ[1] ⟶ B` sending `B ⊗ {0}` to `const b` and `B ⊗ {1}` to `𝟙 B`.
  let bdyMap : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ B :=
    { app := fun n => ↾fun p =>
        if (stdSimplex.objEquiv p.2.val).toOrderHom (0 : Fin (n.unop.len + 1)) = 0
        then (SSet.const b : B ⟶ B).app n p.1
        else p.1
      naturality := fun {m n} θ => by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨s, hs⟩⟩
        have hconst : ∀ i : Fin (m.unop.len + 1),
            (stdSimplex.objEquiv s).toOrderHom i = (stdSimplex.objEquiv s).toOrderHom 0 := by
          obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s).1 hs
          intro i
          have hsi : (stdSimplex.objEquiv s).toOrderHom i ≠ k := fun h => hk ⟨i, h⟩
          have hs0 : (stdSimplex.objEquiv s).toOrderHom 0 ≠ k := fun h => hk ⟨0, h⟩
          fin_cases k
          · have h1 : (stdSimplex.objEquiv s).toOrderHom i = 1 := by
              revert hsi; generalize (stdSimplex.objEquiv s).toOrderHom i = a; fin_cases a <;> simp
            have h2 : (stdSimplex.objEquiv s).toOrderHom 0 = 1 := by
              revert hs0; generalize (stdSimplex.objEquiv s).toOrderHom 0 = a; fin_cases a <;> simp
            rw [h1, h2]
          · have h1 : (stdSimplex.objEquiv s).toOrderHom i = 0 := by
              revert hsi; generalize (stdSimplex.objEquiv s).toOrderHom i = a; fin_cases a <;> simp
            have h2 : (stdSimplex.objEquiv s).toOrderHom 0 = 0 := by
              revert hs0; generalize (stdSimplex.objEquiv s).toOrderHom 0 = a; fin_cases a <;> simp
            rw [h1, h2]
        have hmap : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ s)).toOrderHom 0 =
            (stdSimplex.objEquiv s).toOrderHom (θ.unop.toOrderHom 0) := rfl
        have heq : ((stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ s)).toOrderHom 0 = 0) ↔
            ((stdSimplex.objEquiv s).toOrderHom 0 = 0) := by
          rw [hmap, hconst (θ.unop.toOrderHom 0)]
        change (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ s)).toOrderHom 0 = 0
            then (SSet.const b : B ⟶ B).app n (B.map θ x) else B.map θ x) =
          B.map θ (if (stdSimplex.objEquiv s).toOrderHom 0 = 0
            then (SSet.const b : B ⟶ B).app m x else x)
        by_cases h0 : (stdSimplex.objEquiv s).toOrderHom 0 = 0
        · simp only [heq.2 h0, h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom ((SSet.const b : B ⟶ B).naturality θ) x
        · simp only [mt heq.1 h0, h0, ↓reduceIte] }
  have hb0 : (B ◁ boundary.ι (1 : Fin 2)) ≫ bdyMap = fst B Δ[0] ≫ SSet.const b := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩
    change (if (stdSimplex.objEquiv ((boundary.ι (1 : Fin 2)).app n s).val).toOrderHom 0 = 0
        then (SSet.const b : B ⟶ B).app n x else x) =
      (SSet.const b : B ⟶ B).app n x
    have hv : (stdSimplex.objEquiv ((boundary.ι (1 : Fin 2)).app n s).val).toOrderHom 0 = 0 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (boundary.ι_ι (1 : Fin 2)) n) s
      change ((boundary.ι (1 : Fin 2)).app n s).val = (stdSimplex.δ (1 : Fin 2)).app n s at h1
      rw [h1]
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom 0) = 0
      have hz : (stdSimplex.objEquiv s).toOrderHom 0 = 0 := Fin.eq_zero _
      rw [hz]; rfl
    simp only [hv, ↓reduceIte]
  have hb1 : (B ◁ boundary.ι (0 : Fin 2)) ≫ bdyMap = fst B Δ[0] := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩
    change (if (stdSimplex.objEquiv ((boundary.ι (0 : Fin 2)).app n s).val).toOrderHom 0 = 0
        then (SSet.const b : B ⟶ B).app n x else x) = x
    have hv : (stdSimplex.objEquiv ((boundary.ι (0 : Fin 2)).app n s).val).toOrderHom 0 = 1 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (boundary.ι_ι (0 : Fin 2)) n) s
      change ((boundary.ι (0 : Fin 2)).app n s).val = (stdSimplex.δ (0 : Fin 2)).app n s at h1
      rw [h1]
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom 0) = 1
      have hz : (stdSimplex.objEquiv s).toOrderHom 0 = 0 := Fin.eq_zero _
      rw [hz]; rfl
    simp only [hv, one_ne_zero, ↓reduceIte]
  have hGlue : (A.ι ▷ (∂Δ[1] : SSet.{u})) ≫ bdyMap =
      ((A : SSet.{u}) ◁ (boundary 1).ι) ≫ (fst (A : SSet.{u}) Δ[1] ≫ A.ι) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨s, hs⟩⟩
    change (if (stdSimplex.objEquiv s).toOrderHom 0 = 0
        then (SSet.const b : B ⟶ B).app n (A.ι.app n x) else A.ι.app n x) = A.ι.app n x
    have hAconst : A.ι ≫ (SSet.const b : B ⟶ B) = A.ι := by
      have h1 : A.ι = eA.inv ≫ SSet.const b := by rw [← heA, Iso.inv_hom_id_assoc]
      rw [h1, Category.assoc, SSet.comp_const]
    by_cases h0 : (stdSimplex.objEquiv s).toOrderHom 0 = 0
    · simp only [h0, ↓reduceIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hAconst n) x
    · simp only [h0, ↓reduceIte]
  let topMap := P.isPushout.desc bdyMap (fst (A : SSet.{u}) Δ[1] ≫ A.ι) hGlue
  have sq : CommSq topMap P.ι (terminal.from B) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hrlp P.ι hPmono).sq_hasLift sq).exists_lift
  have hLeft : (B ◁ (boundary 1).ι) ≫ l.l = bdyMap := by
    have h1 : B ◁ (boundary 1).ι = P.inl ≫ P.ι := P.inl_ι.symm
    rw [h1, Category.assoc, l.fac_left, P.isPushout.inl_desc]
  have hRightA : (A.ι ▷ (Δ[1] : SSet.{u})) ≫ l.l = fst (A : SSet.{u}) Δ[1] ≫ A.ι := by
    have h2 : A.ι ▷ (Δ[1] : SSet.{u}) = P.inr ≫ P.ι := P.inr_ι.symm
    rw [h2, Category.assoc, l.fac_left, P.isPushout.inr_desc]
  have hRight : ((SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ▷ (Δ[1] : SSet.{u})) ≫ l.l =
      fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const b := by
    rw [← heA, MonoidalCategory.comp_whiskerRight_assoc, hRightA,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, heA]
  refine ⟨l.l, ?_, ?_, hRight⟩
  · have hι₀ : SSet.ι₀ = CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (B ◁ boundary.ι (1 : Fin 2)) ≫ (B ◁ (boundary 1).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, boundary.ι_ι, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hι₀, Category.assoc, Category.assoc, hLeft, hb0]
    rw [CartesianMonoidalCategory.lift_fst_assoc]
    exact SSet.comp_const (𝟙 B) b
  · have hι₁ : SSet.ι₁ = CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (B ◁ boundary.ι (0 : Fin 2)) ≫ (B ◁ (boundary 1).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, boundary.ι_ι, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hι₁, Category.assoc, Category.assoc, hLeft, hb1]
    exact CartesianMonoidalCategory.lift_fst _ _

/-- The strict fiber inclusion of a Kan fibration over a weakly contractible Kan complex has a
simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_pullback_fst_of_isWeaklyContractible
    {E B : SSet.{u}} [E.KanComplex] [B.KanComplex]
    (p : E ⟶ B) [Fibration p] (hB : IsHomotopyTruncated (-2) B) (b : B _⦋0⦌) :
    HasSimplicialHomotopyInverse (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) := by
  let i : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  let r : B ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B
  have hr : i ≫ r = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨H, h₀, h₁, hi⟩ := exists_relativeDeformationRetraction_of_isWeaklyContractible hB b
  have h₀' : SSet.ι₀ ≫ H = r ≫ i := h₀.trans (SSet.comp_const r b).symm
  obtain ⟨s, K, hs, _, hK₀, hK₁, _, _⟩ :=
    LeanFormalizations.Quasicategories.exists_pullback_relativeDeformationRetraction
      i p r hr H h₀' h₁ hi
  have hSnd : HasSimplicialHomotopyInverse (pullback.snd i p) := by
    refine ⟨s, ⟨⟨fst _ (Δ[1] : SSet.{u}), by simp [hs], by simp, by simp⟩⟩,
      ⟨⟨K, hK₀, hK₁, by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hx⟩, _⟩
        exact hx.elim⟩⟩⟩
  let e := pullbackSymmetry p i
  have : (pullback p i).KanComplex := kanComplex_vertexFiber p b
  have : (pullback i p).KanComplex := kanComplex_of_iso e.symm
  have hEq : pullback.fst p i = e.hom ≫ pullback.snd i p := by simp [e]
  rw [hEq]
  exact hasSimplicialHomotopyInverse_of_iso_square (pullback.snd i p) (e.hom ≫ pullback.snd i p)
    e.inv (Iso.refl E).hom (by simp) hSnd

/-- A right fibration between quasicategories whose strict vertex fibers are `(-1)`-truncated is
fully faithful. -/
private theorem IsRightFibration.isFullyFaithful_of_neg_one_truncated_fibers
    {E D : SSet.{u}} [E.Quasicategory] [D.Quasicategory] {π : E ⟶ D} (hπ : IsRightFibration π)
    (hfib : ∀ x : D _⦋0⦌, IsHomotopyTruncated (-1) (pullback π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))) :
    SimplicialMap.IsFullyFaithful π := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  intro u v
  let x : D _⦋0⦌ := π.app (op ⦋0⦌) u
  let y : D _⦋0⦌ := π.app (op ⦋0⦌) v
  let projV : leftJoinExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E) ⟶ E :=
    leftJoinExtensionsProjection (SSet.const v)
  let projY : leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ⟶ D :=
    leftJoinExtensionsProjection (SSet.const y)
  let qV : leftJoinExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E) ⟶
      leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
    LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const v) π ≫
      eqToHom (congrArg leftJoinExtensions (SSet.const_comp v π))
  have hqV_proj : qV ≫ projY = projV ≫ π := by
    dsimp only [qV, projY, projV]
    rw [Category.assoc,
      LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection (SSet.const_comp v π),
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection]
  have hqV_rlp : (monomorphisms SSet.{u}).rlp qV :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
        ((isRightFibration_iff_rightFibrations π).1 hπ) (SSet.const v))
      (rlp_of_isIso (monomorphisms SSet.{u}) _)
  -- Intermediate pullback `M = pullback (projV ≫ π) (const x)`.
  let M : SSet.{u} := pullback (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  let mToBase : M ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y :=
    pullback.lift (pullback.fst _ _ ≫ qV) (pullback.snd _ _)
      (by rw [Category.assoc, hqV_proj, pullback.condition])
  have hpbBase : IsPullback (pullback.fst (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))
      mToBase qV (pullback.fst projY (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    have hs : mToBase ≫ pullback.snd projY (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) =
        pullback.snd (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) :=
      pullback.lift_snd _ _ _
    rw [hs, hqV_proj]
    exact IsPullback.of_hasPullback _ _
  have hmToBase_rlp : (monomorphisms SSet.{u}).rlp mToBase :=
    (monomorphisms SSet.{u}).rlp.of_isPullback hpbBase hqV_rlp
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have : Fibration mToBase := fibration_of_rlp_monomorphisms mToBase hmToBase_rlp
  have : M.KanComplex := kanComplex_of_fibration_to_kan mToBase
  have hBaseHE : HasSimplicialHomotopyInverse mToBase :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms mToBase hmToBase_rlp
  -- Fiber projection `mToFib : M ⟶ pullback π (const x)`.
  let Ex : SSet.{u} := pullback π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  let mToFib : M ⟶ Ex :=
    pullback.lift (pullback.fst _ _ ≫ projV) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hpbFib : IsPullback (pullback.fst (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))
      mToFib projV (pullback.fst π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    have hs : mToFib ≫ pullback.snd π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) =
        pullback.snd (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) :=
      pullback.lift_snd _ _ _
    rw [hs]
    exact IsPullback.of_hasPullback _ _
  have : Ex.KanComplex := by
    have hExRF : IsRightFibration (pullback.snd π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) :=
      (isRightFibration_iff_rightFibrations _).2
        (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
          (IsPullback.of_hasPullback π _) ((isRightFibration_iff_rightFibrations π).1 hπ))
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : Fibration (pullback.snd π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) :=
      fibration_of_isRightFibration_of_kanComplex _ hExRF
    exact kanComplex_of_fibration_to_kan (pullback.snd π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))
  have hmToFib_rf : IsRightFibration mToFib :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback hpbFib
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _))
  have : Fibration mToFib :=
    fibration_of_isRightFibration_of_kanComplex mToFib hmToFib_rf
  -- Vertex `u₀` of `Ex` lifting `u`.
  let u₀Map : (Δ[0] : SSet.{u}) ⟶ Ex :=
    pullback.lift (SSet.const u) (𝟙 Δ[0]) (by rw [Category.id_comp, SSet.const_comp])
  let u₀ : Ex _⦋0⦌ := SSet.yonedaEquiv u₀Map
  have hu₀_fst : (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex) ≫ pullback.fst π (SSet.const x) =
      SSet.const u := by
    have h1 : (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex) = u₀Map := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [h1]
    exact pullback.lift_fst _ _ _
  have hExContractible : IsHomotopyTruncated (-2) Ex :=
    isHomotopyTruncated_neg_two_of_neg_one_of_nonempty (hfib x) ⟨u₀⟩
  have hFibInclHE : HasSimplicialHomotopyInverse (pullback.fst mToFib (SSet.const u₀)) :=
    hasSimplicialHomotopyInverse_pullback_fst_of_isWeaklyContractible mToFib hExContractible u₀
  -- Identify `pullback mToFib (const u₀)` with `rightMappingSpace u v`, compatibly with `mToBase`.
  have hpbMap : IsPullback
      (pullback.fst mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex) ≫
        pullback.fst (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))
      (pullback.snd mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex))
      projV (SSet.const u : (Δ[0] : SSet.{u}) ⟶ E) := by
    rw [← hu₀_fst]
    exact (IsPullback.of_hasPullback mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex)).paste_horiz hpbFib
  let isoFib : pullback mToFib (SSet.const u₀) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace u v :=
    hpbMap.isoPullback
  have hComp : isoFib.hom ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap π u v =
      pullback.fst mToFib (SSet.const u₀) ≫ mToBase := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
    -- Compare both maps `simplicialJoin (pullback mToFib (const u₀)) Δ[0] ⟶ D` via `simplicialJoinUnderRightAdjunction`.
    let T := pullback mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex)
    let eV := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
      T (Under.mk (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E))
    let eY := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
      T (Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
    have hLHS : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T u v isoFib.hom).val =
        (eV.symm (isoFib.hom ≫ pullback.fst projV (SSet.const u : (Δ[0] : SSet.{u}) ⟶ E))).right := rfl
    have hRHS : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y
        (pullback.fst mToFib (SSet.const u₀) ≫ mToBase)).val =
        (eY.symm ((pullback.fst mToFib (SSet.const u₀) ≫ mToBase) ≫
          pullback.fst projY (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))).right := rfl
    have hEqFst : (pullback.fst mToFib (SSet.const u₀) ≫ mToBase) ≫
        pullback.fst projY (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) =
        (isoFib.hom ≫ pullback.fst projV (SSet.const u : (Δ[0] : SSet.{u}) ⟶ E)) ≫ qV := by
      have h2 : isoFib.hom ≫ pullback.fst projV (SSet.const u : (Δ[0] : SSet.{u}) ⟶ E) =
          pullback.fst mToFib (SSet.const u₀) ≫
            pullback.fst (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) :=
        hpbMap.isoPullback_hom_fst
      have h3 : mToBase ≫ pullback.fst projY (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) =
          pullback.fst (projV ≫ π) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) ≫ qV :=
        pullback.lift_fst _ _ _
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h3).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qV) h2.symm)))
    rw [hLHS, hRHS]
    -- Compare `(eV.symm g).right ≫ π` with `(eY.symm (g ≫ qV)).right` on `g := isoFib.hom ≫ pullback.fst projV (const u)`.
    have hPost : ∀ (g : T ⟶ leftJoinExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)),
        (eY.symm (g ≫ qV)).right = (eV.symm g).right ≫ π := by
      intro g
      have hT : ∀ {r₁ r₂ : (Δ[0] : SSet.{u}) ⟶ D} (hr : r₁ = r₂)
          (k : T ⟶ leftJoinExtensions r₁),
          (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
            T (Under.mk r₂)).symm (k ≫ eqToHom (congrArg leftJoinExtensions hr))).right =
          (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
            T (Under.mk r₁)).symm k).right := by
        rintro r₁ r₂ rfl k
        exact congrArg (fun z => (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
            T (Under.mk r₁)).symm z).right) (Category.comp_id k)
      have h1 : g ≫ qV = (g ≫ LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const v) π) ≫
          eqToHom (congrArg leftJoinExtensions (SSet.const_comp v π)) := by
        dsimp only [qV]; rw [Category.assoc]
      have h2 := congrArg (fun z => (eY.symm z).right) h1
      have h3 := hT (SSet.const_comp v π)
        (g ≫ LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const v) π)
      -- Use naturality of `simplicialJoinUnderRightAdjunction` in the right argument (`Under.homMk π`).
      have h4 : (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
          T (Under.mk (SSet.const v ≫ π))).symm
          (g ≫ LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const v) π)).right =
          (eV.symm g).right ≫ π := by
        have hnat := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv_naturality_right_symm
          (X := T) (Y := Under.mk (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E))
          (Y' := Under.mk (SSet.const v ≫ π)) g (Under.homMk π rfl)
        exact congrArg Under.Hom.right hnat
      exact h2.trans (h3.trans h4)
    have h4 := congrArg (fun z => (eY.symm z).right) hEqFst
    exact (h4.trans (hPost _)).symm
  have hCompHE : HasSimplicialHomotopyInverse
      (pullback.fst mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex) ≫ mToBase) := by
    have : (LeanFormalizations.Quasicategories.rightMappingSpace u v).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex u v
    have : (pullback mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex)).KanComplex :=
      kanComplex_of_iso isoFib
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
    have h1 := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hFibInclHE
    have h2 := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hBaseHE
    infer_instance
  have : (LeanFormalizations.Quasicategories.rightMappingSpace u v).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex u v
  have : (pullback mToFib (SSet.const u₀ : (Δ[0] : SSet.{u}) ⟶ Ex)).KanComplex :=
    kanComplex_of_iso isoFib
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ isoFib.hom (Iso.refl _).hom
    (by rw [Iso.refl_hom, Category.comp_id]; exact hComp.symm) hCompHE

/-- An object `y` of an ∞-category `D` is `(-1)`-truncated if and only if the overcategory
projection `D_{/y} ⟶ D` is fully faithful. -/
private theorem isTruncatedObject_neg_one_iff_isFullyFaithful_overcategoryProjection
    {D : SSet.{u}} [D.Quasicategory] (y : D _⦋0⦌) :
    IsTruncatedObject (-1) y ↔
      SimplicialMap.IsFullyFaithful
        (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let π := leftJoinExtensionsProjection p
  have : (leftJoinExtensions p).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions p
  have hRF : IsRightFibration π :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection p)
  constructor
  · intro hy
    refine hRF.isFullyFaithful_of_neg_one_truncated_fibers fun x ↦ ?_
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) (-1)).1 (hy x)
  · intro hff x
    have hshared : IsHomotopyTruncated (-1) (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
      have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
      by_cases hne : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌)
      · obtain ⟨u₀⟩ := hne
        let u₀' : (pullback π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ := u₀
        let u : (leftJoinExtensions p) _⦋0⦌ :=
          (pullback.fst π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) u₀'
        have hu : π.app (op ⦋0⦌) u = x := by
          have hu₀Map : SSet.yonedaEquiv.symm u₀' ≫
              pullback.fst π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D) ≫ π =
              SSet.const x := by
            rw [pullback.condition, ← Category.assoc, SSet.comp_const]
          have h1 := congrArg SSet.yonedaEquiv hu₀Map
          rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
          exact h1
        let v := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
        have hv : π.app (op ⦋0⦌) v = y :=
          LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity y
        have hvFinal : IsFinal (leftJoinExtensions p) v :=
          LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y
        have hMapUV_contr : IsHomotopyTruncated (-2)
            (LeanFormalizations.Quasicategories.rightMappingSpace u v) := by
          have h1 := ((isTruncatedObject_neg_two_iff_isFinal v).2 hvFinal) u
          exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
            (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso u v).hom) (-2)).1 h1
        have hHE := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap π).1
          hff u v
        have : (LeanFormalizations.Quasicategories.rightMappingSpace u v).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex u v
        have : (LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) u)
            (π.app (op ⦋0⦌) v)).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have hTargetContr : IsHomotopyTruncated (-2)
            (LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) u)
              (π.app (op ⦋0⦌) v)) :=
          (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hHE (-2)).1 hMapUV_contr
        have hTarget : IsHomotopyTruncated (-2)
            (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
          have aux : ∀ {a b : D _⦋0⦌}, a = x → b = y →
              IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.rightMappingSpace a b) →
              IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
            rintro a b rfl rfl h; exact h
          exact aux hu hv hTargetContr
        exact hTarget.mono (by omega : (-2 : ℤ) ≤ -1)
      · have : IsEmpty ((LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌) :=
          not_nonempty_iff.1 hne
        exact isHomotopyTruncated_neg_one_of_isEmpty inferInstance
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) (-1)).2 hshared

private theorem simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right
    {K X : SSet.{u}} (p : K ⟶ X) (n : SimplexCategory) (s : (leftJoinExtensions p).obj (op n)) :
    (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
        (SSet.stdSimplex.obj n) (Under.mk p)).symm (SSet.yonedaEquiv.symm s)).right =
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p n) s).val := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
    (SSet.stdSimplex.obj n) (Under.mk p)
  let a := e.symm (SSet.yonedaEquiv.symm s)
  have h1 : (e a).app (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n))) = s := by
    have h0 := congrArg (fun g : SSet.stdSimplex.obj n ⟶ leftJoinExtensions p =>
      g.app (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n)))) (e.apply_symm_apply (SSet.yonedaEquiv.symm s))
    have h2 : (SSet.yonedaEquiv.symm s).app (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n))) = s := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    exact h0.trans h2
  have hright := congrArg Under.Hom.right h1
  rw [LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right,
    Equiv.symm_apply_apply] at hright
  have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (SSet.stdSimplex.obj n) ×ₘ 𝟙 K) =
      𝟙 (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.obj (SSet.stdSimplex.obj n, K)) :=
    CategoryTheory.Functor.map_id LeanFormalizations.Quasicategories.simplicialJoinBifunctor
      (SSet.stdSimplex.obj n, K)
  have h0 : 𝟙 (LeanFormalizations.Quasicategories.simplicialJoin (SSet.stdSimplex.obj n) K) ≫ a.right =
      a.right := Category.id_comp _
  exact h0.symm.trans ((congrArg (· ≫ a.right) hid.symm).trans hright)

/-- **HTT Example 5.5.6.13 (second assertion).** A morphism `f : c → d` in an ∞-category `C` is a
monomorphism (i.e. `(-1)`-truncated) if and only if the restriction functor `C_{/f} ⟶ C_{/d}` is
fully faithful. -/
theorem isMonomorphism_iff_isFullyFaithful_overcategoryEdgeToTarget
    {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsMonomorphism f ↔ SimplicialMap.IsFullyFaithful (overcategoryEdgeToTarget f) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  have hδ0q : stdSimplex.δ (0 : Fin 2) ≫ q = p := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact f.tgt_eq
  let rMap : leftJoinExtensions q ⟶ leftJoinExtensions p :=
    leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) q ≫ eqToHom (congrArg leftJoinExtensions hδ0q)
  have : (leftJoinExtensions p).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions p
  have : (leftJoinExtensions q).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions q
  have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have : (simplicialOvercategory q).Quasicategory := quasicategory_simplicialOvercategory q
  have : (leftJoinExtensions (SSet.const (sharedOvercategoryVertex f) :
      (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  -- Step 1: `IsMonomorphism f ↔ IsTruncatedObject (-1) (sharedOvercategoryVertex f)`.
  have h1 : IsMonomorphism f ↔ IsTruncatedObject (-1) (sharedOvercategoryVertex f) := by
    change IsTruncatedMorphism (-1) f ↔ _
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) f]
    let eOv := simplicialOvercategoryIsoShared p
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := -1)
      (SSet.categoricalEquivalences.of_isIso eOv.hom) (overcategoryVertex f)
    have hv : eOv.hom.app (op ⦋0⦌) (overcategoryVertex f) = sharedOvercategoryVertex f := by
      change (eOv.inv ≫ eOv.hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
      rw [eOv.inv_hom_id]; rfl
    rw [hv] at h
    exact h.symm
  -- Step 2: compare `overcategoryEdgeToTarget f` with `rMap` via `simplicialOvercategoryIsoShared`,
  -- and `rMap` with `leftJoinExtensionsProjection (const (sharedOvercategoryVertex f))` via
  -- `sharedIteratedOvercategoryEdgeIso f`.
  have hSq1 : overcategoryEdgeToTarget f ≫ (simplicialOvercategoryIsoShared p).hom =
      (simplicialOvercategoryIsoShared q).hom ≫ rMap := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p n.unop).injective
    apply Subtype.ext
    have hTr : ∀ {r₁ r₂ : (Δ[0] : SSet.{u}) ⟶ C} (hr : r₁ = r₂) (v : (leftJoinExtensions r₁).obj n),
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r₂ n.unop)
          ((eqToHom (congrArg leftJoinExtensions hr)).app n v)).val =
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r₁ n.unop) v).val := by
      rintro r₁ r₂ rfl v; rfl
    have hSimplex : ∀ {K : SSet.{u}} (r : K ⟶ C) (z : (simplicialOvercategory r).obj n),
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r n.unop)
          ((simplicialOvercategoryIsoShared r).hom.app n z)).val =
        (simplicialOvercategoryHomEquiv r (SSet.stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm z)).val := by
      intro K r z
      have h1 := simplicialOvercategoryIsoShared_homEquiv r (SSet.yonedaEquiv.symm z)
      have h2 : SSet.yonedaEquiv.symm z ≫ (simplicialOvercategoryIsoShared r).hom =
          SSet.yonedaEquiv.symm ((simplicialOvercategoryIsoShared r).hom.app n z) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h3 := congrArg (fun g => (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
          (SSet.stdSimplex.obj n.unop) (Under.mk r)).symm g).right) h2
      have h4 : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv r n.unop)
            ((simplicialOvercategoryIsoShared r).hom.app n z)).val =
          (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
            (SSet.stdSimplex.obj n.unop) (Under.mk r)).symm
            (SSet.yonedaEquiv.symm ((simplicialOvercategoryIsoShared r).hom.app n z))).right :=
        (simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right r n.unop _).symm
      exact h4.trans (h3.symm.trans h1)
    change ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p n.unop)
        ((simplicialOvercategoryIsoShared p).hom.app n ((overcategoryEdgeToTarget f).app n s))).val =
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p n.unop)
        ((eqToHom (congrArg leftJoinExtensions hδ0q)).app n
          ((leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) q).app n
            ((simplicialOvercategoryIsoShared q).hom.app n s)))).val
    rw [hTr hδ0q, hSimplex p]
    have hL : SSet.yonedaEquiv.symm ((overcategoryEdgeToTarget f).app n s) =
        SSet.yonedaEquiv.symm s ≫ overcategoryEdgeToTarget f := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hL' : (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((overcategoryEdgeToTarget f).app n s))).val =
        (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm s ≫ overcategoryEdgeToTarget f)).val :=
      congrArg (fun g => (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj n.unop) g).val) hL
    have hMid := simplicialOvercategoryHomEquiv_restrict (p := q) (r := p)
      (stdSimplex.δ (0 : Fin 2)) hδ0q (SSet.yonedaEquiv.symm s)
    have hR : ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
        (stdSimplex.δ (0 : Fin 2) ≫ q) n.unop)
        ((leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) q).app n
          ((simplicialOvercategoryIsoShared q).hom.app n s))).val =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (SSet.stdSimplex.obj n.unop) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q n.unop)
          ((simplicialOvercategoryIsoShared q).hom.app n s)).val := rfl
    exact hL'.trans (hMid.trans (by rw [hR, hSimplex q]; rfl))
  have hff_iso : ∀ {X₁ Y₁ X₂ Y₂ : SSet.{u}} [X₁.Quasicategory] [Y₁.Quasicategory]
      [X₂.Quasicategory] [Y₂.Quasicategory]
      (g₁ : X₁ ⟶ Y₁) (g₂ : X₂ ⟶ Y₂) (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂),
      g₁ ≫ eY.hom = eX.hom ≫ g₂ →
      (SimplicialMap.IsFullyFaithful g₁ ↔ SimplicialMap.IsFullyFaithful g₂) := by
    intro X₁ Y₁ X₂ Y₂ _ _ _ _ g₁ g₂ eX eY hsq
    have hMapIso : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
        (e : A ≅ B) (a b : A _⦋0⦌),
        IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b) := by
      intro A B _ _ e a b
      have ha : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a := by
        change (e.hom ≫ e.inv).app (op ⦋0⦌) a = a; rw [e.hom_inv_id]; rfl
      have hb : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b := by
        change (e.hom ≫ e.inv).app (op ⦋0⦌) b = b; rw [e.hom_inv_id]; rfl
      have hObj : LeanFormalizations.Quasicategories.rightMappingSpace
          (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a))
          (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b)) =
          LeanFormalizations.Quasicategories.rightMappingSpace a b := by rw [ha, hb]
      refine ⟨⟨LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv
          (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b) ≫ eqToHom hObj, ?_, ?_⟩⟩
      · rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
        have aux : ∀ {h : A ⟶ A} (hh : h = 𝟙 A),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap h a b ≫
              eqToHom (by rw [hh]; rfl) = 𝟙 _ := by
          rintro h rfl; rw [eqToHom_refl, Category.comp_id]
          exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_id a b
        exact aux e.hom_inv_id
      · have aux2 : ∀ {a' b' : A _⦋0⦌} (ha' : a' = a) (hb' : b' = b),
            eqToHom (by rw [ha', hb']) ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b =
              LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a' b' ≫
              eqToHom (by rw [ha', hb']) := by
          rintro a' b' rfl rfl; simp
        rw [Category.assoc, aux2 ha hb, ← Category.assoc,
          ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
        have aux3 : ∀ {h : B ⟶ B} (hh : h = 𝟙 B),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap h
              (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b) ≫
              eqToHom (by rw [hh]; rfl) = 𝟙 _ := by
          rintro h rfl; rw [eqToHom_refl, Category.comp_id]
          exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_id _ _
        exact aux3 e.inv_hom_id
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap,
      SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    constructor
    · intro h x₂ y₂
      let x₁ := eX.inv.app (op ⦋0⦌) x₂
      let y₁ := eX.inv.app (op ⦋0⦌) y₂
      have hx : eX.hom.app (op ⦋0⦌) x₁ = x₂ := by
        change (eX.inv ≫ eX.hom).app (op ⦋0⦌) x₂ = x₂; rw [eX.inv_hom_id]; rfl
      have hy : eX.hom.app (op ⦋0⦌) y₁ = y₂ := by
        change (eX.inv ≫ eX.hom).app (op ⦋0⦌) y₂ = y₂; rw [eX.inv_hom_id]; rfl
      have aux : ∀ {a b : X₂ _⦋0⦌}, a = eX.hom.app (op ⦋0⦌) x₁ → b = eX.hom.app (op ⦋0⦌) y₁ →
          HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap g₂ a b) := by
        rintro a b rfl rfl
        have hcomp1 := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp g₁ eY.hom x₁ y₁).symm
        have hcomp2 := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp eX.hom g₂ x₁ y₁).symm
        have hXiso := hMapIso eX x₁ y₁
        have hYiso := hMapIso eY (g₁.app (op ⦋0⦌) x₁) (g₁.app (op ⦋0⦌) y₁)
        have : (LeanFormalizations.Quasicategories.rightMappingSpace x₁ y₁).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have : (LeanFormalizations.Quasicategories.rightMappingSpace (g₁.app (op ⦋0⦌) x₁)
            (g₁.app (op ⦋0⦌) y₁)).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have : (LeanFormalizations.Quasicategories.rightMappingSpace (eX.hom.app (op ⦋0⦌) x₁)
            (eX.hom.app (op ⦋0⦌) y₁)).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have : (LeanFormalizations.Quasicategories.rightMappingSpace ((g₁ ≫ eY.hom).app (op ⦋0⦌) x₁)
            ((g₁ ≫ eY.hom).app (op ⦋0⦌) y₁)).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have : (LeanFormalizations.Quasicategories.rightMappingSpace ((eX.hom ≫ g₂).app (op ⦋0⦌) x₁)
            ((eX.hom ≫ g₂).app (op ⦋0⦌) y₁)).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have : (LeanFormalizations.Quasicategories.rightMappingSpace
            (g₂.app (op ⦋0⦌) (eX.hom.app (op ⦋0⦌) x₁))
            (g₂.app (op ⦋0⦌) (eX.hom.app (op ⦋0⦌) y₁))).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        have hsqMap : ∀ {hA hB : X₁ ⟶ Y₂} (heq : hA = hB),
            HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap hA x₁ y₁) →
            HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap hB x₁ y₁) := by
          rintro hA hB rfl hh; exact hh
        have hAHE : HasSimplicialHomotopyInverse
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap (g₁ ≫ eY.hom) x₁ y₁) := by
          rw [← hcomp1, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
          have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (h x₁ y₁)
          infer_instance
        have hBHE := hsqMap hsq hAHE
        rw [← hcomp2, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp] at hBHE
        rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
        exact IsIso.of_isIso_comp_left
          (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap eX.hom x₁ y₁)) _
      exact aux hx.symm hy.symm
    · intro h x₁ y₁
      have hcomp1 := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp g₁ eY.hom x₁ y₁).symm
      have hcomp2 := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp eX.hom g₂ x₁ y₁).symm
      have hXiso := hMapIso eX x₁ y₁
      have hYiso := hMapIso eY (g₁.app (op ⦋0⦌) x₁) (g₁.app (op ⦋0⦌) y₁)
      have : (LeanFormalizations.Quasicategories.rightMappingSpace x₁ y₁).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace (g₁.app (op ⦋0⦌) x₁)
          (g₁.app (op ⦋0⦌) y₁)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace (eX.hom.app (op ⦋0⦌) x₁)
          (eX.hom.app (op ⦋0⦌) y₁)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace ((g₁ ≫ eY.hom).app (op ⦋0⦌) x₁)
          ((g₁ ≫ eY.hom).app (op ⦋0⦌) y₁)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace ((eX.hom ≫ g₂).app (op ⦋0⦌) x₁)
          ((eX.hom ≫ g₂).app (op ⦋0⦌) y₁)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have hsqMap : ∀ {hA hB : X₁ ⟶ Y₂} (heq : hA = hB),
          HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap hA x₁ y₁) →
          HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap hB x₁ y₁) := by
        rintro hA hB rfl hh; exact hh
      have hBHE : HasSimplicialHomotopyInverse
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap (eX.hom ≫ g₂) x₁ y₁) := by
        have : (LeanFormalizations.Quasicategories.rightMappingSpace
            (g₂.app (op ⦋0⦌) (eX.hom.app (op ⦋0⦌) x₁))
            (g₂.app (op ⦋0⦌) (eX.hom.app (op ⦋0⦌) y₁))).KanComplex :=
          LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
        rw [← hcomp2, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
        have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
          (h (eX.hom.app (op ⦋0⦌) x₁) (eX.hom.app (op ⦋0⦌) y₁))
        infer_instance
      have hAHE := hsqMap hsq.symm hBHE
      rw [← hcomp1, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp] at hAHE
      rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
      exact IsIso.of_isIso_comp_right _
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap eY.hom _ _))
  rw [h1, isTruncatedObject_neg_one_iff_isFullyFaithful_overcategoryProjection]
  have h2 := hff_iso
    (leftJoinExtensionsProjection (SSet.const (sharedOvercategoryVertex f) :
      (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p))
    rMap (sharedIteratedOvercategoryEdgeIso f) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (sharedIteratedOvercategoryEdgeIso_projection f).symm)
  have h3 := hff_iso (overcategoryEdgeToTarget f) rMap
    (simplicialOvercategoryIsoShared q) (simplicialOvercategoryIsoShared p) hSq1
  exact h2.trans h3.symm

/-! ### Remark 5.5.6.12: Pullback stability of `k`-truncated morphisms -/

/-- For a bifibration `p : X ⟶ S ⊗ T` with `T` an ∞-category, the first projection
`p ≫ fst S T : X ⟶ S` is a coCartesian fibration (dual of HTT Lemma 2.4.7.5 via Remark 2.4.7.3). -/
theorem IsBifibration.isCocartesianFibration_fst
    {X S T : SSet.{u}} [T.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p) :
    IsCocartesianFibration (p ≫ fst S T) := by
  have hop : IsBifibration (bifibrationOp p) := (isBifibration_iff_bifibrationOp p).1 hp
  have : T.op.Quasicategory := quasicategory_op
  have hcart : IsCartesianFibration (bifibrationOp p ≫ snd T.op S.op) := hop.isCartesianFibration_snd
  rwa [bifibrationOp_snd] at hcart

/-- Target evaluation `Fun(Δ¹, C) ⟶ C` on the arrow simplicial set of an ∞-category `C` is a
coCartesian fibration (HTT Corollary 2.4.7.12 / Remark 5.5.6.12). -/
theorem isCocartesianFibration_arrowEndpoint_one (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (LeanFormalizations.Quasicategories.arrowEndpoint C 1) := by
  have h := (isBifibration_arrowEndpoint C).isCocartesianFibration_fst
  rwa [CartesianMonoidalCategory.lift_fst] at h

/-- The edge of `C` represented by a `0`-simplex of the arrow simplicial set `(ihom Δ[1]).obj C`. -/
@[expose] def arrowVertexEdge {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    SSet.Edge ((LeanFormalizations.Quasicategories.arrowEndpoint C 0).app (op ⦋0⦌) v)
      ((LeanFormalizations.Quasicategories.arrowEndpoint C 1).app (op ⦋0⦌) v) :=
  SSet.Edge.mk
    (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v)))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from Δ[1]) =
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint,
            stdSimplex.δ_one_eq_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0, ← LeanFormalizations.Quasicategories.curry_arrowEndpoint,
        MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from Δ[1]) =
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint,
            stdSimplex.δ_zero_eq_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, ← LeanFormalizations.Quasicategories.curry_arrowEndpoint,
        MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

/-- Auxiliary equivalence between probes into the strict target fiber of the arrow simplicial set
and probes into the fat overcategory `C^{/d}`. -/
private def arrowTargetFiberToFatHomEquiv {C : SSet.{u}} (d : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ pullback (LeanFormalizations.Quasicategories.arrowEndpoint C 1)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) ≃
      (T ⟶ fatOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let swapT : (T ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ T :=
    CartesianMonoidalCategory.lift (snd (T ⊗ Δ[0]) Δ[1]) (fst (T ⊗ Δ[0]) Δ[1] ≫ fst T Δ[0])
  let unswapT : (Δ[1] : SSet.{u}) ⊗ T ⟶ (T ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (snd Δ[1] T) (stdSimplex.isTerminalObj₀.from _))
      (fst Δ[1] T)
  have hswap1 : swapT ≫ unswapT = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [swapT, unswapT]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [swapT, unswapT]
  have hswap2 : unswapT ≫ swapT = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [swapT, unswapT]
  have hι₀_swap : SSet.ι₀ ≫ swapT = fst T Δ[0] ≫ LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapT, SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    · simp [swapT, SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  have hι₁_swap : SSet.ι₁ ≫ swapT = fst T Δ[0] ≫ LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapT, SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    · simp [swapT, SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  refine
    { toFun := fun g =>
        let u : (Δ[1] : SSet.{u}) ⊗ T ⟶ C := MonoidalClosed.uncurry (g ≫ pullback.fst _ _)
        let h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 T ≫ u = SSet.const d := by
          rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, MonoidalClosed.curry_uncurry,
            Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
        (fatOvercategoryHomEquiv p T).symm
          ⟨fatJoin.desc (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 T ≫ u)
            (swapT ≫ u) p
            (by rw [← Category.assoc, hι₀_swap, Category.assoc])
            (by rw [← Category.assoc, hι₁_swap, Category.assoc, h1, SSet.comp_const, SSet.comp_const]),
            fatJoin.inr_desc _ _ _ _ _⟩
      invFun := fun f =>
        let φ := (fatOvercategoryHomEquiv p T f).val
        let hφ := (fatOvercategoryHomEquiv p T f).property
        let u : (Δ[1] : SSet.{u}) ⊗ T ⟶ C := unswapT ≫ fatJoinCylinder T Δ[0] ≫ φ
        pullback.lift (MonoidalClosed.curry u) (stdSimplex.isTerminalObj₀.from T) (by
          rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
          have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 T ≫ unswapT =
              CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp [unswapT, SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp [unswapT, SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
          rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₁,
            ι₁_fatJoinCylinder, Category.assoc, hφ, SSet.comp_const, SSet.comp_const, SSet.comp_const])
      left_inv := fun g => by
        apply pullback.hom_ext
        · dsimp only
          rw [pullback.lift_fst]
          refine (congrArg MonoidalClosed.curry ?_).trans
            (MonoidalClosed.curry_uncurry (g ≫ pullback.fst _ _))
          rw [Equiv.apply_symm_apply, fatJoin.cylinder_desc, ← Category.assoc, hswap2,
            Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      right_inv := fun f => by
        apply (fatOvercategoryHomEquiv p T).injective
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        apply fatJoin.hom_ext
        · rw [fatJoin.inl_desc, pullback.lift_fst, MonoidalClosed.uncurry_curry, ← Category.assoc]
          have h0 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 T ≫ unswapT =
              CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp [unswapT, SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp [unswapT, SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
          rw [h0, Category.assoc, ← Category.assoc SSet.ι₀, ι₀_fatJoinCylinder]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · rw [fatJoin.cylinder_desc, pullback.lift_fst, MonoidalClosed.uncurry_curry,
            ← Category.assoc, hswap1, Category.id_comp]
        · rw [fatJoin.inr_desc]
          exact (fatOvercategoryHomEquiv p T f).property.symm }

private theorem leftCylinderEndpoint_natural_local (i : Fin 2) {U T : SSet.{u}} (k : U ⟶ T) :
    k ≫ LeanFormalizations.Quasicategories.leftCylinderEndpoint i T =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint i U ≫ ((Δ[1] : SSet.{u}) ◁ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
  · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]

/-- Strict isomorphism between the target fiber `Fun(Δ¹, C) ×_{Fun({1}, C)} {d}` and the fat
overcategory `C^{/d}` (HTT Remark 5.5.6.12). -/
def arrowTargetFiberIsoFatOvercategory {C : SSet.{u}} (d : C _⦋0⦌) :
    pullback (LeanFormalizations.Quasicategories.arrowEndpoint C 1)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ≅
      fatOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) := by
  let A := pullback (LeanFormalizations.Quasicategories.arrowEndpoint C 1)
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  let B := fatOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have hnat : ∀ {U T : SSet.{u}} (k : U ⟶ T) (g : T ⟶ A),
      arrowTargetFiberToFatHomEquiv d U (k ≫ g) =
        k ≫ arrowTargetFiberToFatHomEquiv d T g := by
    intro U T k g
    apply (fatOvercategoryHomEquiv (SSet.const d) U).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality]
    dsimp only [arrowTargetFiberToFatHomEquiv, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, fatJoin.inl_map_assoc, fatJoin.inl_desc, Category.assoc,
        MonoidalClosed.uncurry_natural_left, ← Category.assoc,
        ← leftCylinderEndpoint_natural_local, Category.assoc]
    · rw [fatJoin.cylinder_desc, fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, Category.assoc,
        MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ MonoidalClosed.uncurry (g ≫ pullback.fst _ _)) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [fatJoin.inr_desc, fatJoin.inr_map_assoc, fatJoin.inr_desc, Category.id_comp]
  let hom := arrowTargetFiberToFatHomEquiv d A (𝟙 A)
  let inv := (arrowTargetFiberToFatHomEquiv d B).symm (𝟙 B)
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (arrowTargetFiberToFatHomEquiv d A).injective
    rw [hnat, show arrowTargetFiberToFatHomEquiv d B inv = 𝟙 B from
      (arrowTargetFiberToFatHomEquiv d B).apply_symm_apply (𝟙 B), Category.comp_id]
  · rw [← hnat, Category.comp_id]
    exact (arrowTargetFiberToFatHomEquiv d B).apply_symm_apply (𝟙 B)

/-- Under the isomorphism `Fun(Δ¹, C)_{d} ≅ C^{/d}` and the categorical equivalence
`C_{/d} ⟶ C^{/d}`, the vertex `overcategoryVertex f` corresponds to `strictFiberVertex` of `f`. -/
private theorem fatOvercategoryComparison_overcategoryVertex
    {C : SSet.{u}} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {d : C _⦋0⦌} (hv : (LeanFormalizations.Quasicategories.arrowEndpoint C 1).app (op ⦋0⦌) v = d) :
    (fatOvercategoryComparison (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (overcategoryVertex (SSet.Edge.mk (arrowVertexEdge v).edge (arrowVertexEdge v).src_eq
        ((arrowVertexEdge v).tgt_eq.trans hv))) =
    (arrowTargetFiberIsoFatOvercategory d).hom.app (op ⦋0⦌)
      (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv) := by
  let f : SSet.Edge ((LeanFormalizations.Quasicategories.arrowEndpoint C 0).app (op ⦋0⦌) v) d :=
    SSet.Edge.mk (arrowVertexEdge v).edge (arrowVertexEdge v).src_eq ((arrowVertexEdge v).tgt_eq.trans hv)
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  apply SSet.yonedaEquiv.symm.injective
  apply (fatOvercategoryHomEquiv p Δ[0]).injective
  apply Subtype.ext
  have hLHS : SSet.yonedaEquiv.symm
      ((fatOvercategoryComparison p).app (op ⦋0⦌) (overcategoryVertex f)) =
      SSet.yonedaEquiv.symm (overcategoryVertex f) ≫ fatOvercategoryComparison p := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hRHS : SSet.yonedaEquiv.symm
      ((arrowTargetFiberIsoFatOvercategory d).hom.app (op ⦋0⦌)
        (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv)) =
      SSet.yonedaEquiv.symm (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv) ≫
        (arrowTargetFiberIsoFatOvercategory d).hom := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hLHS, hRHS, fatOvercategoryHomEquiv_comparison]
  -- Simplify RHS using `arrowTargetFiberToFatHomEquiv`.
  have hRHS2 : SSet.yonedaEquiv.symm
      (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv) ≫
      (arrowTargetFiberIsoFatOvercategory d).hom =
      arrowTargetFiberToFatHomEquiv d Δ[0]
        (SSet.yonedaEquiv.symm
          (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv)) := by
    let g := SSet.yonedaEquiv.symm
      (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv)
    apply (fatOvercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality]
    dsimp only [arrowTargetFiberIsoFatOvercategory, arrowTargetFiberToFatHomEquiv, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, fatJoin.inl_desc, Category.id_comp,
        MonoidalClosed.uncurry_natural_left, ← Category.assoc,
        leftCylinderEndpoint_natural_local, Category.assoc]
    · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, fatJoin.cylinder_desc, Category.id_comp,
        MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ MonoidalClosed.uncurry (pullback.fst _ _)) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc, fatJoin.inr_desc, Category.id_comp]
  rw [hRHS2]
  dsimp only [arrowTargetFiberToFatHomEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]
  let j0 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  have hov : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm (overcategoryVertex f))).val =
      j0 ≫ SSet.yonedaEquiv.symm f.edge := by
    have h1 := simplicialOvercategoryIsoShared_homEquiv p (SSet.yonedaEquiv.symm (overcategoryVertex f))
    have h2 : SSet.yonedaEquiv.symm (overcategoryVertex f) ≫ (simplicialOvercategoryIsoShared p).hom =
        SSet.yonedaEquiv.symm (sharedOvercategoryVertex f) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change ((simplicialOvercategoryIsoShared p).inv ≫
        (simplicialOvercategoryIsoShared p).hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
      rw [(simplicialOvercategoryIsoShared p).inv_hom_id]; rfl
    have h1' : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm (overcategoryVertex f))).val =
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
          Δ[0] (Under.mk p)).symm (SSet.yonedaEquiv.symm (sharedOvercategoryVertex f))).right := by
      have h3 := congrArg (fun z => (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
          Δ[0] (Under.mk p)).symm z).right) h2
      exact h1.symm.trans h3
    exact h1'.trans ((simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right p ⦋0⦌ _).trans
      (sharedOvercategoryVertex_simplexEquiv_val f))
  have hfst : SSet.yonedaEquiv.symm
      (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv) ≫
      pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint C 1) p =
      SSet.yonedaEquiv.symm v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, strictFiberVertex_fst]
  have hf_edge : SSet.yonedaEquiv.symm f.edge =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  rw [hov]
  have hunc : MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm
          (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) v hv) ≫
        pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint C 1) p) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v) := congrArg MonoidalClosed.uncurry hfst
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_desc, fatJoinInl_comparison_assoc, hf_edge, hunc]
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ j0 =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0
    rw [← Category.assoc, ← Category.assoc, hInl]
    refine congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      simp only [LeanFormalizations.Quasicategories.leftCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [fatJoin.cylinder_desc, fatJoinCylinder_comparison_assoc, hf_edge, hunc,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.lift_fst]
      have hCyl := fatJoinCylinderComparison_comp_projection (Δ[0] : SSet.{u}) Δ[0]
      have hid0 : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0] at hCyl
      have hmap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u}))
      rw [hmap] at hCyl
      change fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] ≫ 𝟙 _ ≫ j0 = _ at hCyl
      rw [Category.id_comp] at hCyl
      exact hCyl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [fatJoin.inr_desc, fatJoinInr_comparison_assoc, hf_edge]
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ j0 =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0
    rw [← Category.assoc, ← Category.assoc, hInr]
    have h1 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Δ[1]) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)) = _
        rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, ← LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      MonoidalClosed.curry_uncurry]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact hv

/-- An arrow of `C` is `k`-truncated exactly when it is a `k`-truncated object of the strict
fiber of target evaluation `Fun(Δ¹, C) ⟶ C` over its target (HTT Remark 5.5.6.12). -/
theorem isTruncatedMorphism_arrowVertexEdge_iff {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsTruncatedMorphism k (arrowVertexEdge w) ↔
      IsTruncatedObject k
        (strictFiberVertex (LeanFormalizations.Quasicategories.arrowEndpoint C 1) w rfl) := by
  let p := LeanFormalizations.Quasicategories.arrowEndpoint C 1
  let dw := p.app (op ⦋0⦌) w
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory k (arrowVertexEdge w)]
  have : (simplicialOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (fatOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : (pullback p (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory dw)
  let cmp := fatOvercategoryComparison (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)
  have hcmpEq : SSet.categoricalEquivalences cmp :=
    categoricalEquivalences_fatOvercategoryComparison _
  have hIsoEq : SSet.categoricalEquivalences (arrowTargetFiberIsoFatOvercategory dw).hom :=
    SSet.categoricalEquivalences.of_isIso _
  have hA := isTruncatedObject_iff_of_categoricalEquivalence (k := k) hcmpEq
    (overcategoryVertex (arrowVertexEdge w))
  have hB := isTruncatedObject_iff_of_categoricalEquivalence (k := k) hIsoEq
    (strictFiberVertex p w rfl)
  have hVtx := fatOvercategoryComparison_overcategoryVertex (v := w) (d := dw) rfl
  have hEqEdge : SSet.Edge.mk (arrowVertexEdge w).edge (arrowVertexEdge w).src_eq
      ((arrowVertexEdge w).tgt_eq.trans rfl) = arrowVertexEdge w := SSet.Edge.ext rfl
  rw [hEqEdge] at hVtx
  rw [hVtx] at hA
  exact hA.symm.trans hB

/-- **HTT Remark 5.5.6.12.** Pullbacks of `k`-truncated morphisms are `k`-truncated: if
`F : Δ[1] ⟶ (ihom Δ[1]).obj C` represents a pullback square (`IsLimitDiagram (arrowCoherentSquare F)`)
whose target arrow is `k`-truncated, then its source arrow is also `k`-truncated. -/
theorem IsLimitDiagram.isTruncatedMorphism_of_pullback
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hlim : IsLimitDiagram (arrowCoherentSquare F))
    (hf : IsTruncatedMorphism k
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    IsTruncatedMorphism k
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  let p := LeanFormalizations.Quasicategories.arrowEndpoint C 1
  have hpCocart : IsCocartesianFibration p := isCocartesianFibration_arrowEndpoint_one C
  have hFCart : IsCartesianEdge p F := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hlim
  -- Base-change `p : Fun(Δ¹, C) ⟶ C` along `b := F ≫ p : Δ[1] ⟶ C`.
  let b : (Δ[1] : SSet.{u}) ⟶ C := F ≫ p
  let M : SSet.{u} := pullback p b
  let q : M ⟶ (Δ[1] : SSet.{u}) := pullback.snd p b
  have hpb : IsPullback (pullback.fst p b) q p b := IsPullback.of_hasPullback p b
  have hqCocart : IsCocartesianFibration q :=
    isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback hpb) hpCocart
  let Flift : (Δ[1] : SSet.{u}) ⟶ M := pullback.lift F (𝟙 Δ[1]) (Category.id_comp b).symm
  have hFlift_q : Flift ≫ q = 𝟙 Δ[1] := pullback.lift_snd _ _ _
  have hFlift_fst : Flift ≫ pullback.fst p b = F := pullback.lift_fst _ _ _
  have hFliftCart : IsCartesianEdge q Flift :=
    isCartesianEdge_of_isPullback hpb Flift (by rwa [hFlift_fst])
  have h0 : (Flift ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [hFlift_q]; rfl
  have h1 : (Flift ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1 := by
    rw [hFlift_q]; rfl
  -- Identify the fibers `M_i = pullback q (const i)` with `pullback p (const (b(i)))`.
  let v₀ := F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let v₁ := F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let d₀ := p.app (op ⦋0⦌) v₀
  let d₁ := p.app (op ⦋0⦌) v₁
  have hfiberPb : ∀ (i : Fin 2),
      IsPullback
        (pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          pullback.fst p b)
        (pullback.snd q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
        p (SSet.const (p.app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :
          (Δ[0] : SSet.{u}) ⟶ C) := by
    intro i
    have hbi : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ b =
        SSet.const (p.app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
      SSet.const_comp _ b
    rw [← hbi]
    exact (IsPullback.of_hasPullback q
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).paste_horiz hpb
  let hfiberIso : ∀ (i : Fin 2),
      (pullback q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≅
        pullback p (SSet.const (p.app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :
          (Δ[0] : SSet.{u}) ⟶ C) :=
    fun i => (hfiberPb i).isoPullback
  -- Show `(hfiberIso i).hom` carries `strictFiberVertex q (Flift i)` to `strictFiberVertex p (F i)`.
  have hfiberVtx : ∀ (i : Fin 2)
      (hi : (Flift ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm i),
      (hfiberIso i).hom.app (op ⦋0⦌)
        (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hi) =
      strictFiberVertex p (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) rfl := by
    intro i hi
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, strictFiberVertex_fst]
      have h1 : SSet.yonedaEquiv.symm
          ((hfiberIso i).hom.app (op ⦋0⦌)
            (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hi)) =
          SSet.yonedaEquiv.symm
            (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hi) ≫
            (hfiberIso i).hom := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h2 : (hfiberIso i).hom ≫ pullback.fst p (SSet.const (p.app (op ⦋0⦌)
          (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) =
          pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p b :=
        (hfiberPb i).isoPullback_hom_fst
      have h3 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          ((hfiberIso i).hom.app (op ⦋0⦌)
            (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hi)) ≫
          pullback.fst p (SSet.const (p.app (op ⦋0⦌)
            (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))))) =
          (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
        rw [h1, Category.assoc, h2, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, strictFiberVertex_fst]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hFlift_fst (op ⦋0⦌)) _
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h3
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (fatOvercategory (SSet.const d₀ : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : (fatOvercategory (SSet.const d₁ : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : (pullback p (SSet.const d₀ : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory d₀)
  have : (pullback p (SSet.const d₁ : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory d₁)
  have : (pullback q (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).Quasicategory :=
    quasicategory_of_iso (hfiberIso 0)
  have : (pullback q (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).Quasicategory :=
    quasicategory_of_iso (hfiberIso 1)
  have hd1_p : IsTruncatedObject k (strictFiberVertex p v₁ rfl) :=
    (isTruncatedMorphism_arrowVertexEdge_iff k v₁).1 hf
  have hd1_q : IsTruncatedObject k
      (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h1) := by
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
      (SSet.categoricalEquivalences.of_isIso (hfiberIso 1).hom)
      (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h1)
    rw [hfiberVtx 1 h1] at h
    exact h.1 hd1_p
  have hd0_q : IsTruncatedObject k
      (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0) :=
    hqCocart.isTruncatedObject_in_sourceFiber_of_cartesianEdge hFliftCart h0 h1 hd1_q
  have hd0_p : IsTruncatedObject k (strictFiberVertex p v₀ rfl) := by
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
      (SSet.categoricalEquivalences.of_isIso (hfiberIso 0).hom)
      (strictFiberVertex q (Flift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0)
    rw [hfiberVtx 0 h0] at h
    exact h.2 hd0_q
  exact (isTruncatedMorphism_arrowVertexEdge_iff k v₀).2 hd0_p

/-! ### Section 5: `k`-truncated maps in the ∞-category of spaces (Remark 5.5.6.9) -/

private def homotopyRefl {A B : SSet.{u}} (f : A ⟶ B) : SSet.Homotopy f f :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (fst A (Δ[1] : SSet.{u}) ≫ f)
    (by rw [SSet.ι₀_fst_assoc])
    (by rw [SSet.ι₁_fst_assoc])

private theorem hasSimplicialHomotopyInverse_ihom (A : SSet.{u}) {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((ihom A).map f) := by
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ := hf
  refine ⟨(ihom A).map g, ⟨?_⟩, ⟨?_⟩⟩
  · have h := simplicialHomotopyPostcompose A Hfg
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  · have h := simplicialHomotopyPostcompose A Hgf
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h

/-- The morphism in the ∞-category of spaces `spaces.{u}` corresponding to a map `f : X ⟶ Y`
between Kan complexes, defined via the canonical comparison from the lifted internal hom
to the right mapping space. -/
@[expose] def spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) :=
  LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
    (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))
    ((spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y) ≫
        (rightMappingSpaceIso (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))).hom).app
      (op ⦋0⦌)
      (ULift.up (SSet.yonedaEquiv
        (MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f) :
          (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y))))

private theorem comp_point_eq_ihom_map {A X Y : SSet.{u}} (f : X ⟶ Y) :
    lift (𝟙 ((ihom A).obj X))
        (stdSimplex.isTerminalObj₀.from ((ihom A).obj X) ≫
          MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f)) ≫
      MonoidalClosed.comp A X Y = (ihom A).map f := by
  let g : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y := MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f)
  let h : (ihom A).obj X ⟶ (ihom A).obj X ⊗ (ihom X).obj Y :=
    lift (𝟙 ((ihom A).obj X)) (stdSimplex.isTerminalObj₀.from ((ihom A).obj X) ≫ g)
  change h ≫ MonoidalClosed.comp A X Y = (ihom A).map f
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq]
  have h1 : (A ◁ h) ≫ (α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
      ((ihom.ev A).app X ▷ (ihom X).obj Y) =
      lift ((ihom.ev A).app X) (stdSimplex.isTerminalObj₀.from _ ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst]
      have hα : (α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
          fst (A ⊗ (ihom A).obj X) ((ihom X).obj Y) =
          A ◁ fst ((ihom A).obj X) ((ihom X).obj Y) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      change (A ◁ h) ≫ ((α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
          fst (A ⊗ (ihom A).obj X) ((ihom X).obj Y)) ≫ (ihom.ev A).app X = _
      rw [hα, ← whiskerLeft_comp_assoc]
      change (A ◁ (h ≫ fst ((ihom A).obj X) ((ihom X).obj Y))) ≫ (ihom.ev A).app X = _
      have hf : h ≫ fst ((ihom A).obj X) ((ihom X).obj Y) = 𝟙 _ :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [hf, whiskerLeft_id, Category.id_comp]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
      have hα : (α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
          snd (A ⊗ (ihom A).obj X) ((ihom X).obj Y) =
          snd A _ ≫ snd ((ihom A).obj X) ((ihom X).obj Y) := by simp
      change (A ◁ h) ≫ (α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
          snd (A ⊗ (ihom A).obj X) ((ihom X).obj Y) = _
      rw [hα, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      change snd A ((ihom A).obj X) ≫ h ≫ snd ((ihom A).obj X) ((ihom X).obj Y) = _
      have hs : h ≫ snd ((ihom A).obj X) ((ihom X).obj Y) =
          stdSimplex.isTerminalObj₀.from ((ihom A).obj X) ≫ g :=
        CartesianMonoidalCategory.lift_snd _ _
      rw [hs, ← Category.assoc]
      congr 1
  have h2 : lift ((ihom.ev A).app X) (stdSimplex.isTerminalObj₀.from _ ≫ g) =
      lift ((ihom.ev A).app X) (stdSimplex.isTerminalObj₀.from _) ≫ (X ◁ g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    (A ◁ h) ≫ ((α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
        ((ihom.ev A).app X ▷ (ihom X).obj Y) ≫ (ihom.ev X).app Y)
      = ((A ◁ h) ≫ (α_ A ((ihom A).obj X) ((ihom X).obj Y)).inv ≫
          ((ihom.ev A).app X ▷ (ihom X).obj Y)) ≫ (ihom.ev X).app Y := by
        simp only [Category.assoc]
    _ = lift ((ihom.ev A).app X) (stdSimplex.isTerminalObj₀.from _) ≫
          (X ◁ g) ≫ (ihom.ev X).app Y := by rw [h1, h2, Category.assoc]
    _ = (ihom.ev A).app X ≫ f := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst]
    _ = MonoidalClosed.uncurry ((ihom A).map f) := by
        rw [MonoidalClosed.uncurry_eq]
        exact ((ihom.ev A).naturality f).symm

private def prismToEdgeOrdinalFun (n : ℕ) : Fin (n + 1) × Fin 3 →o Fin (n + 1 + 1 + 1) where
  toFun p :=
    if p.2 = 0 then ⟨p.1.val, by omega⟩
    else if p.2 = 1 then ⟨n + 1, by omega⟩
    else ⟨n + 2, by omega⟩
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    change (if b₁ = 0 then (⟨a₁.val, _⟩ : Fin (n + 1 + 1 + 1))
        else if b₁ = 1 then ⟨n + 1, _⟩ else ⟨n + 2, _⟩).val ≤
      (if b₂ = 0 then (⟨a₂.val, _⟩ : Fin (n + 1 + 1 + 1))
        else if b₂ = 1 then ⟨n + 1, _⟩ else ⟨n + 2, _⟩).val
    have ha' : a₁.val ≤ a₂.val := ha
    have hb' : b₁.val ≤ b₂.val := hb
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all; omega

private def prismToEdgeOrdinal (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⊗ Δ[2]) ⟶ Δ[n + 1 + 1] where
  app _ := ↾fun z ↦ stdSimplex.objMk
    ((prismToEdgeOrdinalFun n).comp
      ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

private def prismToEdgeJoinStd (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⊗ Δ[2]) ⟶
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) Δ[1] :=
  prismToEdgeOrdinal n ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).inv

private theorem stdSimplex_hom_ext_of_vertices {B : SSet.{u}} {m : ℕ}
    {f g : B ⟶ Δ[m]} (h : ∀ a : B _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply stdSimplex.ext
  intro i
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  have h' := (NatTrans.naturality_apply f v a).symm.trans
    ((h (B.map v a)).trans (NatTrans.naturality_apply g v a))
  exact congrArg (fun z : (Δ[m] : SSet.{u}) _⦋0⦌ ↦ z 0) h'

private theorem stdSimplex_cylinder_hom_ext {B : SSet.{u}} {m : ℕ}
    {f g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[m]}
    (h0 : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h1 : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  apply stdSimplex_hom_ext_of_vertices
  rintro ⟨a, t⟩
  have hcase : t 0 = 0 ∨ t 0 = 1 := by generalize hb : t 0 = b; fin_cases b <;> simp
  rcases hcase with ht | ht
  · have hv : (SSet.ι₀ : B ⟶ B ⊗ Δ[1]).app (op ⦋0⦌) a = (a, t) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.ext; intro r; fin_cases r; exact ht.symm
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) a
  · have hv : (SSet.ι₁ : B ⟶ B ⊗ Δ[1]).app (op ⦋0⦌) a = (a, t) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.ext; intro r; fin_cases r; exact ht.symm
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) a

private theorem prismToEdgeJoinStd_naturality {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    ((stdSimplex.map k) ▷ (Δ[2] : SSet.{u})) ≫ prismToEdgeJoinStd n =
      prismToEdgeJoinStd m ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map k ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hid : 𝟙 (Δ[1] : SSet.{u}) = stdSimplex.map (𝟙 ⦋1⦌) := (stdSimplex.map_id ⦋1⦌).symm
  rw [hid, LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality,
    Iso.inv_hom_id_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a, τ⟩
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  have hcase : τ i = 0 ∨ τ i = 1 ∨ τ i = 2 := by
    generalize hb : τ i = b; fin_cases b <;> simp
  rcases hcase with h0 | h1 | h2
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h0]
    have hInl : prismToEdgeOrdinalFun m (a i, 0) =
        (AugmentedSimplexCategory.inl' ⦋m⦌ ⦋1⦌).toOrderHom (a i) := by
      apply Fin.ext
      change (a i).val = _
      simp [AugmentedSimplexCategory.inl'_eval]
    rw [hInl]
    have hcomp : AugmentedSimplexCategory.inl' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        k ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌ := by
      ext j : 3
      simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inl'_eval]
    have hpt := congrArg (fun f : ⦋m⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom (a i)).val) hcomp
    change (k.toOrderHom (a i)).val = _
    simpa [AugmentedSimplexCategory.inl'_eval] using hpt.symm
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h1]
    have hInr : prismToEdgeOrdinalFun m (a i, 1) =
        (AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌).toOrderHom 0 := by
      apply Fin.ext
      change m + 1 = _
      simp [AugmentedSimplexCategory.inr'_eval]
    rw [hInr]
    have hcomp : AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌ := by
      ext j : 3
      simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inr'_eval]
    have hpt := congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom 0).val) hcomp
    change n + 1 = _
    simpa [AugmentedSimplexCategory.inr'_eval] using hpt.symm
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h2]
    have hInr : prismToEdgeOrdinalFun m (a i, 2) =
        (AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌).toOrderHom 1 := by
      apply Fin.ext
      change m + 2 = _
      simp [AugmentedSimplexCategory.inr'_eval]
    rw [hInr]
    have hcomp : AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌ := by
      ext j : 3
      simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inr'_eval]
    have hpt := congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom 1).val) hcomp
    change n + 2 = _
    simpa [AugmentedSimplexCategory.inr'_eval] using hpt.symm

private theorem prismToEdgeJoinStd_face2 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ prismToEdgeJoinStd n =
      (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply stdSimplex_cylinder_hom_ext
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₀ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[n] from
        LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).1,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (a i).val = ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom (a i)).val
    simp [AugmentedSimplexCategory.inl'_eval]
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₁ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[n] from
        LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).2,
      Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 1 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 0).val
    simp [AugmentedSimplexCategory.inr'_eval]

private theorem prismToEdgeJoinStd_face1 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ prismToEdgeJoinStd n =
      (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply stdSimplex_cylinder_hom_ext
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₀ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[n] from
        LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).1,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (a i).val = ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom (a i)).val
    simp [AugmentedSimplexCategory.inl'_eval]
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₁ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[n] from
        LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).2,
      Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 2 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 1).val
    simp [AugmentedSimplexCategory.inr'_eval]

private theorem prismToEdgeJoinStd_face0 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n =
      snd (Δ[n] : SSet.{u}) Δ[1] ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[1] := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply stdSimplex_cylinder_hom_ext
  · apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 1 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 0).val
    simp [AugmentedSimplexCategory.inr'_eval]
  · apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 2 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 1).val
    simp [AugmentedSimplexCategory.inr'_eval]

private def prismToEdgeJoin (B : SSet.{u}) :
    B ⊗ (Δ[2] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin B Δ[1] where
  app d := ↾fun z ↦
    (prismToEdgeJoinStd d.unop.len ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm z.1 ×ₘ 𝟙 (Δ[1] : SSet.{u}))).app d
      (SSet.yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{u})), z.2)
  naturality d e k := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    apply ConcreteCategory.hom_ext
    rintro ⟨a, τ⟩
    have hy : SSet.yonedaEquiv.symm (B.map k a) = stdSimplex.map k.unop ≫ SSet.yonedaEquiv.symm a :=
      (SSet.yonedaEquiv_symm_naturality_left k.unop a).symm
    have hmap : prismToEdgeJoinStd m ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (B.map k a) ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
        ((stdSimplex.map k.unop) ▷ (Δ[2] : SSet.{u})) ≫ prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
      rw [hy]
      have hm : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.map k.unop ≫ SSet.yonedaEquiv.symm a) ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.map k.unop ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
        rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
      rw [hm, ← Category.assoc, ← prismToEdgeJoinStd_naturality k.unop, Category.assoc]
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋m⦌))
      ((SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})), (Δ[2] : SSet.{u}).map k τ) :
        ((Δ[m] : SSet.{u}) ⊗ Δ[2]) _⦋m⦌)
    refine hpt.trans ?_
    have hnat := NatTrans.naturality_apply
      (prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u}))) k
      ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), τ) : ((Δ[n] : SSet.{u}) ⊗ Δ[2]) _⦋n⦌)
    refine Eq.trans ?_ hnat
    have harg : ((stdSimplex.map k.unop ▷ (Δ[2] : SSet.{u})).app (op ⦋m⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})), (Δ[2] : SSet.{u}).map k τ) :
        ((Δ[n] : SSet.{u}) ⊗ Δ[2]) _⦋m⦌) =
        ((Δ[n] : SSet.{u}) ⊗ Δ[2]).map k (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), τ) := by
      apply Prod.ext
      · change (stdSimplex.map k.unop).app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) =
          (Δ[n] : SSet.{u}).map k (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, ← Category.comp_id (stdSimplex.map k.unop)]
        exact (SSet.yonedaEquiv_naturality k.unop (𝟙 (Δ[n] : SSet.{u}))).symm
      · rfl
    exact congrArg
      ((prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u}))).app (op ⦋m⦌)) harg

private theorem cylinderFamilyPrism_const_rightMapping {B S : SSet.{u}} {x y : S _⦋0⦌}
    (v : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌) :
    cylinderFamilyPrism
      (SSet.const v ≫ rightMappingSpaceToCylinderFiber x y :
        B ⟶ cylinderMappingFiber x y) =
      snd B Δ[1] ≫
        SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
  have hc : (SSet.const v : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) =
      stdSimplex.isTerminalObj₀.from B ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hc, Category.assoc, cylinderFamilyPrism_precomp]
  have h0 : cylinderFamilyPrism (SSet.yonedaEquiv.symm v ≫ rightMappingSpaceToCylinderFiber x y) =
      snd (Δ[0] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
    rw [cylinderFamilyPrism, LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation]
    have hcomp := LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_zero_comp_std.{u}
    have hcyl : LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin.{u} 0 =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomp]
    rw [hcyl, Category.assoc, ← Category.assoc (β_ (Δ[0] : SSet.{u}) Δ[1]).hom]
    have hβ : (β_ (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ fst Δ[1] Δ[0] = snd Δ[0] Δ[1] := by
      simp
    rw [hβ]
    have hv : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y
          (SSet.yonedaEquiv.symm v)).val =
        SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hv]
  rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem spacesEdge_enrichedTriangle (A X Y : KanCat.{u}) (f : X.obj ⟶ Y.obj) :
    Nonempty (CylinderFamilyTriangle
      (pointedRightCylinder A X)
      (stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X.obj)) ≫
        (SSet.const (ULift.up (SSet.yonedaEquiv
          (MonoidalClosed.curry (fst X.obj (Δ[0] : SSet.{u}) ≫ f) :
            (Δ[0] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj))) :
          (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)) ≫
        pointedRightCylinder X Y)
      ((SSet.uliftFunctor.{u + 1, u}).map ((ihom A.obj).map f) ≫ pointedRightCylinder A Y)) := by
  let liftSSet := SSet.uliftFunctor.{u + 1, u}
  let liftedKan := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let nerveCmp := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let B := liftSSet.obj ((ihom A.obj).obj X.obj)
  let f0Map : (Δ[0] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
    MonoidalClosed.curry (fst X.obj (Δ[0] : SSet.{u}) ≫ f)
  let f0 : ((ihom X.obj).obj Y.obj) _⦋0⦌ := SSet.yonedaEquiv f0Map
  let fPt : (Δ[0] : SSet.{u + 1}) ⟶ liftSSet.obj ((ihom X.obj).obj Y.obj) := SSet.const (ULift.up f0)
  have hfPt : fPt = (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      liftSSet.map f0Map := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    change ULift.up (((ihom X.obj).obj Y.obj).map (SimplexCategory.const d.unop ⦋0⦌ 0).op f0) =
      ULift.up (f0Map.app d (SSet.stdSimplex.objMk (OrderHom.const _ 0)))
    have hnat := NatTrans.naturality_apply f0Map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    change f0Map.app d ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
      ((ihom X.obj).obj Y.obj).map (SimplexCategory.const d.unop ⦋0⦌ 0).op f0 at hnat
    exact congrArg ULift.up hnat.symm
  have hcompLift :
      lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ (𝟙 B ⊗ₘ fPt) ≫
        @eComp SSet.{u + 1} _ _ liftedKan _ A X Y =
      liftSSet.map ((ihom A.obj).map f) := by
    have heComp : @eComp SSet.{u + 1} _ _ liftedKan _ A X Y =
        Functor.LaxMonoidal.μ liftSSet ((ihom A.obj).obj X.obj) ((ihom X.obj).obj Y.obj) ≫
          liftSSet.map (MonoidalClosed.comp A.obj X.obj Y.obj) := by
      with_unfolding_all rfl
    let l := lift (𝟙 ((ihom A.obj).obj X.obj))
      (stdSimplex.isTerminalObj₀.from ((ihom A.obj).obj X.obj) ≫ f0Map)
    have hμ : (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ (𝟙 B ⊗ₘ fPt)) ≫
        Functor.LaxMonoidal.μ liftSSet ((ihom A.obj).obj X.obj) ((ihom X.obj).obj Y.obj) =
        liftSSet.map l := by
      let c := CartesianMonoidalCategory.prodComparisonIso liftSSet
        ((ihom A.obj).obj X.obj) ((ihom X.obj).obj Y.obj)
      apply (cancel_mono c.hom).1
      rw [Category.assoc, show Functor.LaxMonoidal.μ liftSSet _ _ = c.inv from
        Functor.Monoidal.μ_of_cartesianMonoidalCategory _ _ _, c.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc (liftSSet.map l),
          show c.hom ≫ fst _ _ = _ from CartesianMonoidalCategory.prodComparison_fst _ _ _,
          Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
          CartesianMonoidalCategory.lift_fst, ← CategoryTheory.Functor.map_comp,
          show l ≫ fst _ _ = 𝟙 _ from CartesianMonoidalCategory.lift_fst _ _,
          CategoryTheory.Functor.map_id]
      · let e0 := LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋0⦌
        have hterm : stdSimplex.isTerminalObj₀.from B =
            liftSSet.map (stdSimplex.isTerminalObj₀.from ((ihom A.obj).obj X.obj)) ≫ e0.hom :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [Category.assoc (liftSSet.map l),
          show c.hom ≫ snd _ _ = _ from CartesianMonoidalCategory.prodComparison_snd _ _ _,
          Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, hterm, Category.assoc, hfPt,
          Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp,
          show l ≫ snd _ _ = stdSimplex.isTerminalObj₀.from ((ihom A.obj).obj X.obj) ≫ f0Map from
            CartesianMonoidalCategory.lift_snd _ _]
    calc
      lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ (𝟙 B ⊗ₘ fPt) ≫
          @eComp SSet.{u + 1} _ _ liftedKan _ A X Y
        = ((lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ (𝟙 B ⊗ₘ fPt)) ≫
            Functor.LaxMonoidal.μ liftSSet ((ihom A.obj).obj X.obj) ((ihom X.obj).obj Y.obj)) ≫
            liftSSet.map (MonoidalClosed.comp A.obj X.obj Y.obj) := by
          rw [heComp]; simp only [Category.assoc]
      _ = liftSSet.map (l ≫ MonoidalClosed.comp A.obj X.obj Y.obj) := by
          rw [hμ, CategoryTheory.Functor.map_comp]
      _ = liftSSet.map ((ihom A.obj).map f) := by
          rw [comp_point_eq_ihom_map f]
  let P₁ := coherentCompositionPrism (C := liftedKan) (a := A) (b := X) (c := Y) (𝟙 B) fPt
  let α : B ⟶ B ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  refine ⟨{
    triangle := (α ▷ (Δ[2] : SSet.{u + 1})) ≫ P₁ ≫ nerveCmp.hom
    edge₀₁ := by
      have h1 : (B ◁ stdSimplex.δ (2 : Fin 3)) ≫ (α ▷ (Δ[2] : SSet.{u + 1})) ≫ P₁ ≫ nerveCmp.hom =
          (α ▷ (Δ[1] : SSet.{u + 1})) ≫ (((B ⊗ Δ[0]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P₁) ≫ nerveCmp.hom := by
        rw [← Category.assoc, whisker_exchange, Category.assoc, Category.assoc]
      rw [h1, coherentCompositionPrism_first, Category.comp_id, Category.assoc,
        ← comp_whiskerRight_assoc,
        show α ≫ fst B (Δ[0] : SSet.{u + 1}) = 𝟙 B from CartesianMonoidalCategory.lift_fst _ _,
        id_whiskerRight, Category.id_comp, ← spacesRightCylinder_eq]
    edge₁₂ := by
      have h1 : (B ◁ stdSimplex.δ (0 : Fin 3)) ≫ (α ▷ (Δ[2] : SSet.{u + 1})) ≫ P₁ ≫ nerveCmp.hom =
          (α ▷ (Δ[1] : SSet.{u + 1})) ≫ (((B ⊗ Δ[0]) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P₁) ≫ nerveCmp.hom := by
        rw [← Category.assoc, whisker_exchange, Category.assoc, Category.assoc]
      rw [h1, coherentCompositionPrism_second, Category.assoc, ← comp_whiskerRight_assoc,
        show α ≫ snd B (Δ[0] : SSet.{u + 1}) ≫ fPt =
          stdSimplex.isTerminalObj₀.from B ≫ fPt from by
            rw [← Category.assoc, CartesianMonoidalCategory.lift_snd],
        ← spacesRightCylinder_eq, ← cylinderFamilyPrism_precomp, Category.assoc]
    edge₀₂ := by
      have h1 : (B ◁ stdSimplex.δ (1 : Fin 3)) ≫ (α ▷ (Δ[2] : SSet.{u + 1})) ≫ P₁ ≫ nerveCmp.hom =
          (α ▷ (Δ[1] : SSet.{u + 1})) ≫ (((B ⊗ Δ[0]) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P₁) ≫ nerveCmp.hom := by
        rw [← Category.assoc, whisker_exchange, Category.assoc, Category.assoc]
      rw [h1, coherentCompositionPrism_long, Category.assoc, ← comp_whiskerRight_assoc,
        ← Category.assoc α, Category.assoc α, hcompLift, ← spacesRightCylinder_eq,
        ← cylinderFamilyPrism_precomp] }⟩

private theorem rlp_coneFiberRestrictTo_source {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) {y z : C _⦋0⦌} (e : SSet.Edge y z) :
    (monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
        (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)) x) := by
  let p : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ p = SSet.const y :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  have hHorn : SSet.horn.{u} 1 0 = stdSimplex.face ({1}ᶜ : Finset (Fin 2)) := by
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      refine iSup_le fun j ↦ ?_
      have hj : j.val ≠ 0 := j.property
      have heq : j.val = 1 := by rcases j with ⟨j, _⟩; fin_cases j <;> simp_all
      rw [heq]
    · exact SSet.face_le_horn (1 : Fin 2) 0 (by decide)
  let eHorn : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) :=
    stdSimplex.faceSingletonComplIso (1 : Fin 2) ≪≫ SSet.Subcomplex.eqToIso hHorn.symm
  have heHorn : eHorn.hom ≫ (SSet.horn.{u} 1 0).ι = stdSimplex.δ (1 : Fin 2) := by
    dsimp [eHorn]
    rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι,
      stdSimplex.faceSingletonComplIso_hom_ι]
  have hrlp1 : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) p) := by
    rw [← heHorn, LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_comp]
    have : IsIso (leftJoinExtensionsRestrict eHorn.hom ((SSet.horn.{u} 1 0).ι ≫ p)) :=
      LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict _ _
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsRestrict_horn 0
        (by decide) p)
      ((monomorphisms SSet.{u}).rlp.comp_mem _ _
        (rlp_of_isIso (monomorphisms _) _) (rlp_of_isIso (monomorphisms _) _))
  have hrlp2 : (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) p ≫
        eqToHom (congrArg leftJoinExtensions h1)) :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlp1 (rlp_of_isIso (monomorphisms _) _)
  have hpb : IsPullback
      (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2)) h1 x)
      (leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) p ≫
        eqToHom (congrArg leftJoinExtensions h1))
      (pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback _ _)
    · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd, Category.assoc,
        LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection h1,
        LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_projection]
      exact IsPullback.of_hasPullback _ _
    · exact (LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ h1 x).symm
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hpb hrlp2

private theorem spacesEdge_postcomposeTriangle_of_section (A : KanCat.{u})
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    (s : LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan A) (spaces.ofKan (KanCat.of X)) ⟶
      rightMappingSpaceOverEdge (spaces.ofKan A) (spacesEdge f))
    (hs : s ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
        ((spacesEdge f).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
        (spaces.ofKan A) = 𝟙 _) :
    Nonempty (CylinderFamilyTriangle
      (pointedRightCylinder A (KanCat.of X))
      (stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X)) ≫
        (SSet.const (ULift.up (SSet.yonedaEquiv
          (MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f) :
            (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y))) :
          (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)) ≫
        pointedRightCylinder (KanCat.of X) (KanCat.of Y))
      ((spacesInternalHomToRightMapping A (KanCat.of X) ≫
          (rightMappingSpaceIso (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).hom) ≫
        (s ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f)) ≫
          rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y)))) := by
  let liftSSet := SSet.uliftFunctor.{u + 1, u}
  let B := liftSSet.obj ((ihom A.obj).obj X)
  let f0Map : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y :=
    MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f)
  let f0 : ((ihom X).obj Y) _⦋0⦌ := SSet.yonedaEquiv f0Map
  let fPt : (Δ[0] : SSet.{u + 1}) ⟶ liftSSet.obj ((ihom X).obj Y) := SSet.const (ULift.up f0)
  let b₀ : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
      (spaces.ofKan A) (spaces.ofKan (KanCat.of X)) :=
    spacesInternalHomToRightMapping A (KanCat.of X) ≫ (rightMappingSpaceIso _ _).hom
  let e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) := spacesEdge f
  let sb : B ⟶ rightMappingSpaceOverEdge (spaces.ofKan A) e := b₀ ≫ s
  let p : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm e.edge
  let adj := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{u + 1})
  let uW : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[1] : SSet.{u + 1})).obj B ⟶
      Under.mk p :=
    (adj.homEquiv B (Under.mk p)).symm
      (sb ≫ pullback.fst (leftJoinExtensionsProjection p) (SSet.const (spaces.ofKan A)))
  let W : LeanFormalizations.Quasicategories.simplicialJoin B (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    uW.right
  have hW_inr : LeanFormalizations.Quasicategories.simplicialJoinInr B (Δ[1] : SSet.{u + 1}) ≫ W = p :=
    Under.w uW
  have hW_face (w : spaces.{u} _⦋0⦌) (i : Fin 2)
      (h : stdSimplex.δ i ≫ p = SSet.const w)
      (g : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace (spaces.ofKan A) w)
      (hg : g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const w)) (SSet.const (spaces.ofKan A)) =
        sb ≫ pullback.fst (leftJoinExtensionsProjection p) (SSet.const (spaces.ofKan A)) ≫
          leftJoinExtensionsRestrict (stdSimplex.δ i) p ≫ eqToHom (congrArg leftJoinExtensions h)) :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ stdSimplex.δ i) ≫ W =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B (spaces.ofKan A) w g).val := by
    let adj0 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u + 1})
    let uG := (adj0.homEquiv B (Under.mk (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))).symm
      (g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const w)) (SSet.const (spaces.ofKan A)))
    change _ = uG.right
    let mapI : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u + 1})).obj B ⟶
        Under.mk (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
      Under.homMk (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 B ×ₘ stdSimplex.δ i) ≫ W)
        (by
          change LeanFormalizations.Quasicategories.simplicialJoinInr B Δ[0] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 B ×ₘ stdSimplex.δ i) ≫ W = SSet.const w
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.assoc, hW_inr, h])
    have hu : adj0.homEquiv B (Under.mk (SSet.const w)) mapI =
        g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const w)) (SSet.const (spaces.ofKan A)) := by
      rw [hg]
      apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro b
      apply Under.UnderMorphism.ext
      have hL := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
        mapI (op ⦋n⦌) b
      have hR := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
        uW (op ⦋n⦌) b
      have heqW : (adj.homEquiv B (Under.mk p)) uW =
          sb ≫ pullback.fst (leftJoinExtensionsProjection p) (SSet.const (spaces.ofKan A)) :=
        (adj.homEquiv B (Under.mk p)).apply_symm_apply _
      rw [heqW] at hR
      have htr : ∀ (z : (leftJoinExtensions (stdSimplex.δ i ≫ p)).obj (op ⦋n⦌)),
          ((eqToHom (congrArg leftJoinExtensions h)).app (op ⦋n⦌) z).right = z.right := by
        intro z
        have h' : ∀ {q : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (hq : stdSimplex.δ i ≫ p = q),
            ((eqToHom (congrArg leftJoinExtensions hq)).app (op ⦋n⦌) z).right = z.right := by
          intro q hq; subst hq; rfl
        exact h' h
      have hR' : (((sb ≫ pullback.fst (leftJoinExtensionsProjection p)
            (SSet.const (spaces.ofKan A)) ≫
            leftJoinExtensionsRestrict (stdSimplex.δ i) p ≫
            eqToHom (congrArg leftJoinExtensions h)).app (op ⦋n⦌) b).right) =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ stdSimplex.δ i) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm b ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ W := by
        have h1 : (((sb ≫ pullback.fst (leftJoinExtensionsProjection p)
              (SSet.const (spaces.ofKan A)) ≫
              leftJoinExtensionsRestrict (stdSimplex.δ i) p ≫
              eqToHom (congrArg leftJoinExtensions h)).app (op ⦋n⦌) b).right) =
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ stdSimplex.δ i) ≫
            (((sb ≫ pullback.fst (leftJoinExtensionsProjection p)
              (SSet.const (spaces.ofKan A))).app (op ⦋n⦌) b).right) := htr _
        exact h1.trans (congrArg (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ stdSimplex.δ i) ≫ ·) hR)
      refine hL.trans (Eq.trans ?_ hR'.symm)
      change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm b ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 B ×ₘ stdSimplex.δ i) ≫ W = _
      rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, prod_comp, prod_comp, Category.id_comp, Category.comp_id,
        Category.id_comp, Category.comp_id]
    have hu' := congrArg (fun x ↦ ((adj0.homEquiv B (Under.mk (SSet.const w))).symm x).right) hu
    rw [Equiv.symm_apply_apply] at hu'
    exact hu'
  have hW_src : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 B ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ W =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B
        (spaces.ofKan A) (spaces.ofKan (KanCat.of X)) b₀).val :=
    hW_face (spaces.ofKan (KanCat.of X)) 1
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)) b₀
      (by
        let r₁ := LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
          (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)) (spaces.ofKan A)
        have hsb : sb ≫ r₁ = b₀ :=
          (Category.assoc b₀ s r₁).trans ((congrArg (b₀ ≫ ·) hs).trans (Category.comp_id b₀))
        have hfst : r₁ ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const (spaces.ofKan (KanCat.of X))))
            (SSet.const (spaces.ofKan A)) =
            pullback.fst (leftJoinExtensionsProjection p) (SSet.const (spaces.ofKan A)) ≫
            leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) p ≫
            eqToHom (congrArg leftJoinExtensions
              (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))) :=
          LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _
        exact (congrArg (· ≫ pullback.fst _ _) hsb.symm).trans
          ((Category.assoc sb r₁ _).trans (congrArg (sb ≫ ·) hfst)))
  have hW_tgt : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 B ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ W =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B
        (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))
        (b₀ ≫ s ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) e)).val :=
    hW_face (spaces.ofKan (KanCat.of Y)) 0
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (b₀ ≫ s ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) e)
      (by
        let r₀ := LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2))
          (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)) (spaces.ofKan A)
        have htgt : rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) e = r₀ :=
          LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo
            (spaces.ofKan A) e
        have hsb : sb ≫ r₀ = b₀ ≫ s ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) e :=
          (Category.assoc b₀ s r₀).trans (congrArg (fun g ↦ b₀ ≫ s ≫ g) htgt.symm)
        have hfst : r₀ ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const (spaces.ofKan (KanCat.of Y))))
            (SSet.const (spaces.ofKan A)) =
            pullback.fst (leftJoinExtensionsProjection p) (SSet.const (spaces.ofKan A)) ≫
            leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) p ≫
            eqToHom (congrArg leftJoinExtensions
              (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))) :=
          LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _
        exact (congrArg (· ≫ pullback.fst _ _) hsb.symm).trans
          ((Category.assoc sb r₀ _).trans (congrArg (sb ≫ ·) hfst)))
  have hEdgeFace : ∀ {w : spaces.{u} _⦋0⦌}
      (g : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace (spaces.ofKan A) w)
      (j : Fin 3) (i : Fin 2)
      (hj : ∀ n : ℕ, ((Δ[n] : SSet.{u + 1}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n =
        (β_ (Δ[n] : SSet.{u + 1}) Δ[1]).hom ≫
          LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ stdSimplex.δ i))
      (hWi : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 B ×ₘ stdSimplex.δ i) ≫ W =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B (spaces.ofKan A) w g).val),
      (B ◁ stdSimplex.δ j) ≫ prismToEdgeJoin B ≫ W =
        cylinderFamilyPrism (g ≫ rightMappingSpaceToCylinderFiber (spaces.ofKan A) w) := by
    intro w g j i hj hWi
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t⟩
    let k : (Δ[n] : SSet.{u + 1}) ⟶ B := SSet.yonedaEquiv.symm a
    let idn := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 1}))
    have hL : ((B ◁ stdSimplex.δ j) ≫ prismToEdgeJoin B ≫ W).app (op ⦋n⦌) (a, t) =
        (((Δ[n] : SSet.{u + 1}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W).app
            (op ⦋n⦌) (idn, t) := rfl
    have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ stdSimplex.δ i) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ stdSimplex.δ i) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp, prod_comp,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    have hRnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B (spaces.ofKan A) w g).val =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[n] : SSet.{u + 1})
          (spaces.ofKan A) w (k ≫ g)).val :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality
        (spaces.ofKan A) w k g).symm
    have hmap : ((Δ[n] : SSet.{u + 1}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W =
        cylinderFamilyPrism ((k ≫ g) ≫ rightMappingSpaceToCylinderFiber (spaces.ofKan A) w) := by
      rw [← Category.assoc ((Δ[n] : SSet.{u + 1}) ◁ _), hj n, Category.assoc, Category.assoc,
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _), hnat,
        Category.assoc, hWi, hRnat,
        ← LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation
          (spaces.ofKan A) w (k ≫ g)]
      rfl
    have hpt1 := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋n⦌))
      ((idn, t) : ((Δ[n] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n⦌)
    have hcyl := cylinderFamilyPrism_precomp k
      (g ≫ rightMappingSpaceToCylinderFiber (spaces.ofKan A) w)
    rw [← Category.assoc k] at hcyl
    have hpt2 := ConcreteCategory.congr_hom (NatTrans.congr_app hcyl (op ⦋n⦌))
      ((idn, t) : ((Δ[n] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n⦌)
    refine hL.trans (hpt1.trans (hpt2.trans ?_))
    change (cylinderFamilyPrism (g ≫ rightMappingSpaceToCylinderFiber (spaces.ofKan A) w)).app
        (op ⦋n⦌) (k.app (op ⦋n⦌) idn, t) = _
    rw [SSet.yonedaEquiv_symm_app_id]
  refine ⟨{
    triangle := prismToEdgeJoin B ≫ W
    edge₀₁ := by
      have h := hEdgeFace b₀ 2 1 prismToEdgeJoinStd_face2 hW_src
      simpa only [pointedRightCylinder, rightMappingSpaceCylinderInclusion, b₀,
        Category.assoc] using h
    edge₁₂ := by
      have hL : (B ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoin B ≫ W = snd B Δ[1] ≫ p := by
        apply SSet.hom_ext
        rintro ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext
        rintro ⟨a, t⟩
        let k : (Δ[n] : SSet.{u + 1}) ⟶ B := SSet.yonedaEquiv.symm a
        let idn := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 1}))
        have h0 : ((B ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoin B ≫ W).app (op ⦋n⦌) (a, t) =
            (((Δ[n] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W).app
                (op ⦋n⦌) (idn, t) := rfl
        have hmap : ((Δ[n] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W =
            snd (Δ[n] : SSet.{u + 1}) Δ[1] ≫ p := by
          rw [← Category.assoc ((Δ[n] : SSet.{u + 1}) ◁ _), prismToEdgeJoinStd_face0,
            Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp, hW_inr]
        have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋n⦌))
          ((idn, t) : ((Δ[n] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n⦌)
        change ((B ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoin B ≫ W).app (op ⦋n⦌) (a, t) =
          p.app (op ⦋n⦌) t
        exact h0.trans hpt
      rw [hL]
      let v : (LeanFormalizations.Quasicategories.rightMappingSpace
          (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) _⦋0⦌ :=
        (spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y) ≫
          (rightMappingSpaceIso _ _).hom).app (op ⦋0⦌) (ULift.up f0)
      have hsec : stdSimplex.isTerminalObj₀.from B ≫ fPt ≫
            pointedRightCylinder (KanCat.of X) (KanCat.of Y) =
          SSet.const v ≫ rightMappingSpaceToCylinderFiber
            (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) := by
        have h1 : fPt ≫ (spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y) ≫
            (rightMappingSpaceIso _ _).hom) = SSet.const v := by
          let f0Lift : (liftSSet.obj ((ihom X).obj Y)) _⦋0⦌ := ULift.up f0
          exact SSet.const_comp f0Lift
            (spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y) ≫
              (rightMappingSpaceIso _ _).hom)
        have h2 : stdSimplex.isTerminalObj₀.from B ≫ SSet.const v = SSet.const v :=
          SSet.comp_const _ v
        calc
          stdSimplex.isTerminalObj₀.from B ≫ fPt ≫ pointedRightCylinder (KanCat.of X) (KanCat.of Y) =
            (stdSimplex.isTerminalObj₀.from B ≫ (fPt ≫
              (spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y) ≫
                (rightMappingSpaceIso _ _).hom))) ≫
              rightMappingSpaceToCylinderFiber
                (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) := by
            simp only [pointedRightCylinder, rightMappingSpaceCylinderInclusion, Category.assoc]
          _ = SSet.const v ≫ rightMappingSpaceToCylinderFiber
                (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) := by
            rw [h1, h2]
      rw [hsec, cylinderFamilyPrism_const_rightMapping]
      rfl
    edge₀₂ := by
      have h := hEdgeFace (b₀ ≫ s ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) e) 1 0
        prismToEdgeJoinStd_face1 hW_tgt
      simpa only [b₀, Category.assoc] using h }⟩

/-- **HTT Remark 5.5.6.9.** A morphism `f : X ⟶ Y` of Kan complexes is `k`-truncated in the sense
of Definition 5.5.6.8(1) if and only if the corresponding morphism `spacesEdge f` in the
∞-category of spaces `spaces` is `k`-truncated in the sense of Definition 5.5.6.8(2). -/
theorem isTruncatedMorphism_spacesEdge_iff (k : ℤ) {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    IsTruncatedMorphism k (spacesEdge f) ↔ IsTruncatedKanMap k f := by
  let : (spaces.{u}).Quasicategory := inferInstance
  -- For any `A : KanCat.{u}`, `edgePostcompose (spaces.ofKan A) (spacesEdge f)` is `k`-truncated
  -- iff `(ihom A.obj).map f` is `k`-truncated.
  have hAt (A : KanCat.{u}) :
      IsTruncatedKanMap k (edgePostcompose (spaces.ofKan A) (spacesEdge f)) ↔
        IsTruncatedKanMap k ((ihom A.obj).map f) := by
    let : A.obj.KanComplex := A.property
    let : ((ihom A.obj).obj X).KanComplex := KanCat.kanComplex_sHom A (KanCat.of X)
    let : ((ihom A.obj).obj Y).KanComplex := KanCat.kanComplex_sHom A (KanCat.of Y)
    let : (rightMappingSpace (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (cylinderMappingFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))).KanComplex :=
      LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
    let r₀ := LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
      ((spacesEdge f).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)) (spaces.ofKan A)
    have hr₀ : (monomorphisms SSet.{u + 1}).rlp r₀ :=
      rlp_coneFiberRestrictTo_source (spaces.ofKan A) (spacesEdge f)
    have : (rightMappingSpaceOverEdge (spaces.ofKan A) (spacesEdge f)).KanComplex :=
      (edgePostcomposeReplacement (spaces.ofKan A) (spacesEdge f)).kanComplex_obj
    have : (pullback (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm (spacesEdge f).edge))
        (SSet.const (spaces.ofKan A) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
      (edgePostcomposeReplacement (spaces.ofKan A) (spacesEdge f)).kanComplex_obj
    have : (pullback (leftJoinExtensionsProjection
          (SSet.const (spaces.ofKan (KanCat.of X)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (SSet.const (spaces.ofKan A) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    -- Pick a section `s` of `r₀`.
    let botSub : (LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).Subcomplex := ⊥
    have hBotInit : Limits.IsInitial (botSub : SSet.{u + 1}) := SSet.Subcomplex.isInitialBot
    let sqBot : CommSq (hBotInit.to _) botSub.ι r₀ (𝟙 _) := ⟨hBotInit.hom_ext _ _⟩
    obtain ⟨lBot⟩ := ((hr₀ _ (show Mono botSub.ι from inferInstance)).sq_hasLift sqBot).exists_lift
    let s : LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan A) (spaces.ofKan (KanCat.of X)) ⟶
        rightMappingSpaceOverEdge (spaces.ofKan A) (spacesEdge f) := lBot.l
    have hs : s ≫ r₀ = 𝟙 _ := lBot.fac_right
    have hr₀Weq : HasSimplicialHomotopyInverse r₀ :=
      hasSimplicialHomotopyInverse_of_rlp_monomorphisms r₀ hr₀
    have hsWeq : HasSimplicialHomotopyInverse s :=
      hasSimplicialHomotopyInverse_of_comp_right hr₀Weq
        (by
          rw [hs]
          exact hasSimplicialHomotopyInverse_of_isIso
            (𝟙 (LeanFormalizations.Quasicategories.rightMappingSpace
              (spaces.ofKan A) (spaces.ofKan (KanCat.of X)))))
    let eX := spacesInternalHomToRightMapping A (KanCat.of X) ≫
      (rightMappingSpaceIso (spaces.ofKan A) (spaces.ofKan (KanCat.of X))).hom
    let eY := spacesInternalHomToRightMapping A (KanCat.of Y) ≫
      (rightMappingSpaceIso (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))).hom
    have heX : HasSimplicialHomotopyInverse eX :=
      hasSimplicialHomotopyInverse_comp_of_kan
        (spacesInternalHomToRightMapping_homotopyInverse A (KanCat.of X))
        (hasSimplicialHomotopyInverse_of_isIso _)
    have heY : HasSimplicialHomotopyInverse eY :=
      hasSimplicialHomotopyInverse_comp_of_kan
        (spacesInternalHomToRightMapping_homotopyInverse A (KanCat.of Y))
        (hasSimplicialHomotopyInverse_of_isIso _)
    have hCylY : HasSimplicialHomotopyInverse
        (rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))) :=
      hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber _ _
    obtain ⟨F₁⟩ := spacesEdge_enrichedTriangle A (KanCat.of X) (KanCat.of Y) f
    obtain ⟨F₂⟩ := spacesEdge_postcomposeTriangle_of_section A f s hs
    have hHom : Nonempty (SSet.Homotopy
        ((SSet.uliftFunctor.{u + 1, u}).map ((ihom A.obj).map f) ≫
          (eY ≫ rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))))
        ((eX ≫ s) ≫ rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f) ≫
          rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y)))) := by
      have h := F₂.homotopy_endpoint F₁.fixedSourceLift F₁.fixedSourceLift_target
        (pointedRightCylinder A (KanCat.of X))
        ((SSet.uliftFunctor.{u + 1, u}).map ((ihom A.obj).map f) ≫
          pointedRightCylinder A (KanCat.of Y))
        F₁.fixedSourceLift_zero F₁.fixedSourceLift_one
        (homotopyRefl (pointedRightCylinder A (KanCat.of X)))
      rw [Category.assoc s] at h
      simpa only [pointedRightCylinder, rightMappingSpaceCylinderInclusion, eX, eY,
        Category.assoc] using h
    have hSq := isTruncatedKanMap_iff_of_homotopySquare
      (hasSimplicialHomotopyInverse_comp_of_kan heX hsWeq)
      (hasSimplicialHomotopyInverse_comp_of_kan heY hCylY) hHom k
    have hPost : IsTruncatedKanMap k
        (rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f) ≫
          rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y))) ↔
        IsTruncatedKanMap k
          (rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f)) := by
      have hsq2 := isTruncatedKanMap_iff_of_homotopySquare
        (f := rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f))
        (f' := rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f) ≫
          rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y)))
        (a := 𝟙 (rightMappingSpaceOverEdge (spaces.ofKan A) (spacesEdge f)))
        (b := rightMappingSpaceToCylinderFiber (spaces.ofKan A) (spaces.ofKan (KanCat.of Y)))
        (hasSimplicialHomotopyInverse_of_isIso _)
        hCylY
        ⟨by
          rw [Category.id_comp]
          exact homotopyRefl (rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f) ≫
            rightMappingSpaceToCylinderFiber _ _)⟩ k
      exact hsq2.symm
    have hEdgeVsTgt : IsTruncatedKanMap k (edgePostcompose (spaces.ofKan A) (spacesEdge f)) ↔
        IsTruncatedKanMap k (rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f)) := by
      have hSec : HasSimplicialHomotopyInverse
          (rightMappingSpaceOverEdgeSection (spaces.ofKan A) (spacesEdge f)) :=
        (edgePostcomposeReplacement (spaces.ofKan A) (spacesEdge f)).hasSimplicialHomotopyInverse
      exact isTruncatedKanMap_iff_of_homotopySquare
        (f := edgePostcompose (spaces.ofKan A) (spacesEdge f))
        (f' := rightMappingSpaceOverEdgeToTarget (spaces.ofKan A) (spacesEdge f))
        (a := rightMappingSpaceOverEdgeSection (spaces.ofKan A) (spacesEdge f)) (b := 𝟙 _)
        hSec (hasSimplicialHomotopyInverse_of_isIso _)
        ⟨by rw [Category.comp_id]; exact homotopyRefl _⟩ k
    exact hEdgeVsTgt.trans (hPost.symm.trans (hSq.symm.trans (isTruncatedKanMap_ulift_iff _ k)))
  constructor
  · intro h
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have h0 : IsTruncatedKanMap k ((ihom (Δ[0] : SSet.{u})).map f) :=
      (hAt (KanCat.of (Δ[0] : SSet.{u}))).1 (h (spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))))
    have hNat : (ihomPointIso X).hom ≫ f = (ihom (Δ[0] : SSet.{u})).map f ≫ (ihomPointIso Y).hom := by
      have hinv (Z : SSet.{u}) :
          ((Δ[0] : SSet.{u}) ◁ (ihomPointIso Z).inv) ≫ (ihom.ev Δ[0]).app Z = snd Δ[0] Z := by
        rw [← MonoidalClosed.uncurry_eq]
        exact MonoidalClosed.uncurry_curry (snd (Δ[0] : SSet.{u}) Z)
      have hev : ((Δ[0] : SSet.{u}) ◁ (ihom (Δ[0] : SSet.{u})).map f) ≫ (ihom.ev Δ[0]).app Y =
          (ihom.ev Δ[0]).app X ≫ f := (ihom.ev (Δ[0] : SSet.{u})).naturality f
      have hNatInv : f ≫ (ihomPointIso Y).inv =
          (ihomPointIso X).inv ≫ (ihom (Δ[0] : SSet.{u})).map f := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, whiskerLeft_comp,
          whiskerLeft_comp, Category.assoc, Category.assoc, hinv Y,
          CartesianMonoidalCategory.whiskerLeft_snd (Δ[0] : SSet.{u}) f, hev,
          ← Category.assoc, hinv X]
      apply (cancel_epi (ihomPointIso X).inv).1
      apply (cancel_mono (ihomPointIso Y).inv).1
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      exact hNatInv
    have hsq := isTruncatedKanMap_iff_of_homotopySquare
      (hasSimplicialHomotopyInverse_of_isIso (ihomPointIso X).hom)
      (hasSimplicialHomotopyInverse_of_isIso (ihomPointIso Y).hom)
      ⟨hNat ▸ homotopyRefl ((ihom (Δ[0] : SSet.{u})).map f ≫ (ihomPointIso Y).hom)⟩ k
    exact hsq.1 h0
  · intro hf x
    let A := spaces.vertexEquiv x
    have hA : spaces.ofKan A = x := spaces.ofKan_vertexEquiv x
    rw [← hA, hAt A]
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
    have : R.obj.KanComplex := R.kanComplex_obj
    have : Fibration R.p := R.fibration
    have hRp : IsTruncatedKanMap k R.p := by
      have hsq := isTruncatedKanMap_iff_of_homotopySquare R.hasSimplicialHomotopyInverse
        (hasSimplicialHomotopyInverse_of_isIso (𝟙 Y))
        ⟨by rw [Category.comp_id, R.fac]; exact homotopyRefl f⟩ k
      exact hsq.1 hf
    have hIhomRp : IsTruncatedKanMap k ((ihom A.obj).map R.p) := isTruncatedKanMap_ihom R.p hRp
    have hIhomRi : HasSimplicialHomotopyInverse ((ihom A.obj).map R.i) :=
      hasSimplicialHomotopyInverse_ihom A.obj R.hasSimplicialHomotopyInverse
    have : ((ihom A.obj).obj X).KanComplex := KanCat.kanComplex_sHom A (KanCat.of X)
    have : ((ihom A.obj).obj R.obj).KanComplex := KanCat.kanComplex_sHom A (KanCat.of R.obj)
    have : ((ihom A.obj).obj Y).KanComplex := KanCat.kanComplex_sHom A (KanCat.of Y)
    have hsq := isTruncatedKanMap_iff_of_homotopySquare hIhomRi
      (hasSimplicialHomotopyInverse_of_isIso (𝟙 ((ihom A.obj).obj Y)))
      ⟨by
        rw [Category.comp_id, ← CategoryTheory.Functor.map_comp, R.fac]
        exact homotopyRefl ((ihom A.obj).map f)⟩ k
    exact hsq.2 hIhomRp

/-! ### Section 6: Recursive diagonal criterion (Lemma 5.5.6.15) and left exact functors (Proposition 5.5.6.16) -/

private theorem isHomotopyTruncated_iff_neg_two_of_le {F : SSet.{u}} [F.KanComplex]
    {k : ℤ} (hk : k ≤ -2) :
    IsHomotopyTruncated k F ↔ IsHomotopyTruncated (-2) F := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension k,
    isHomotopyTruncated_iff_exists_simplex_extension (-2)]
  constructor
  · intro h m _ a; exact h m (by omega) a
  · intro h m _ a; exact h m (by omega) a

/-- For `k ≥ -1`, a Kan complex `F` is `k`-truncated if and only if every vertex of `F` is
`(k - 1)`-truncated as an object of the ∞-category `F`. -/
theorem isHomotopyTruncated_iff_forall_isTruncatedObject {F : SSet.{u}} [F.KanComplex]
    {k : ℤ} (hk : -1 ≤ k) :
    IsHomotopyTruncated k F ↔ ∀ y : F _⦋0⦌, IsTruncatedObject (k - 1) y := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension k]
  constructor
  · intro hF y
    rw [isTruncatedObject_iff_exists_boundary_extension]
    intro n hn f _
    exact hF (n + 1) (by omega) f
  · intro hAll m hm f
    rcases m with _ | m
    · omega
    · have h := (isTruncatedObject_iff_exists_boundary_extension (k := k - 1)
        (c := f.app (op ⦋0⦌) (boundaryLastVertex m))).1 (hAll _)
      exact h m (by omega) f rfl

private theorem isFinal_iff_isInitial_op_local {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ LeanFormalizations.Quasicategories.IsInitial C.op (SSet.opObjEquiv.symm x) := by
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  have h : e.hom.app (op ⦋0⦌) x = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x) := rfl
  change IsFinal C x ↔ IsFinal C.op.op (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))
  rw [← h]
  refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
  have hx' := hx.map_iso e.symm
  change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at hx'
  rwa [Iso.hom_inv_id_app_apply] at hx'

private theorem isTruncatedObject_of_isFinal {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    {t : C _⦋0⦌} (ht : IsFinal C t) : IsTruncatedObject k t := by
  by_cases hk : k ≤ -2
  · intro x
    have : (rightMappingSpace x t).KanComplex := rightMappingSpace_kanComplex x t
    rw [isHomotopyTruncated_iff_neg_two_of_le hk]
    exact (isTruncatedObject_neg_two_iff_isFinal t).2 ht x
  · exact ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)

/-- The canonical Kan fibration replacement of `SSet.const w : Δ[0] ⟶ K` for a vertex `w` of a
Kan complex `K`, given by the point overcategory projection `K_{/w} ⟶ K`. -/
private def kanPointOvercategoryReplacement {K : SSet.{u}} [K.KanComplex] (w : K _⦋0⦌) :
    KanFibrationReplacement (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let p := leftJoinExtensionsProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)
  have hRF : IsRightFibration p :=
    (isRightFibration_iff_rightFibrations p).2
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  have hFib : Fibration p := fibration_of_isRightFibration_of_kanComplex p hRF
  have : (leftJoinExtensions (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)).KanComplex :=
    isFibrant_of_fibration p
  let idW := LeanFormalizations.Quasicategories.pointOvercategoryIdentity w
  have hidFinal : IsFinal (leftJoinExtensions (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)) idW :=
    LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity w
  have hInvId : HasSimplicialHomotopyInverse
      (SSet.const idW : (Δ[0] : SSet.{u}) ⟶
        leftJoinExtensions (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
          hidFinal.rightAnodyneExtensions_point))
  exact
    { obj := leftJoinExtensions (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K)
      i := SSet.const idW
      p := p
      fac := by
        rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity]
      fibration := hFib
      hasSimplicialHomotopyInverse := hInvId }

/-- The boundary `∂Δ[1]` is the strict coproduct (pushout over the initial subcomplex `⊥`) of
its two vertices `δ 1` (`0`) and `δ 0` (`1`). -/
private def boundaryOneInl : (Δ[0] : SSet.{u}) ⟶ (boundary.{u} 1 : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, ?_⟩
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne (1 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom j) hj)

private def boundaryOneInr : (Δ[0] : SSet.{u}) ⟶ (boundary.{u} 1 : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne (0 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom j) hj)

private theorem boundaryOneInl_ι :
    boundaryOneInl.{u} ≫ (boundary.{u} 1).ι = stdSimplex.δ (1 : Fin 2) :=
  Subcomplex.lift_ι _ _

private theorem boundaryOneInr_ι :
    boundaryOneInr.{u} ≫ (boundary.{u} 1).ι = stdSimplex.δ (0 : Fin 2) :=
  Subcomplex.lift_ι _ _

private theorem isPushout_boundaryOne :
    IsPushout
      (SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}) :
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
      (SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}) :
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
      boundaryOneInl.{u} boundaryOneInr.{u} := by
  have hw : (SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}) :
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0]) ≫ boundaryOneInl =
      SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}) ≫ boundaryOneInr :=
    SSet.Subcomplex.isInitialBot.hom_ext _ _
  refine IsPushout.of_isColimit (PushoutCocone.isColimitAux' (PushoutCocone.mk _ _ hw) fun s ↦ ?_)
  have hmem (d : SimplexCategoryᵒᵖ) (x : (boundary.{u} 1 : SSet.{u}).obj d) :
      (∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 0) ∨
        (∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 1) := by
    obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range x.val).1 x.property
    fin_cases k
    · right
      intro i
      have hne : (stdSimplex.objEquiv x.val).toOrderHom i ≠ 0 := fun h ↦ hk ⟨i, h⟩
      revert hne
      generalize (stdSimplex.objEquiv x.val).toOrderHom i = a
      fin_cases a <;> simp
    · left
      intro i
      have hne : (stdSimplex.objEquiv x.val).toOrderHom i ≠ 1 := fun h ↦ hk ⟨i, h⟩
      revert hne
      generalize (stdSimplex.objEquiv x.val).toOrderHom i = a
      fin_cases a <;> simp
  let pt0 (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj d :=
    stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
  have hpt0_eq (d : SimplexCategoryᵒᵖ) (z : (Δ[0] : SSet.{u}).obj d) : z = pt0 d := by
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact Fin.eq_zero _
  let desc : (boundary.{u} 1 : SSet.{u}) ⟶ s.pt :=
    { app := fun d ↦ ↾fun x ↦
        if ∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 0 then s.inl.app d (pt0 d)
        else s.inr.app d (pt0 d)
      naturality := fun d e k ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        change (if ∀ j, (stdSimplex.objEquiv (((boundary.{u} 1 : SSet.{u}).map k x).val)).toOrderHom j = 0
            then s.inl.app e (pt0 e) else s.inr.app e (pt0 e)) =
          s.pt.map k (if ∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 0
            then s.inl.app d (pt0 d) else s.inr.app d (pt0 d))
        by_cases hx0 : ∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 0
        · have hkx0 : ∀ j, (stdSimplex.objEquiv (((boundary.{u} 1 : SSet.{u}).map k x).val)).toOrderHom j = 0 :=
            fun j ↦ hx0 (k.unop.toOrderHom j)
          rw [ite_eq_left_iff.2 (fun h ↦ (h hkx0).elim), ite_eq_left_iff.2 (fun h ↦ (h hx0).elim)]
          have hn := NatTrans.naturality_apply s.inl k (pt0 d)
          rwa [hpt0_eq e ((Δ[0] : SSet.{u}).map k (pt0 d))] at hn
        · have hx1 : ∀ i, (stdSimplex.objEquiv x.val).toOrderHom i = 1 := (hmem d x).resolve_left hx0
          have hkx0 : ¬ ∀ j, (stdSimplex.objEquiv (((boundary.{u} 1 : SSet.{u}).map k x).val)).toOrderHom j = 0 := by
            intro h
            have h0 := h 0
            have h1 := hx1 (k.unop.toOrderHom 0)
            change (stdSimplex.objEquiv x.val).toOrderHom (k.unop.toOrderHom 0) = 0 at h0
            rw [h1] at h0
            exact (by decide : (1 : Fin 2) ≠ 0) h0
          rw [ite_eq_right_iff.2 (fun h ↦ (hkx0 h).elim), ite_eq_right_iff.2 (fun h ↦ (hx0 h).elim)]
          have hn := NatTrans.naturality_apply s.inr k (pt0 d)
          rwa [hpt0_eq e ((Δ[0] : SSet.{u}).map k (pt0 d))] at hn }
  have hdesc_inl : boundaryOneInl ≫ desc = s.inl := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hz : ∀ i, (stdSimplex.objEquiv (boundaryOneInl.app d z).val).toOrderHom i = 0 := fun i ↦ by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv z).toOrderHom i) = 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv z).toOrderHom i)]; rfl
    change (if ∀ i, (stdSimplex.objEquiv (boundaryOneInl.app d z).val).toOrderHom i = 0 then
        s.inl.app d (pt0 d)
      else s.inr.app d (pt0 d)) = s.inl.app d z
    rw [ite_eq_left_iff.2 (fun h ↦ (h hz).elim), ← hpt0_eq d z]
  have hdesc_inr : boundaryOneInr ≫ desc = s.inr := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hz : ¬ ∀ i, (stdSimplex.objEquiv (boundaryOneInr.app d z).val).toOrderHom i = 0 := by
      intro h
      have h0 := h 0
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv z).toOrderHom 0) = 0 at h0
      exact Fin.succAbove_ne (0 : Fin 2) ((stdSimplex.objEquiv z).toOrderHom 0) h0
    change (if ∀ i, (stdSimplex.objEquiv (boundaryOneInr.app d z).val).toOrderHom i = 0 then
        s.inl.app d (pt0 d)
      else s.inr.app d (pt0 d)) = s.inr.app d z
    rw [ite_eq_right_iff.2 (fun h ↦ (hz h).elim), ← hpt0_eq d z]
  refine ⟨desc, hdesc_inl, hdesc_inr, fun {m} hm₁ hm₂ ↦ ?_⟩
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  rcases hmem d x with hx0 | hx1
  · have hxEq : x = boundaryOneInl.app d (pt0 d) := by
      apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext i : 3; exact hx0 i
    rw [hxEq]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d) (pt0 d)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hdesc_inl d) (pt0 d)
    exact h1.trans h2.symm
  · have hxEq : x = boundaryOneInr.app d (pt0 d) := by
      apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext i : 3; exact hx1 i
    rw [hxEq]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ d) (pt0 d)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hdesc_inr d) (pt0 d)
    exact h1.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
/-- Direct associativity equivalence `(X_{/p})_{/c} ≅ X_{/overcategoryConeDiagram p c}` that
exposes the underlying join reassociation explicitly. -/
private def iteratedOvercategoryEquivLocal {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) ≃
    (T ⟶ leftJoinExtensions (overcategoryConeDiagram p c)) := by
  let P := (Δ[0] : SSet.{u})
  let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let adjPK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (LeanFormalizations.Quasicategories.simplicialJoin P K)
  let I := LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K
  let e1 := adjP.homEquiv T (Under.mk (SSet.const c))
  let e2 := adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P) (Under.mk p)
  let e3 := adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c))
  have hc : adjK.homEquiv P (Under.mk p)
      (Under.homMk (overcategoryConeDiagram p c)
        (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c)) =
      SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply Under.UnderMorphism.ext
    have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      (Under.homMk (overcategoryConeDiagram p c)
        (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c) :
        (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj P ⟶ Under.mk p)
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
    rw [Equiv.symm_apply_apply] at h
    change ((adjK.homEquiv P (Under.mk p) _).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 P))).right = c.right
    rw [h]
    have hmid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, K)) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id (P, K)
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, K)) ≫
      overcategoryConeDiagram p c = c.right
    rw [hmid, Category.id_comp, LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
  have hface : LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin T P) K ≫ I.hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr P K ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr T
          (LeanFormalizations.Quasicategories.simplicialJoin P K) := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator T P K,
      ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  have hbdry (f : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj
      (LeanFormalizations.Quasicategories.simplicialJoin T P) ⟶ Under.mk p) :
      LeanFormalizations.Quasicategories.simplicialJoinInr T P ≫ e2 f = SSet.const c ↔
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr T P ×ₘ 𝟙 K) ≫ f.right =
          overcategoryConeDiagram p c := by
    rw [← adjK.homEquiv_naturality_left (LeanFormalizations.Quasicategories.simplicialJoinInr T P) f, ← hc]
    constructor
    · intro h
      exact congrArg Under.Hom.right ((adjK.homEquiv P (Under.mk p)).injective h)
    · intro h
      exact congrArg (adjK.homEquiv P (Under.mk p)) (Under.UnderMorphism.ext h)
  refine e1.symm.trans (Equiv.trans ?_ e3)
  refine
    { toFun := fun f ↦
        let fX := e2.symm f.right
        Under.homMk (I.inv ≫ fX.right) (by
          change LeanFormalizations.Quasicategories.simplicialJoinInr T
              (LeanFormalizations.Quasicategories.simplicialJoin P K) ≫ I.inv ≫ fX.right =
              overcategoryConeDiagram p c
          rw [← LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator T P K,
            Category.assoc, ← Category.assoc I.hom, I.hom_inv_id, Category.id_comp]
          exact (hbdry fX).1 (by
            rw [show e2 fX = f.right from e2.apply_symm_apply _]
            exact Under.w f))
      invFun := fun f ↦
        have hwf : LeanFormalizations.Quasicategories.simplicialJoinInr T
            (LeanFormalizations.Quasicategories.simplicialJoin P K) ≫ f.right =
            overcategoryConeDiagram p c := Under.w f
        let fX : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj
            (LeanFormalizations.Quasicategories.simplicialJoin T P) ⟶ Under.mk p :=
          Under.homMk (I.hom ≫ f.right) (by
            change LeanFormalizations.Quasicategories.simplicialJoinInr
                (LeanFormalizations.Quasicategories.simplicialJoin T P) K ≫ I.hom ≫ f.right = p
            rw [← Category.assoc, hface, Category.assoc, hwf,
              LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram])
        Under.homMk (e2 fX) ((hbdry fX).2 (by
          change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (LeanFormalizations.Quasicategories.simplicialJoinInr T P ×ₘ 𝟙 K) ≫
            I.hom ≫ f.right = overcategoryConeDiagram p c
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator,
            hwf]))
      left_inv := fun f ↦ by
        apply Under.UnderMorphism.ext
        dsimp only
        have h : ∀ (w : _), (Under.homMk (I.hom ≫ I.inv ≫ (e2.symm f.right).right) w :
            (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj
              (LeanFormalizations.Quasicategories.simplicialJoin T P) ⟶ Under.mk p) =
            e2.symm f.right := fun _ ↦ by
          apply Under.UnderMorphism.ext; simp
        change e2 (Under.homMk (I.hom ≫ I.inv ≫ (e2.symm f.right).right) _) = f.right
        rw [h _, e2.apply_symm_apply]
      right_inv := fun f ↦ by
        apply Under.UnderMorphism.ext
        change I.inv ≫ (e2.symm (e2 (Under.homMk (I.hom ≫ f.right) _))).right = f.right
        rw [e2.symm_apply_apply]
        simp }

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedOvercategoryEquivLocal_naturality {K X T U : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) (k : U ⟶ T)
    (f : T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) :
    iteratedOvercategoryEquivLocal p c U (k ≫ f) = k ≫ iteratedOvercategoryEquivLocal p c T f := by
  let P := (Δ[0] : SSet.{u})
  let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let adjPK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (LeanFormalizations.Quasicategories.simplicialJoin P K)
  let A := Under.mk p
  let B := Under.mk (SSet.const c : P ⟶ leftJoinExtensions p)
  let C := Under.mk (overcategoryConeDiagram p c)
  have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (k ×ₘ 𝟙 (LeanFormalizations.Quasicategories.simplicialJoin P K)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator U P K).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ×ₘ 𝟙 K) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality k (𝟙 P) (𝟙 K)
    rw [show LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 K) =
        𝟙 (LeanFormalizations.Quasicategories.simplicialJoin P K) from
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id (P, K)] at h
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  dsimp only [iteratedOvercategoryEquivLocal, Equiv.trans_apply, Equiv.coe_fn_mk]
  erw [← adjPK.homEquiv_naturality_left]
  apply congrArg (adjPK.homEquiv U C)
  apply Under.UnderMorphism.ext
  change (LeanFormalizations.Quasicategories.simplicialJoinAssociator U P K).inv ≫
      ((adjK.homEquiv _ A).symm ((adjP.homEquiv U B).symm (k ≫ f)).right).right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (k ×ₘ 𝟙 (LeanFormalizations.Quasicategories.simplicialJoin P K)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).inv ≫
        ((adjK.homEquiv _ A).symm ((adjP.homEquiv T B).symm f).right).right
  rw [adjP.homEquiv_naturality_left_symm]
  let g : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.obj (T, P) ⟶
      (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).obj A :=
    ((adjP.homEquiv T B).symm f).right
  have hstep : ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin U P) A).symm
      (((LeanFormalizations.Quasicategories.simplicialJoinUnderRight P).map k ≫
        (adjP.homEquiv T B).symm f).right)).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ×ₘ 𝟙 K) ≫
      ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P) A).symm g).right := by
    exact congrArg Under.Hom.right
      (adjK.homEquiv_naturality_left_symm
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 P)) g)
  change (LeanFormalizations.Quasicategories.simplicialJoinAssociator U P K).inv ≫
      ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin U P) A).symm
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRight P).map k ≫
          (adjP.homEquiv T B).symm f).right)).right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (k ×ₘ 𝟙 (LeanFormalizations.Quasicategories.simplicialJoin P K)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).inv ≫
        ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P) A).symm g).right
  rw [hstep, ← Category.assoc, ← hnat, Category.assoc]

private def iteratedOvercategoryIsoLocal {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) ≅
    leftJoinExtensions (overcategoryConeDiagram p c) := by
  let A := leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
  let B := leftJoinExtensions (overcategoryConeDiagram p c)
  let f := iteratedOvercategoryEquivLocal p c A (𝟙 A)
  let g := (iteratedOvercategoryEquivLocal p c B).symm (𝟙 B)
  have hg : iteratedOvercategoryEquivLocal p c B g = 𝟙 B :=
    (iteratedOvercategoryEquivLocal p c B).apply_symm_apply _
  refine { hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (iteratedOvercategoryEquivLocal p c A).injective
    exact (iteratedOvercategoryEquivLocal_naturality p c f g).trans (by rw [hg, Category.comp_id])
  · exact (iteratedOvercategoryEquivLocal_naturality p c g (𝟙 A)).symm.trans (by
      rw [Category.comp_id]; exact hg)

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedOvercategoryEquivLocal_symm_apply_right {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) (T : SSet.{u})
    (f : T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) :
    (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
        (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K)).homEquiv T
      (Under.mk (overcategoryConeDiagram p c))).symm (iteratedOvercategoryEquivLocal p c T f)).right =
    (LeanFormalizations.Quasicategories.simplicialJoinAssociator T (Δ[0] : SSet.{u}) K).inv ≫
      (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
        (LeanFormalizations.Quasicategories.simplicialJoin T (Δ[0] : SSet.{u})) (Under.mk p)).symm
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv T
          (Under.mk (SSet.const c))).symm f).right).right := by
  dsimp only [iteratedOvercategoryEquivLocal, Equiv.trans_apply, Equiv.coe_fn_mk]
  exact congrArg Under.Hom.right (Equiv.symm_apply_apply _ _)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem iteratedOvercategoryIsoLocal_hom_inr {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    (iteratedOvercategoryIsoLocal p c).hom ≫
      leftJoinExtensionsRestrict
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K)
        (overcategoryConeDiagram p c) ≫
      eqToHom (congrArg leftJoinExtensions
        (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c)) =
    leftJoinExtensionsProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) := by
  let P := (Δ[0] : SSet.{u})
  let T := leftJoinExtensions (SSet.const c : P ⟶ leftJoinExtensions p)
  let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let adjPK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (LeanFormalizations.Quasicategories.simplicialJoin P K)
  let f := (adjP.homEquiv T (Under.mk (SSet.const c))).symm (𝟙 T)
  let fX := (adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P)
    (Under.mk p)).symm f.right
  have hf_proj : LeanFormalizations.Quasicategories.simplicialJoinInl T P ≫ f.right =
      leftJoinExtensionsProjection (SSet.const c) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection f
    rw [(adjP.homEquiv T (Under.mk (SSet.const c))).apply_symm_apply (𝟙 T), Category.id_comp] at h
    exact h.symm
  let a := (adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c))).symm
    (iteratedOvercategoryIsoLocal p c).hom
  have ha_right : a.right =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).inv ≫ fX.right :=
    iteratedOvercategoryEquivLocal_symm_apply_right p c T (𝟙 T)
  have h1 : (iteratedOvercategoryIsoLocal p c).hom =
      adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c)) a :=
    ((adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c))).apply_symm_apply _).symm
  rw [← hf_proj, h1, ← Category.assoc,
    LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv]
  have htr : ∀ {r₁ r₂ : K ⟶ X} (hr : r₁ = r₂)
      (b : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj T ⟶ Under.mk r₁),
      adjK.homEquiv T (Under.mk r₁) b ≫ eqToHom (congrArg leftJoinExtensions hr) =
        adjK.homEquiv T (Under.mk r₂) (Under.homMk b.right ((Under.w b).trans hr)) := by
    rintro r₁ r₂ rfl b
    simp only [eqToHom_refl, Category.comp_id]
    apply congrArg (adjK.homEquiv T (Under.mk r₁))
    exact Under.UnderMorphism.ext rfl
  rw [htr (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c)]
  have hrhs : LeanFormalizations.Quasicategories.simplicialJoinInl T P ≫ f.right =
      adjK.homEquiv T (Under.mk p)
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).map
          (LeanFormalizations.Quasicategories.simplicialJoinInl T P) ≫ fX) := by
    rw [adjK.homEquiv_naturality_left,
      (adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P) (Under.mk p)).apply_symm_apply]
  rw [hrhs]
  apply congrArg (adjK.homEquiv T (Under.mk p))
  apply Under.UnderMorphism.ext
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 T ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInr P K) ≫ a.right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInl T P ×ₘ 𝟙 K) ≫ fX.right
  rw [ha_right, ← LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator T P K,
    Category.assoc, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem iteratedOvercategoryIsoLocal_hom_inl {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    (iteratedOvercategoryIsoLocal p c).hom ≫
      leftJoinExtensionsRestrict
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K)
        (overcategoryConeDiagram p c) ≫
      eqToHom (congrArg leftJoinExtensions
        (show LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K ≫
            overcategoryConeDiagram p c =
            SSet.const c ≫ leftJoinExtensionsProjection p from by
          rw [SSet.const_comp]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
          rfl)) =
    LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
      (leftJoinExtensionsProjection p) := by
  let P := (Δ[0] : SSet.{u})
  let π := leftJoinExtensionsProjection p
  let T := leftJoinExtensions (SSet.const c : P ⟶ leftJoinExtensions p)
  let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let adjPK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (LeanFormalizations.Quasicategories.simplicialJoin P K)
  let f := (adjP.homEquiv T (Under.mk (SSet.const c))).symm (𝟙 T)
  let fX := (adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P)
    (Under.mk p)).symm f.right
  have htr : ∀ {r₁ r₂ : P ⟶ X} (hr : r₁ = r₂)
      (a : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight P).obj T ⟶ Under.mk r₁),
      adjP.homEquiv T (Under.mk r₁) a ≫ eqToHom (congrArg leftJoinExtensions hr) =
        adjP.homEquiv T (Under.mk r₂) (Under.homMk a.right ((Under.w a).trans hr)) := by
    rintro r₁ r₂ rfl a
    simp only [eqToHom_refl, Category.comp_id]
    apply congrArg (adjP.homEquiv T (Under.mk r₁))
    exact Under.UnderMorphism.ext rfl
  let a := (adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c))).symm
    (iteratedOvercategoryIsoLocal p c).hom
  have ha_right : a.right =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator T P K).inv ≫ fX.right :=
    iteratedOvercategoryEquivLocal_symm_apply_right p c T (𝟙 T)
  have h1 : (iteratedOvercategoryIsoLocal p c).hom =
      adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c)) a :=
    ((adjPK.homEquiv T (Under.mk (overcategoryConeDiagram p c))).apply_symm_apply _).symm
  have hinl_eq : LeanFormalizations.Quasicategories.simplicialJoinInl P K ≫
      overcategoryConeDiagram p c = SSet.const c ≫ π := by
    rw [SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
    rfl
  rw [h1, ← Category.assoc,
    LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv, htr hinl_eq]
  have hrhs : LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const c) π =
      adjP.homEquiv T (Under.mk (SSet.const c ≫ π)) (f ≫ Under.homMk π rfl) := by
    have h := LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv
      (SSet.const c) π f
    rw [(adjP.homEquiv T (Under.mk (SSet.const c))).apply_symm_apply (𝟙 T), Category.id_comp] at h
    exact h
  rw [hrhs]
  apply congrArg (adjP.homEquiv T (Under.mk (SSet.const c ≫ π)))
  apply Under.UnderMorphism.ext
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 T ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl P K) ≫ a.right =
    f.right ≫ π
  rw [ha_right, ← LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator T P K,
    Category.assoc, Iso.hom_inv_id_assoc]
  have hproj := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection fX
  rw [(adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin T P)
    (Under.mk p)).apply_symm_apply f.right] at hproj
  exact hproj.symm

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedOvercategoryIsoLocal_hom_app_identity {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    (((iteratedOvercategoryIsoLocal p c).hom.app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.pointOvercategoryIdentity c)).right) =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from
            (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 K) ≫
        overcategoryConeDiagram p c := by
  let P := (Δ[0] : SSet.{u})
  let idC := LeanFormalizations.Quasicategories.pointOvercategoryIdentity c
  let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let adjPK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (LeanFormalizations.Quasicategories.simplicialJoin P K)
  have hnat := iteratedOvercategoryEquivLocal_naturality p c (SSet.yonedaEquiv.symm idC) (𝟙 _)
  rw [Category.comp_id] at hnat
  have happ : ((iteratedOvercategoryIsoLocal p c).hom.app (op ⦋0⦌) idC) =
      SSet.yonedaEquiv (iteratedOvercategoryEquivLocal p c P (SSet.yonedaEquiv.symm idC)) := by
    dsimp only [iteratedOvercategoryIsoLocal]
    rw [hnat, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [happ]
  -- Evaluate `(SSet.yonedaEquiv (adjPK.homEquiv P _ a)).right = a.right`!
  have hyon (a : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight
      (LeanFormalizations.Quasicategories.simplicialJoin P K)).obj P ⟶
      Under.mk (overcategoryConeDiagram p c)) :
      (SSet.yonedaEquiv (adjPK.homEquiv P (Under.mk (overcategoryConeDiagram p c)) a)).right =
        a.right := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      a (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
    rw [Equiv.symm_apply_apply] at h
    have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (P, LeanFormalizations.Quasicategories.simplicialJoin P K)) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    have h1 : (SSet.yonedaEquiv (adjPK.homEquiv P (Under.mk (overcategoryConeDiagram p c)) a)).right =
        ((adjPK.homEquiv P (Under.mk (overcategoryConeDiagram p c)) a).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 P))).right := rfl
    rw [h1, h]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (P, LeanFormalizations.Quasicategories.simplicialJoin P K)) ≫ a.right = a.right
    rw [hid, Category.id_comp]
  change (SSet.yonedaEquiv (adjPK.homEquiv P _ _)).right = _
  rw [hyon]
  -- Now identify `((adjK.homEquiv (P ★ P) (Under.mk p)).symm ((adjP.homEquiv P _).symm (yonedaEquiv.symm idC)).right).right`!
  have hidR : ((adjP.homEquiv P (Under.mk (SSet.const c))).symm (SSet.yonedaEquiv.symm idC)).right =
      SSet.const c := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      ((adjP.homEquiv P (Under.mk (SSet.const c))).symm (SSet.yonedaEquiv.symm idC))
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
    rw [(adjP.homEquiv P (Under.mk (SSet.const c))).apply_symm_apply, Equiv.symm_apply_apply] at h
    have h1 : ((SSet.yonedaEquiv.symm idC).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))).right =
        idC.right := by
      have hy : (SSet.yonedaEquiv.symm idC).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)) = idC :=
        SSet.yonedaEquiv_symm_app_id idC
      exact congrArg Under.Hom.right hy
    have h2 : idC.right = SSet.const c :=
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right c
    have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, P)) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    have h3 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, P)) ≫
        ((adjP.homEquiv P (Under.mk (SSet.const c))).symm (SSet.yonedaEquiv.symm idC)).right =
        SSet.const c :=
      h.symm.trans (h1.trans h2)
    rwa [hid, Category.id_comp] at h3
  have hc : adjK.homEquiv P (Under.mk p)
      (Under.homMk (overcategoryConeDiagram p c)
        (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c)) =
      SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply Under.UnderMorphism.ext
    have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      (Under.homMk (overcategoryConeDiagram p c)
        (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p c) :
        (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj P ⟶ Under.mk p)
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
    rw [Equiv.symm_apply_apply] at h
    change ((adjK.homEquiv P (Under.mk p) _).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 P))).right = c.right
    rw [h]
    have hmid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, K)) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id (P, K)
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P, K)) ≫
      overcategoryConeDiagram p c = c.right
    rw [hmid, Category.id_comp, LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
  have hconst : (SSet.const c : LeanFormalizations.Quasicategories.simplicialJoin P P ⟶
      leftJoinExtensions p) =
      stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin P P) ≫
        SSet.const c := (SSet.comp_const _ c).symm
  have hstep : ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin P P) (Under.mk p)).symm
        ((adjP.homEquiv P (Under.mk (SSet.const c))).symm (SSet.yonedaEquiv.symm idC)).right).right =
      ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin P P) (Under.mk p)).symm
        (SSet.const c)).right :=
    congrArg (fun m : LeanFormalizations.Quasicategories.simplicialJoin P P ⟶ leftJoinExtensions p ↦
      ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin P P) (Under.mk p)).symm m).right) hidR
  change (LeanFormalizations.Quasicategories.simplicialJoinAssociator P P K).inv ≫
      ((adjK.homEquiv (LeanFormalizations.Quasicategories.simplicialJoin P P) (Under.mk p)).symm
        ((adjP.homEquiv P (Under.mk (SSet.const c))).symm (SSet.yonedaEquiv.symm idC)).right).right = _
  rw [hstep, hconst, adjK.homEquiv_naturality_left_symm, ← hc,
    (adjK.homEquiv P (Under.mk p)).symm_apply_apply]
  rfl

private def pointOvercategoryIteratedIso {D : SSet.{u}} (y : D _⦋0⦌) :
    leftJoinExtensions (SSet.const (LeanFormalizations.Quasicategories.pointOvercategoryIdentity y) :
      (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) ≅
    leftJoinExtensions (SSet.const y :
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) :=
  iteratedOvercategoryIsoLocal (SSet.const y)
    (LeanFormalizations.Quasicategories.pointOvercategoryIdentity y) ≪≫
    eqToIso (congrArg leftJoinExtensions
      (by
        rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right,
          LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]; rfl))

private theorem pointOvercategoryIteratedIso_hom_inr {D : SSet.{u}} (y : D _⦋0⦌) :
    (pointOvercategoryIteratedIso y).hom ≫
      leftJoinExtensionsRestrict
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])
        (SSet.const y : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) ≫
      eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y)) =
    leftJoinExtensionsProjection
      (SSet.const (LeanFormalizations.Quasicategories.pointOvercategoryIdentity y) :
        (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  have hEq : overcategoryConeDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) idY = SSet.const y := by
    rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right,
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]; rfl
  have hnat : ∀ {r₁ r₂ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D}
      (hr : r₁ = r₂) (h2 : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ r₂ = SSet.const y),
      eqToHom (congrArg leftJoinExtensions hr) ≫
        leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) r₂ ≫
        eqToHom (congrArg leftJoinExtensions h2) =
      leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) r₁ ≫
        eqToHom (congrArg leftJoinExtensions (by rw [hr, h2])) := by
    rintro r₁ r₂ rfl h2; simp
  dsimp only [pointOvercategoryIteratedIso, Iso.trans_hom, eqToIso.hom]
  rw [Category.assoc, hnat hEq (SSet.comp_const _ y)]
  exact iteratedOvercategoryIsoLocal_hom_inr (SSet.const y) idY

private theorem pointOvercategoryIteratedIso_hom_inl {D : SSet.{u}} (y : D _⦋0⦌) :
    (pointOvercategoryIteratedIso y).hom ≫
      leftJoinExtensionsRestrict
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
        (SSet.const y : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) ≫
      eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y)) =
    LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
      (SSet.const (LeanFormalizations.Quasicategories.pointOvercategoryIdentity y) :
        (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) ≫
      eqToHom (congrArg leftJoinExtensions
        ((SSet.const_comp _ _).trans (by
          rw [LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity]))) := by
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  have hEq : overcategoryConeDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) idY = SSet.const y := by
    rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right,
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]; rfl
  have hnat : ∀ {r₁ r₂ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D}
      (hr : r₁ = r₂) (h2 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r₂ = SSet.const y),
      eqToHom (congrArg leftJoinExtensions hr) ≫
        leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) r₂ ≫
        eqToHom (congrArg leftJoinExtensions h2) =
      leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) r₁ ≫
        eqToHom (congrArg leftJoinExtensions (by rw [hr, h2])) := by
    rintro r₁ r₂ rfl h2; simp
  dsimp only [pointOvercategoryIteratedIso, Iso.trans_hom, eqToIso.hom]
  rw [Category.assoc, hnat hEq (SSet.comp_const _ y),
    ← iteratedOvercategoryIsoLocal_hom_inl (SSet.const y) idY, Category.assoc, Category.assoc,
    eqToHom_trans]

/-- The overcategory projection over an initial diagram is an isomorphism. -/
private theorem isIso_simplicialOvercategoryProjection_of_isInitial {E C : SSet.{u}}
    (hE : IsInitial E) (p : E ⟶ C) :
    IsIso (simplicialOvercategoryProjection p) := by
  have hInlIso (T : SSet.{u}) : IsIso (simplicialJoinInl T E) :=
    (simplicialJoinRightUnitIso hE T).isIso_hom
  let invMap : C ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p C).symm
      ⟨inv (simplicialJoinInl C E), hE.hom_ext _ _⟩
  have hRI : invMap ≫ simplicialOvercategoryProjection p = 𝟙 C := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]
  have hLI : simplicialOvercategoryProjection p ≫ invMap = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    apply (cancel_epi (simplicialJoinInl (simplicialOvercategory p) E)).1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    exact (Category.id_comp _).symm.trans (simplicialOvercategoryProjection_homEquiv p (𝟙 _))
  exact ⟨⟨invMap, hLI, hRI⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialOvercategoryIsoShared_restrict {A K D : SSet.{u}}
    (p : K ⟶ D) {q : A ⟶ D} (i : A ⟶ K) (hi : i ≫ p = q) :
    simplicialOvercategoryRestrict i hi ≫ (simplicialOvercategoryIsoShared q).hom =
      (simplicialOvercategoryIsoShared p).hom ≫ leftJoinExtensionsRestrict i p ≫
        eqToHom (congrArg leftJoinExtensions hi) := by
  let U := simplicialOvercategory p
  let adjA := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction A
  let adjK := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  apply (adjA.homEquiv U (Under.mk q)).symm.injective
  apply Under.UnderMorphism.ext
  rw [simplicialOvercategoryIsoShared_homEquiv q (simplicialOvercategoryRestrict i hi)]
  have hL : (simplicialOvercategoryHomEquiv q U (simplicialOvercategoryRestrict i hi)).val =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ i) ≫ (simplicialOvercategoryHomEquiv p U (𝟙 U)).val := by
    simpa [Category.id_comp] using simplicialOvercategoryHomEquiv_restrict i hi (𝟙 U)
  rw [hL, ← simplicialOvercategoryIsoShared_homEquiv p (𝟙 U), Category.id_comp]
  let a := (adjK.homEquiv U (Under.mk p)).symm (simplicialOvercategoryIsoShared p).hom
  have htr : ∀ {r₁ r₂ : A ⟶ D} (hr : r₁ = r₂)
      (b : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight A).obj U ⟶ Under.mk r₁),
      adjA.homEquiv U (Under.mk r₁) b ≫ eqToHom (congrArg leftJoinExtensions hr) =
        adjA.homEquiv U (Under.mk r₂) (Under.homMk b.right ((Under.w b).trans hr)) := by
    rintro r₁ r₂ rfl b
    simp only [eqToHom_refl, Category.comp_id]
    exact congrArg (adjA.homEquiv U (Under.mk r₁)) (Under.UnderMorphism.ext rfl)
  have h1 : (simplicialOvercategoryIsoShared p).hom = adjK.homEquiv U (Under.mk p) a :=
    ((adjK.homEquiv U (Under.mk p)).apply_symm_apply _).symm
  rw [h1, ← Category.assoc, LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv,
    htr hi, (adjA.homEquiv U (Under.mk q)).symm_apply_apply,
    (adjK.homEquiv U (Under.mk p)).symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a quasicategory `D` and vertex `y`, the map
`Hom^R_{D_{/y}}(w, id_y) ⟶ Hom^R_D(π(w), y)` induced by `π : D_{/y} ⟶ D` is a Kan fibration
and a `KanFibrationReplacement` of `SSet.const w_K : Δ[0] ⟶ Hom^R_D(π(w), y)`. -/
private def overcategoryIdMappingProj {D : SSet.{u}} (y : D _⦋0⦌)
    (w : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace w
      (LeanFormalizations.Quasicategories.pointOvercategoryIdentity y) ⟶
    LeanFormalizations.Quasicategories.rightMappingSpace
      ((leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) w) y :=
  let π := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  pullback.lift
    (pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w) ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π ≫
      eqToHom (congrArg leftJoinExtensions
        (by rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity])))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, Category.assoc,
        LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection
          (by dsimp only [π]; rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity]),
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection,
        pullback.condition_assoc, SSet.const_comp])

set_option backward.isDefEq.respectTransparency false in
private theorem fibration_overcategoryIdMappingProj {D : SSet.{u}} [D.Quasicategory] (y : D _⦋0⦌)
    (w : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    Fibration (overcategoryIdMappingProj y w) := by
  let P := (Δ[0] : SSet.{u})
  let π := leftJoinExtensionsProjection (SSet.const y : P ⟶ D)
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  let z := π.app (op ⦋0⦌) w
  let J := LeanFormalizations.Quasicategories.simplicialJoin P P
  let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let iBdy : (boundary.{u} 1 : SSet.{u}) ⟶ J := (boundary.{u} 1).ι ≫ eJ.inv
  have hiMono : Mono iBdy := mono_comp _ _
  -- Show `leftJoinExtensions (iBdy ≫ const y)` is isomorphic to `pullback π π`.
  have hInl : boundaryOneInl ≫ iBdy =
      LeanFormalizations.Quasicategories.simplicialJoinInl P P := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, boundaryOneInl_ι,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  have hInr : boundaryOneInr ≫ iBdy =
      LeanFormalizations.Quasicategories.simplicialJoinInr P P := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, boundaryOneInr_ι,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  let bot0 : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let iBot : bot0 ⟶ P := SSet.Subcomplex.isInitialBot.to P
  let pBot : bot0 ⟶ D := SSet.Subcomplex.isInitialBot.to D
  have hpbBook := isPullback_simplicialOvercategoryRestrict_of_isPushout isPushout_boundaryOne
    (p := (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D))
    (pB := (SSet.const y : P ⟶ D)) (pD := (SSet.const y : P ⟶ D)) (pA := pBot)
    (SSet.comp_const _ y) (SSet.comp_const _ y)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  -- Note `simplicialOvercategoryProjection pBot : simplicialOvercategory pBot ⟶ D` is an iso!
  have : IsIso (simplicialOvercategoryProjection pBot) :=
    isIso_simplicialOvercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot pBot
  -- Transport `hpbBook` to `leftJoinExtensions` via `simplicialOvercategoryIsoShared`.
  let eBdy := simplicialOvercategoryIsoShared (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D)
  let ePt := simplicialOvercategoryIsoShared (SSet.const y : P ⟶ D)
  let rInlShared : leftJoinExtensions (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D) ⟶
      leftJoinExtensions (SSet.const y : P ⟶ D) :=
    leftJoinExtensionsRestrict boundaryOneInl (SSet.const y) ≫
      eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y))
  let rInrShared : leftJoinExtensions (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D) ⟶
      leftJoinExtensions (SSet.const y : P ⟶ D) :=
    leftJoinExtensionsRestrict boundaryOneInr (SSet.const y) ≫
      eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y))
  have hcomm_inl : simplicialOvercategoryRestrict boundaryOneInl (SSet.comp_const _ y) ≫ ePt.hom =
      eBdy.hom ≫ rInlShared :=
    simplicialOvercategoryIsoShared_restrict (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D)
      boundaryOneInl (SSet.comp_const _ y)
  have hcomm_inr : simplicialOvercategoryRestrict boundaryOneInr (SSet.comp_const _ y) ≫ ePt.hom =
      eBdy.hom ≫ rInrShared :=
    simplicialOvercategoryIsoShared_restrict (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D)
      boundaryOneInr (SSet.comp_const _ y)
  have hcomm_bot :
      simplicialOvercategoryRestrict iBot (SSet.Subcomplex.isInitialBot.hom_ext _ _) ≫
        simplicialOvercategoryProjection pBot = ePt.hom ≫ π := by
    rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryIsoShared_projection]
  have hpbShared : IsPullback rInlShared rInrShared π π :=
    hpbBook.of_iso eBdy ePt ePt (asIso (simplicialOvercategoryProjection pBot))
      hcomm_inl hcomm_inr hcomm_bot hcomm_bot
  -- Now compose `pointOvercategoryIteratedIso y` with `leftJoinExtensionsRestrict iBdy (const y)`!
  let resBdy : leftJoinExtensions (SSet.const y : J ⟶ D) ⟶
      leftJoinExtensions (SSet.const y : (boundary.{u} 1 : SSet.{u}) ⟶ D) :=
    leftJoinExtensionsRestrict iBdy (SSet.const y) ≫
      eqToHom (congrArg leftJoinExtensions (SSet.comp_const iBdy y))
  have hRF_resBdy : LeanFormalizations.Quasicategories.rightFibrations resBdy :=
    LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsRestrict_of_mono iBdy _)
      (rlp_of_isIso LeanFormalizations.Quasicategories.rightHornInclusions _)
  let qPair : leftJoinExtensions (SSet.const idY : P ⟶ leftJoinExtensions (SSet.const y : P ⟶ D)) ⟶
      pullback π π :=
    (pointOvercategoryIteratedIso y).hom ≫ resBdy ≫ hpbShared.isoPullback.hom
  have hRF_qPair : LeanFormalizations.Quasicategories.rightFibrations qPair :=
    LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (rlp_of_isIso _ _)
      (LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _ hRF_resBdy (rlp_of_isIso _ _))
  -- Identify the two coordinates of `qPair`!
  have hres_comp : ∀ (m : P ⟶ (boundary.{u} 1 : SSet.{u})) (i : P ⟶ J) (hmi : m ≫ iBdy = i),
      resBdy ≫ (leftJoinExtensionsRestrict m (SSet.const y) ≫
        eqToHom (congrArg leftJoinExtensions (SSet.comp_const m y))) =
      leftJoinExtensionsRestrict i (SSet.const y) ≫
        eqToHom (congrArg leftJoinExtensions (SSet.comp_const i y)) := by
    intro m i hmi
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply Under.UnderMorphism.ext
    have htr : ∀ {K₁ : SSet.{u}} {r₁ r₂ : K₁ ⟶ D} (hr : r₁ = r₂) (u : (leftJoinExtensions r₁) _⦋n⦌),
        ((eqToHom (congrArg leftJoinExtensions hr)).app (op ⦋n⦌) u).right = u.right := by
      rintro K₁ r₁ r₂ rfl u; rfl
    change ((eqToHom (congrArg leftJoinExtensions (SSet.comp_const m y))).app (op ⦋n⦌)
        ((leftJoinExtensionsRestrict m (SSet.const y)).app (op ⦋n⦌)
        ((eqToHom (congrArg leftJoinExtensions (SSet.comp_const iBdy y))).app (op ⦋n⦌)
          ((leftJoinExtensionsRestrict iBdy (SSet.const y)).app (op ⦋n⦌) a)))).right =
      ((eqToHom (congrArg leftJoinExtensions (SSet.comp_const i y))).app (op ⦋n⦌)
        ((leftJoinExtensionsRestrict i (SSet.const y)).app (op ⦋n⦌) a)).right
    rw [htr (SSet.comp_const m y), htr (SSet.comp_const i y)]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ m) ≫
        ((eqToHom (congrArg leftJoinExtensions (SSet.comp_const iBdy y))).app (op ⦋n⦌)
          ((leftJoinExtensionsRestrict iBdy (SSet.const y)).app (op ⦋n⦌) a)).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ i) ≫ a.right
    rw [htr (SSet.comp_const iBdy y)]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ m) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ iBdy) ≫
          a.right = _
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, hmi]
  have hqPair_fst : qPair ≫ pullback.fst π π =
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π ≫
        eqToHom (congrArg leftJoinExtensions ((SSet.const_comp idY π).trans (by
          rw [LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity]))) := by
    dsimp only [qPair]
    rw [Category.assoc, Category.assoc, hpbShared.isoPullback_hom_fst,
      hres_comp boundaryOneInl _ hInl, pointOvercategoryIteratedIso_hom_inl]
  have hqPair_snd : qPair ≫ pullback.snd π π = leftJoinExtensionsProjection (SSet.const idY) := by
    dsimp only [qPair]
    rw [Category.assoc, Category.assoc, hpbShared.isoPullback_hom_snd,
      hres_comp boundaryOneInr _ hInr, pointOvercategoryIteratedIso_hom_inr]
  -- Now show `overcategoryIdMappingProj y w` is the pullback of `qPair` along
  -- `k : rightMappingSpace z y ⟶ pullback π π := pullback.lift (pullback.fst π (const z)) (const w) _`.
  let k : LeanFormalizations.Quasicategories.rightMappingSpace z y ⟶ pullback π π :=
    pullback.lift (pullback.fst π (SSet.const z)) (SSet.const w)
      (by rw [pullback.condition, SSet.comp_const, SSet.const_comp])
  have hpbMap : IsPullback
      (pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w))
      (overcategoryIdMappingProj y w) qPair k := by
    have hcomm : pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w) ≫ qPair =
        overcategoryIdMappingProj y w ≫ k := by
      apply pullback.hom_ext
      · rw [Category.assoc, hqPair_fst, Category.assoc, pullback.lift_fst]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, hqPair_snd, Category.assoc, pullback.lift_snd,
          pullback.condition, SSet.comp_const, SSet.comp_const]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
    have hs_cond : s.fst ≫ leftJoinExtensionsProjection (SSet.const idY) =
        (s.snd ≫ pullback.snd π (SSet.const z)) ≫ SSet.const w := by
      have h := congrArg (· ≫ pullback.snd π π) s.condition
      rw [Category.assoc, hqPair_snd, Category.assoc, pullback.lift_snd] at h
      simpa only [SSet.comp_const] using h
    let l : s.pt ⟶ pullback (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w) :=
      pullback.lift s.fst (s.snd ≫ pullback.snd π (SSet.const z)) hs_cond
    refine ⟨l, pullback.lift_fst _ _ _, ?_, fun {m} hm1 hm2 ↦ ?_⟩
    · dsimp only [PullbackCone.mk_snd]
      apply pullback.hom_ext
      · rw [Category.assoc, show overcategoryIdMappingProj y w ≫ pullback.fst π (SSet.const z) = _ from
          pullback.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst]
        have h := congrArg (· ≫ pullback.fst π π) s.condition
        rw [Category.assoc, hqPair_fst, Category.assoc, pullback.lift_fst] at h
        exact h
      · rw [Category.assoc, show overcategoryIdMappingProj y w ≫ pullback.snd π (SSet.const z) = _ from
          pullback.lift_snd _ _ _, pullback.lift_snd]
    · exact pullback.hom_ext
        (f := leftJoinExtensionsProjection (SSet.const idY)) (g := SSet.const w)
        (k := m) (l := l)
        (by rw [pullback.lift_fst]; exact hm1)
        (by
          rw [pullback.lift_snd, ← hm2, Category.assoc]
          dsimp only [PullbackCone.mk_snd]
          rw [show overcategoryIdMappingProj y w ≫ pullback.snd π (SSet.const z) = _ from
            pullback.lift_snd _ _ _])
  have hRF_map : LeanFormalizations.Quasicategories.rightFibrations (overcategoryIdMappingProj y w) :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback hpbMap hRF_qPair
  have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  exact fibration_of_isRightFibration_of_kanComplex _
    ((isRightFibration_iff_rightFibrations _).2 hRF_map)

/-- View a vertex `w` of `D_{/y}` as a vertex of `rightMappingSpace (π(w)) y`. -/
private def overcategoryVertexToMappingVertex {D : SSet.{u}} (y : D _⦋0⦌)
    (w : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    (LeanFormalizations.Quasicategories.rightMappingSpace
      ((leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) w) y) _⦋0⦌ :=
  let π := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  SSet.yonedaEquiv (pullback.lift (SSet.const w) (𝟙 (Δ[0] : SSet.{u}))
    (by rw [Category.id_comp, SSet.const_comp]))

set_option backward.isDefEq.respectTransparency false in
private def overcategoryIdMappingReplacement {D : SSet.{u}} [D.Quasicategory] (y : D _⦋0⦌)
    (w : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    KanFibrationReplacement
      (SSet.const (overcategoryVertexToMappingVertex y w) :
        (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
          ((leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) w) y) := by
  let P := (Δ[0] : SSet.{u})
  let π := leftJoinExtensionsProjection (SSet.const y : P ⟶ D)
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  let z := π.app (op ⦋0⦌) w
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (leftJoinExtensions (SSet.const y : P ⟶ D)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have : (LeanFormalizations.Quasicategories.rightMappingSpace w idY).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w idY
  have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  -- Construct the canonical vertex `c₁` of `rightMappingSpace w idY` mapping to `w`!
  -- Under `pointOvercategoryIteratedIso y`, a vertex of `leftJoinExtensions (const y : P★P → D)` is
  -- a map `P ★ (P ★ P) ⟶ D` restricting on `P ★ P` to `const y`.
  -- Using `e01 := simplicialJoinStdIso 0 1`, `P ★ (P ★ P) ≅ Δ[2]`, take `stdSimplex.σ (1 : Fin 2) ≫ e₁`
  -- where `e₁ := (simplicialJoinStdIso 0 0).inv ≫ w.right : Δ[1] ⟶ D`!
  let e00 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let e01 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
  let eJoin : LeanFormalizations.Quasicategories.simplicialJoin P
        (LeanFormalizations.Quasicategories.simplicialJoin P P) ≅ Δ[2] :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl P).prod e00) ≪≫ e01
  let e₁ : (Δ[1] : SSet.{u}) ⟶ D := e00.inv ≫ w.right
  let cMap : LeanFormalizations.Quasicategories.simplicialJoin P
      (LeanFormalizations.Quasicategories.simplicialJoin P P) ⟶ D :=
    eJoin.hom ≫ stdSimplex.σ (1 : Fin 2) ≫ e₁
  have hcMap_inr : LeanFormalizations.Quasicategories.simplicialJoinInr P
      (LeanFormalizations.Quasicategories.simplicialJoin P P) ≫ cMap = SSet.const y := by
    have h0 : LeanFormalizations.Quasicategories.simplicialJoinInr P
        (LeanFormalizations.Quasicategories.simplicialJoin P P) ≫ eJoin.hom =
        e00.hom ≫ stdSimplex.δ (0 : Fin 3) := by
      have hprod : ((Iso.refl P).prod e00).hom = 𝟙 P ×ₘ e00.hom := rfl
      dsimp only [eJoin, Iso.trans_hom, Functor.mapIso_hom]
      rw [hprod, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      congr 1; rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
    have hδ0σ1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [CosimplicialObject.δ, CosimplicialObject.σ, CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
      have hterm : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hterm, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> rfl
    have he1_0 : stdSimplex.δ (0 : Fin 2) ≫ e₁ = SSet.const y := by
      dsimp only [e₁]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e00.inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr P P := by
        apply (cancel_mono e00.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [← Category.assoc, hδ0]
      exact Under.w w
    rw [show cMap = eJoin.hom ≫ stdSimplex.σ (1 : Fin 2) ≫ e₁ from rfl, ← Category.assoc, h0,
      Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hδ0σ1, Category.assoc,
      he1_0, SSet.comp_const, SSet.comp_const]
  let cVtxJ : (leftJoinExtensions (SSet.const y :
      LeanFormalizations.Quasicategories.simplicialJoin P P ⟶ D)) _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv _ ⦋0⦌).symm ⟨cMap, hcMap_inr⟩
  let cVtx : (leftJoinExtensions (SSet.const idY : P ⟶ leftJoinExtensions (SSet.const y : P ⟶ D))) _⦋0⦌ :=
    (pointOvercategoryIteratedIso y).inv.app (op ⦋0⦌) cVtxJ
  have hcVtx_restrict : ∀ (m : P ⟶ LeanFormalizations.Quasicategories.simplicialJoin P P)
      (hm : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ m) ≫ cMap = w.right),
      ((leftJoinExtensionsRestrict m (SSet.const y) ≫
        eqToHom (congrArg leftJoinExtensions (SSet.comp_const m y))).app (op ⦋0⦌) cVtxJ) = w := by
    intro m hm
    apply Under.UnderMorphism.ext
    have htr : ∀ {r₁ r₂ : P ⟶ D} (hr : r₁ = r₂) (u : (leftJoinExtensions r₁) _⦋0⦌),
        ((eqToHom (congrArg leftJoinExtensions hr)).app (op ⦋0⦌) u).right = u.right := by
      rintro r₁ r₂ rfl u; rfl
    change ((eqToHom (congrArg leftJoinExtensions (SSet.comp_const m y))).app (op ⦋0⦌)
      ((leftJoinExtensionsRestrict m (SSet.const y)).app (op ⦋0⦌) cVtxJ)).right = w.right
    rw [htr (SSet.comp_const m y)]
    exact hm
  have hm_inr : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInr P P) ≫ cMap = w.right := by
    have h1 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInr P P) ≫ eJoin.hom =
        e00.hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have hprod : ((Iso.refl P).prod e00).hom = 𝟙 P ×ₘ e00.hom := rfl
      dsimp only [eJoin, Iso.trans_hom, Functor.mapIso_hom]
      rw [hprod, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      have hid : 𝟙 P = stdSimplex.map (𝟙 ⦋0⦌) := (stdSimplex.map_id ⦋0⦌).symm
      change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 P ×ₘ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)) ≫ e01.hom = _
      dsimp only [e00, e01]
      rw [hid]
      erw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality]
      congr 1; rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
    have hδ1σ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      rw [CosimplicialObject.δ, CosimplicialObject.σ, ← CategoryTheory.Functor.map_comp,
        ← stdSimplex.map_id]
      congr 1; ext i : 3; fin_cases i <;> rfl
    rw [show cMap = eJoin.hom ≫ stdSimplex.σ (1 : Fin 2) ≫ e₁ from rfl, ← Category.assoc, h1,
      Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hδ1σ1, Category.id_comp]
    dsimp only [e₁]; rw [Iso.hom_inv_id_assoc]
  have hm_inl : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl P P) ≫ cMap = w.right := by
    have h1 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl P P) ≫ eJoin.hom =
        e00.hom ≫ stdSimplex.δ (2 : Fin 3) := by
      have hprod : ((Iso.refl P).prod e00).hom = 𝟙 P ×ₘ e00.hom := rfl
      dsimp only [eJoin, Iso.trans_hom, Functor.mapIso_hom]
      rw [hprod, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      have hid : 𝟙 P = stdSimplex.map (𝟙 ⦋0⦌) := (stdSimplex.map_id ⦋0⦌).symm
      change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 P ×ₘ stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)) ≫ e01.hom = _
      dsimp only [e00, e01]
      rw [hid]
      erw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality]
      congr 1; rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
    have hδ2σ1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      rw [CosimplicialObject.δ, CosimplicialObject.σ, ← CategoryTheory.Functor.map_comp,
        ← stdSimplex.map_id]
      congr 1; ext i : 3; fin_cases i <;> rfl
    rw [show cMap = eJoin.hom ≫ stdSimplex.σ (1 : Fin 2) ≫ e₁ from rfl, ← Category.assoc, h1,
      Category.assoc, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hδ2σ1, Category.id_comp]
    dsimp only [e₁]; rw [Iso.hom_inv_id_assoc]
  have hcProj : (leftJoinExtensionsProjection (SSet.const idY)).app (op ⦋0⦌) cVtx = w := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointOvercategoryIteratedIso_hom_inr y) (op ⦋0⦌)) cVtx
    rw [← h]
    have hinv : (pointOvercategoryIteratedIso y).hom.app (op ⦋0⦌) cVtx = cVtxJ := by
      dsimp only [cVtx]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointOvercategoryIteratedIso y).inv_hom_id (op ⦋0⦌)) cVtxJ
    change ((leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr P P)
        (SSet.const y) ≫ eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y))).app
        (op ⦋0⦌) ((pointOvercategoryIteratedIso y).hom.app (op ⦋0⦌) cVtx)) = w
    rw [hinv]
    exact hcVtx_restrict _ hm_inr
  have hcPost : (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π ≫
      eqToHom (congrArg leftJoinExtensions ((SSet.const_comp idY π).trans (by
        rw [LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity])))).app
      (op ⦋0⦌) cVtx = w := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointOvercategoryIteratedIso_hom_inl y) (op ⦋0⦌)) cVtx
    rw [← h]
    have hinv : (pointOvercategoryIteratedIso y).hom.app (op ⦋0⦌) cVtx = cVtxJ := by
      dsimp only [cVtx]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointOvercategoryIteratedIso y).inv_hom_id (op ⦋0⦌)) cVtxJ
    change ((leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInl P P)
        (SSet.const y) ≫ eqToHom (congrArg leftJoinExtensions (SSet.comp_const _ y))).app
        (op ⦋0⦌) ((pointOvercategoryIteratedIso y).hom.app (op ⦋0⦌) cVtx)) = w
    rw [hinv]
    exact hcVtx_restrict _ hm_inl
  let c1Map : P ⟶ LeanFormalizations.Quasicategories.rightMappingSpace w idY :=
    pullback.lift (SSet.const cVtx) (𝟙 P) (by rw [Category.id_comp, SSet.const_comp, hcProj])
  have hc1_fac : c1Map ≫ overcategoryIdMappingProj y w =
      SSet.const (overcategoryVertexToMappingVertex y w) := by
    have hconst : SSet.const (overcategoryVertexToMappingVertex y w) =
        pullback.lift (SSet.const w) (𝟙 P) (by rw [Category.id_comp, SSet.const_comp]) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [hconst]
    apply pullback.hom_ext
    · rw [Category.assoc, show overcategoryIdMappingProj y w ≫ pullback.fst π (SSet.const z) = _ from
        pullback.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst,
        SSet.const_comp, hcPost, pullback.lift_fst]
    · rw [Category.assoc, show overcategoryIdMappingProj y w ≫ pullback.snd π (SSet.const z) = _ from
        pullback.lift_snd _ _ _, pullback.lift_snd, pullback.lift_snd]
  -- Since `idY` is final in `D_{/y}`, `rightMappingSpace w idY` is contractible, so `c1Map` has a
  -- simplicial homotopy inverse!
  have hrlpTerm : (monomorphisms SSet.{u}).rlp
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace w idY)) := by
    rw [SSet.rlp_monomorphisms]
    exact LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isFinal w idY
      (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y)
  have hrlpPt : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.rightMappingSpace w idY)) := by
    let eT : ⊤_ SSet.{u} ≅ P := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hEq : stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.rightMappingSpace w idY) =
        terminal.from _ ≫ eT.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlpTerm (rlp_of_isIso (monomorphisms _) _)
  have hPtWeq : HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.rightMappingSpace w idY)) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlpPt
  have hc1Weq : HasSimplicialHomotopyInverse c1Map :=
    hasSimplicialHomotopyInverse_of_comp_right hPtWeq
      (by
        rw [stdSimplex.isTerminalObj₀.hom_ext (c1Map ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 P)]
        exact hasSimplicialHomotopyInverse_of_isIso _)
  exact
    { obj := LeanFormalizations.Quasicategories.rightMappingSpace w idY
      i := c1Map
      p := overcategoryIdMappingProj y w
      fac := hc1_fac
      fibration := fibration_overcategoryIdMappingProj y w
      hasSimplicialHomotopyInverse := hc1Weq }

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the fiber product `D_{/y} ×_D D_{/y}` of the point overcategory projection `π : D_{/y} ⟶ D`
with itself, the mapping space from any vertex `w = (w₁, w₂)` to the diagonal vertex `(id_y, id_y)`
is strictly isomorphic to the pullback of the two Kan fibration replacements over `Map_D(π(w₁), y)`. -/
private theorem rightMappingSpace_selfDiagonal_iso {D : SSet.{u}} [D.Quasicategory]
    (y : D _⦋0⦌)
    (w : (pullback (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))) _⦋0⦌) :
    let π := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
    let vDiag : (pullback π π) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const idY) (SSet.const idY) rfl)
    let w₁ := (pullback.fst π π).app (op ⦋0⦌) w
    let w₂ := (pullback.snd π π).app (op ⦋0⦌) w
    let hz : π.app (op ⦋0⦌) w₂ = π.app (op ⦋0⦌) w₁ :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := π))
        (op ⦋0⦌)) w).symm
    Nonempty (LeanFormalizations.Quasicategories.rightMappingSpace w vDiag ≅
      pullback (overcategoryIdMappingProj y w₁)
        (overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz]))) := by
  intro π idY vDiag w₁ w₂ hz
  have hvDiag_fst : (pullback.fst π π).app (op ⦋0⦌) vDiag = idY := by
    change (pullback.fst π π).app (op ⦋0⦌) (SSet.yonedaEquiv _) = idY
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hvDiag_snd : (pullback.snd π π).app (op ⦋0⦌) vDiag = idY := by
    change (pullback.snd π π).app (op ⦋0⦌) (SSet.yonedaEquiv _) = idY
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  let z := π.app (op ⦋0⦌) w₁
  let P := (Δ[0] : SSet.{u})
  let p1 : LeanFormalizations.Quasicategories.rightMappingSpace w vDiag ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace w₁ idY :=
    pullback.lift
      (pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag)
          (pullback.fst π π) ≫
        eqToHom (congrArg leftJoinExtensions (by rw [SSet.const_comp, hvDiag_fst])))
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc,
          LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection
            (by rw [SSet.const_comp, hvDiag_fst]),
          LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection,
          pullback.condition_assoc, SSet.const_comp])
  let p2 : LeanFormalizations.Quasicategories.rightMappingSpace w vDiag ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace w₂ idY :=
    pullback.lift
      (pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag)
          (pullback.snd π π) ≫
        eqToHom (congrArg leftJoinExtensions (by rw [SSet.const_comp, hvDiag_snd])))
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc,
          LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection
            (by rw [SSet.const_comp, hvDiag_snd]),
          LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection,
          pullback.condition_assoc, SSet.const_comp])
  have hcomm : p1 ≫ overcategoryIdMappingProj y w₁ =
      p2 ≫ overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz]) := by
    have hfstEq : p1 ≫ overcategoryIdMappingProj y w₁ ≫ pullback.fst π (SSet.const z) =
        p2 ≫ (overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz] :
          LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) w₂) y =
          LeanFormalizations.Quasicategories.rightMappingSpace z y)) ≫
          pullback.fst π (SSet.const z) := by
      have heqFst : ∀ {z₂ : D _⦋0⦌} (hzz : z₂ = z),
          eqToHom (by rw [hzz] :
            LeanFormalizations.Quasicategories.rightMappingSpace z₂ y =
            LeanFormalizations.Quasicategories.rightMappingSpace z y) ≫
          pullback.fst π (SSet.const z) =
          pullback.fst π (SSet.const z₂) := by
        rintro z₂ rfl; simp only [eqToHom_refl, Category.id_comp]
      rw [Category.assoc, heqFst hz]
      rw [show overcategoryIdMappingProj y w₁ ≫ pullback.fst π (SSet.const z) = _ from
        pullback.lift_fst _ _ _,
        show overcategoryIdMappingProj y w₂ ≫ pullback.fst π (SSet.const (π.app (op ⦋0⦌) w₂)) = _ from
        pullback.lift_fst _ _ _,
        ← Category.assoc p1, ← Category.assoc p2,
        show p1 ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w₁) = _ from
        pullback.lift_fst _ _ _,
        show p2 ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w₂) = _ from
        pullback.lift_fst _ _ _]
      rw [Category.assoc (pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w)),
        Category.assoc (pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w))]
      refine congrArg (pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫ ·) ?_
      let U := leftJoinExtensions (SSet.const vDiag : P ⟶ pullback π π)
      let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
      apply (adjP.homEquiv U (Under.mk (SSet.const y : P ⟶ D))).symm.injective
      apply Under.UnderMorphism.ext
      have htr : ∀ {X : SSet.{u}} {r₁ r₂ : P ⟶ X} (hr : r₁ = r₂)
          (x : U ⟶ leftJoinExtensions r₁),
          ((adjP.homEquiv U (Under.mk r₂)).symm (x ≫ eqToHom (congrArg leftJoinExtensions hr))).right =
          ((adjP.homEquiv U (Under.mk r₁)).symm x).right := by
        rintro X r₁ r₂ rfl x; simp only [eqToHom_refl, Category.comp_id]
      have hpost (f : pullback π π ⟶ leftJoinExtensions (SSet.const y : P ⟶ D))
          (hf : (SSet.const vDiag : P ⟶ pullback π π) ≫ f = SSet.const idY)
          (hπ : (SSet.const idY : P ⟶ leftJoinExtensions (SSet.const y : P ⟶ D)) ≫ π = SSet.const y) :
          ((adjP.homEquiv U (Under.mk (SSet.const y : P ⟶ D))).symm
            ((LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f ≫
              eqToHom (congrArg leftJoinExtensions hf)) ≫
              LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π ≫
              eqToHom (congrArg leftJoinExtensions hπ))).right =
          ((adjP.homEquiv U (Under.mk (SSet.const vDiag))).symm (𝟙 U)).right ≫ (f ≫ π) := by
        rw [← Category.assoc, htr hπ]
        let m1 := LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f ≫
          eqToHom (congrArg leftJoinExtensions hf)
        let a1 := (adjP.homEquiv U (Under.mk (SSet.const idY))).symm m1
        have hpc1 : m1 ≫ LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π =
            adjP.homEquiv U (Under.mk (SSet.const idY ≫ π)) (a1 ≫ Under.homMk π rfl) := by
          rw [← LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv,
            (adjP.homEquiv U (Under.mk (SSet.const idY))).apply_symm_apply]
        rw [hpc1, (adjP.homEquiv U (Under.mk (SSet.const idY ≫ π))).symm_apply_apply]
        change a1.right ≫ π = _
        have ha1 : a1.right = ((adjP.homEquiv U (Under.mk (SSet.const vDiag))).symm (𝟙 U)).right ≫ f := by
          dsimp only [a1, m1]
          rw [htr hf]
          let a0 := (adjP.homEquiv U (Under.mk (SSet.const vDiag))).symm (𝟙 U)
          have hpc0 : LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f =
              adjP.homEquiv U (Under.mk (SSet.const vDiag ≫ f)) (a0 ≫ Under.homMk f rfl) := by
            have h := LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv
              (SSet.const vDiag) f a0
            rw [(adjP.homEquiv U (Under.mk (SSet.const vDiag))).apply_symm_apply (𝟙 U),
              Category.id_comp] at h
            exact h
          rw [hpc0, (adjP.homEquiv U (Under.mk (SSet.const vDiag ≫ f))).symm_apply_apply]
          rfl
        rw [ha1, Category.assoc]
      have hL := hpost (pullback.fst π π) (by rw [SSet.const_comp, hvDiag_fst])
        (by dsimp only [π]; rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity])
      have hR := hpost (pullback.snd π π) (by rw [SSet.const_comp, hvDiag_snd])
        (by dsimp only [π]; rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity])
      exact hL.trans ((congrArg (_ ≫ ·) (pullback.condition (f := π) (g := π))).trans hR.symm)
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; exact hfstEq
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Prove `PullbackCone.mk p1 p2 hcomm` is a limit cone using `rightMappingSpaceHomEquiv`!
  refine ⟨(IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk p1 p2 hcomm) fun s ↦ ?_)).isoPullback⟩
  let e1 := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w₁ idY s.fst
  let e2 := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w₂ idY s.snd
  have he12 : e1.val ≫ π = e2.val ≫ π := by
    have hcond := congrArg (fun g ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
        s.pt z y g).val) s.condition
    have hproj_val (u : (leftJoinExtensions (SSet.const y : P ⟶ D)) _⦋0⦌)
        (g : s.pt ⟶ LeanFormalizations.Quasicategories.rightMappingSpace u idY) :
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt
          (π.app (op ⦋0⦌) u) y (g ≫ overcategoryIdMappingProj y u)).val =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt u idY g).val ≫ π := by
      let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
      have htr : ∀ {r₁ r₂ : P ⟶ D} (hr : r₁ = r₂)
          (x : s.pt ⟶ leftJoinExtensions r₁),
          ((adjP.homEquiv s.pt (Under.mk r₂)).symm (x ≫ eqToHom (congrArg leftJoinExtensions hr))).right =
          ((adjP.homEquiv s.pt (Under.mk r₁)).symm x).right := by
        rintro r₁ r₂ rfl x; simp only [eqToHom_refl, Category.comp_id]
      change ((adjP.homEquiv s.pt (Under.mk (SSet.const y : P ⟶ D))).symm
        ((g ≫ overcategoryIdMappingProj y u) ≫ pullback.fst π (SSet.const (π.app (op ⦋0⦌) u)))).right = _
      rw [Category.assoc, show overcategoryIdMappingProj y u ≫ pullback.fst π _ = _ from
        pullback.lift_fst _ _ _, ← Category.assoc, ← Category.assoc,
        htr (by rw [SSet.const_comp, LeanFormalizations.Quasicategories.leftJoinExtensionsProjection_app_identity])]
      let a := (adjP.homEquiv s.pt (Under.mk (SSet.const idY))).symm
        (g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const u))
      have hpc : (g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const u)) ≫
          LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const idY) π =
          adjP.homEquiv s.pt (Under.mk (SSet.const idY ≫ π)) (a ≫ Under.homMk π rfl) := by
        rw [← LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv,
          (adjP.homEquiv s.pt (Under.mk (SSet.const idY))).apply_symm_apply]
      rw [hpc, (adjP.homEquiv s.pt (Under.mk (SSet.const idY ≫ π))).symm_apply_apply]
      rfl
    have htr_map : ∀ {z₂ : D _⦋0⦌} (hzz : z₂ = z)
        (g : s.pt ⟶ LeanFormalizations.Quasicategories.rightMappingSpace z₂ y),
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt z y
          (g ≫ eqToHom (by rw [hzz]))).val =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt z₂ y g).val := by
      rintro z₂ rfl g; simp only [eqToHom_refl, Category.comp_id]
    rw [hproj_val w₁ s.fst, ← Category.assoc, htr_map hz, hproj_val w₂ s.snd] at hcond
    exact hcond
  let liftMap : LeanFormalizations.Quasicategories.simplicialJoin s.pt P ⟶ pullback π π :=
    pullback.lift e1.val e2.val he12
  have hLift_inl : LeanFormalizations.Quasicategories.simplicialJoinInl s.pt P ≫ liftMap =
      SSet.const w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, e1.property.1, SSet.const_comp]
    · rw [Category.assoc, pullback.lift_snd, e2.property.1, SSet.const_comp]
  have hLift_inr : LeanFormalizations.Quasicategories.simplicialJoinInr s.pt P ≫ liftMap =
      SSet.const vDiag := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, e1.property.2, SSet.const_comp, hvDiag_fst]
    · rw [Category.assoc, pullback.lift_snd, e2.property.2, SSet.const_comp, hvDiag_snd]
  let m := (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w vDiag).symm
    ⟨liftMap, hLift_inl, hLift_inr⟩
  have hm_val (f : pullback π π ⟶ leftJoinExtensions (SSet.const y : P ⟶ D))
      (u : (leftJoinExtensions (SSet.const y : P ⟶ D)) _⦋0⦌)
      (hf : SSet.const vDiag ≫ f = SSet.const idY)
      (p_f : LeanFormalizations.Quasicategories.rightMappingSpace w vDiag ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace u idY)
      (hp_f : p_f ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const u) =
        pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f ≫
        eqToHom (congrArg leftJoinExtensions hf))
      (g : s.pt ⟶ LeanFormalizations.Quasicategories.rightMappingSpace w vDiag) :
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt u idY (g ≫ p_f)).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w vDiag g).val ≫ f := by
    let adjP := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P
    have htr : ∀ {r₁ r₂ : P ⟶ leftJoinExtensions (SSet.const y : P ⟶ D)} (hr : r₁ = r₂)
        (x : s.pt ⟶ leftJoinExtensions r₁),
        ((adjP.homEquiv s.pt (Under.mk r₂)).symm (x ≫ eqToHom (congrArg leftJoinExtensions hr))).right =
        ((adjP.homEquiv s.pt (Under.mk r₁)).symm x).right := by
      rintro r₁ r₂ rfl x; simp only [eqToHom_refl, Category.comp_id]
    have h1 : (g ≫ p_f) ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const u) =
        ((g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w)) ≫
          LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f) ≫
        eqToHom (congrArg leftJoinExtensions hf) := by
      rw [Category.assoc g p_f, hp_f, ← Category.assoc, ← Category.assoc]
    change ((adjP.homEquiv s.pt (Under.mk (SSet.const idY))).symm
      ((g ≫ p_f) ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const u))).right = _
    rw [h1, htr hf]
    let a := (adjP.homEquiv s.pt (Under.mk (SSet.const vDiag))).symm
      (g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w))
    have hpc : (g ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w)) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag) f =
        adjP.homEquiv s.pt (Under.mk (SSet.const vDiag ≫ f)) (a ≫ Under.homMk f rfl) := by
      rw [← LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv,
        (adjP.homEquiv s.pt (Under.mk (SSet.const vDiag))).apply_symm_apply]
    rw [hpc, (adjP.homEquiv s.pt (Under.mk (SSet.const vDiag ≫ f))).symm_apply_apply]
    rfl
  have hf1 : (SSet.const vDiag : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst π π = SSet.const idY := by
    rw [SSet.const_comp, hvDiag_fst]
  have hf2 : (SSet.const vDiag : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.snd π π = SSet.const idY := by
    rw [SSet.const_comp, hvDiag_snd]
  have hp1 : p1 ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w₁) =
      pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag)
          (pullback.fst π π) ≫ eqToHom (congrArg leftJoinExtensions hf1) :=
    pullback.lift_fst _ _ _
  have hp2 : p2 ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const idY)) (SSet.const w₂) =
      pullback.fst (leftJoinExtensionsProjection (SSet.const vDiag)) (SSet.const w) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const vDiag)
          (pullback.snd π π) ≫ eqToHom (congrArg leftJoinExtensions hf2) :=
    pullback.lift_fst _ _ _
  have hm_eq : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w vDiag m).val =
      liftMap :=
    congrArg Subtype.val
      ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w vDiag).apply_symm_apply
        ⟨liftMap, hLift_inl, hLift_inr⟩)
  refine ⟨m, ?_, ?_, fun {m'} hm₁ hm₂ ↦ ?_⟩
  · rw [PullbackCone.mk_fst]
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w₁ idY).injective
    apply Subtype.ext
    rw [hm_val (pullback.fst π π) w₁ hf1 p1 hp1 m, hm_eq]
    exact pullback.lift_fst _ _ _
  · rw [PullbackCone.mk_snd]
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w₂ idY).injective
    apply Subtype.ext
    rw [hm_val (pullback.snd π π) w₂ hf2 p2 hp2 m, hm_eq]
    exact pullback.lift_snd _ _ _
  · rw [PullbackCone.mk_fst] at hm₁
    rw [PullbackCone.mk_snd] at hm₂
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv s.pt w vDiag).injective
    apply Subtype.ext
    rw [hm_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hm_val (pullback.fst π π) w₁ hf1 p1 hp1 m', hm₁]
    · rw [pullback.lift_snd, ← hm_val (pullback.snd π π) w₂ hf2 p2 hp2 m', hm₂]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the fiber product `D_{/y} ×_D D_{/y}` of the point overcategory projection `π : D_{/y} ⟶ D`
with itself, the diagonal vertex `(id_y, id_y)` is `(k - 1)`-truncated if and only if `y` is
`k`-truncated in `D` (for `k ≥ -1`). -/
private theorem isTruncatedObject_selfDiagonal_iff {D : SSet.{u}} [D.Quasicategory]
    (y : D _⦋0⦌) {k : ℤ} (hk : -1 ≤ k) :
    let π := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
    let vDiag : (pullback π π) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const idY) (SSet.const idY) rfl)
    let : (pullback π π).Quasicategory :=
      have : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
        LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
      have hRF_snd : LeanFormalizations.Quasicategories.rightFibrations (pullback.snd π π) :=
        LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
          (IsPullback.of_hasPullback π π)
          (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
      have : InnerFibration (pullback.snd π π) :=
        (innerFibration_iff _).2
          (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hRF_snd)
      SSet.quasicategory_of_innerFibration (pullback.snd π π)
    IsTruncatedObject k y ↔ IsTruncatedObject (k - 1) vDiag := by
  intro π idY vDiag _
  have : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have hMapIso := fun w ↦ rightMappingSpace_selfDiagonal_iso y w
  -- Step 2: For any `w = (w₁, w₂)` over `z`, `IsHomotopyTruncated (k - 1) (rightMappingSpace w vDiag)`
  -- iff `IsHomotopyTruncated (k - 1) (rightMappingSpace (X := rightMappingSpace z y) w₂_K w₁_K)`.
  have hFiberIff (w : (pullback π π) _⦋0⦌) :
      let w₁ := (pullback.fst π π).app (op ⦋0⦌) w
      let w₂ := (pullback.snd π π).app (op ⦋0⦌) w
      let z := π.app (op ⦋0⦌) w₁
      let hz : π.app (op ⦋0⦌) w₂ = z :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := π))
          (op ⦋0⦌)) w).symm
      let w₁K := overcategoryVertexToMappingVertex y w₁
      let w₂K : (LeanFormalizations.Quasicategories.rightMappingSpace z y) _⦋0⦌ :=
        (eqToHom (by rw [hz] :
          LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) w₂) y =
          LeanFormalizations.Quasicategories.rightMappingSpace z y)).app (op ⦋0⦌)
          (overcategoryVertexToMappingVertex y w₂)
      IsHomotopyTruncated (k - 1) (LeanFormalizations.Quasicategories.rightMappingSpace w vDiag) ↔
        IsHomotopyTruncated (k - 1) (LeanFormalizations.Quasicategories.rightMappingSpace w₂K w₁K) := by
    intro w₁ w₂ z hz w₁K w₂K
    obtain ⟨ePb⟩ := hMapIso w
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
    have : (LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) w₂) y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ y
    have : (LeanFormalizations.Quasicategories.rightMappingSpace w₁ idY).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w₁ idY
    have : (LeanFormalizations.Quasicategories.rightMappingSpace w₂ idY).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w₂ idY
    have : (LeanFormalizations.Quasicategories.rightMappingSpace w vDiag).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w vDiag
    let R₁ := overcategoryIdMappingReplacement y w₁
    let R₂ := overcategoryIdMappingReplacement y w₂
    let : Fibration (overcategoryIdMappingProj y w₁) := fibration_overcategoryIdMappingProj y w₁
    have hPbEq : HasSimplicialHomotopyInverse
        (pullback.map (overcategoryIdMappingProj y w₁) (SSet.const w₂K)
          (overcategoryIdMappingProj y w₁) (overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz]))
          (𝟙 _) R₂.i (𝟙 _) (by simp)
          (by
            rw [Category.comp_id, ← Category.assoc]
            change SSet.const w₂K = (R₂.i ≫ R₂.p) ≫ eqToHom _
            rw [R₂.fac]
            exact (SSet.const_comp (overcategoryVertexToMappingVertex y w₂)
              (eqToHom (by rw [hz] :
                LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) w₂) y =
                LeanFormalizations.Quasicategories.rightMappingSpace z y))).symm)) :=
      hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
        (p := overcategoryIdMappingProj y w₁) (t := SSet.const w₂K)
        (p' := overcategoryIdMappingProj y w₁) (t' := overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz]))
        R₂.i (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id, ← Category.assoc]
          change (R₂.i ≫ R₂.p) ≫ eqToHom _ = SSet.const w₂K
          rw [R₂.fac]
          exact SSet.const_comp (overcategoryVertexToMappingVertex y w₂)
            (eqToHom (by rw [hz] :
              LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) w₂) y =
              LeanFormalizations.Quasicategories.rightMappingSpace z y)))
        (by simp)
        R₂.hasSimplicialHomotopyInverse (hasSimplicialHomotopyInverse_of_isIso _)
        (hasSimplicialHomotopyInverse_of_isIso _)
    have : (pullback (overcategoryIdMappingProj y w₁) (SSet.const w₂K)).KanComplex :=
      kanComplex_vertexFiber (overcategoryIdMappingProj y w₁) w₂K
    have : (pullback (overcategoryIdMappingProj y w₁)
        (overcategoryIdMappingProj y w₂ ≫ eqToHom (by rw [hz]))).KanComplex :=
      kanComplex_of_iso ePb.symm
    have h1 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso ePb.hom) (k - 1)
    have h2 := isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hPbEq (k - 1)
    have h3 := isHomotopyTruncated_vertexFiber_iff_of_replacement R₁
      (kanPointOvercategoryReplacement w₁K) w₂K (k - 1)
    exact h1.trans (h2.symm.trans h3)
  -- Step 3: Put everything together!
  constructor
  · intro hy w
    have : (LeanFormalizations.Quasicategories.rightMappingSpace w vDiag).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w vDiag
    have hSh := (hFiberIff w).2 (by
      let w₁ := (pullback.fst π π).app (op ⦋0⦌) w
      let w₂ := (pullback.snd π π).app (op ⦋0⦌) w
      let z := π.app (op ⦋0⦌) w₁
      have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
      have hzK : IsHomotopyTruncated k (LeanFormalizations.Quasicategories.rightMappingSpace z y) :=
        (isHomotopyTruncated_iff_of_geometricWeakEquivalence
          (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso z y).hom) k).1 (hy z)
      have hObj := (isHomotopyTruncated_iff_forall_isTruncatedObject hk).1 hzK
        (overcategoryVertexToMappingVertex y w₁)
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom) (k - 1)).1
        (hObj _))
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso w vDiag).hom) (k - 1)).2 hSh
  · intro hvDiag z
    have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
    refine (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso z y).hom) k).2 ?_
    rw [isHomotopyTruncated_iff_forall_isTruncatedObject hk]
    intro u₁ u₂
    -- Lift `u₁, u₂ : (rightMappingSpace z y) _⦋0⦌` to a vertex `w` of `pullback π π`!
    let w₁ := (pullback.fst π (SSet.const z)).app (op ⦋0⦌) u₁
    let w₂ := (pullback.fst π (SSet.const z)).app (op ⦋0⦌) u₂
    have hproj_z (u : (LeanFormalizations.Quasicategories.rightMappingSpace z y) _⦋0⦌) :
        π.app (op ⦋0⦌) ((pullback.fst π (SSet.const z)).app (op ⦋0⦌) u) = z := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := π) (g := SSet.const z)) (op ⦋0⦌)) u
      have hc : ((pullback.snd π (SSet.const z) ≫ SSet.const z).app (op ⦋0⦌) u) = z := by
        change (SSet.const z).app (op ⦋0⦌) ((pullback.snd π (SSet.const z)).app (op ⦋0⦌) u) = z
        simp [SSet.const_app]
      exact h.trans hc
    have hw₁ : π.app (op ⦋0⦌) w₁ = z := hproj_z u₁
    have hw₂ : π.app (op ⦋0⦌) w₂ = z := hproj_z u₂
    let w : (pullback π π) _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.const w₁) (SSet.const w₂) (by rw [SSet.const_comp, SSet.const_comp, hw₁, hw₂]))
    have hwfst : (pullback.fst π π).app (op ⦋0⦌) w = w₁ := by
      change (pullback.fst π π).app (op ⦋0⦌) (SSet.yonedaEquiv _) = w₁
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hwsnd : (pullback.snd π π).app (op ⦋0⦌) w = w₂ := by
      change (pullback.snd π π).app (op ⦋0⦌) (SSet.yonedaEquiv _) = w₂
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
    have hu_rec (u : (LeanFormalizations.Quasicategories.rightMappingSpace z y) _⦋0⦌) :
        let wu := (pullback.fst π (SSet.const z)).app (op ⦋0⦌) u
        let hwu : π.app (op ⦋0⦌) wu = z := hproj_z u
        (eqToHom (by rw [hwu] :
          LeanFormalizations.Quasicategories.rightMappingSpace (π.app (op ⦋0⦌) wu) y =
          LeanFormalizations.Quasicategories.rightMappingSpace z y)).app (op ⦋0⦌)
          (overcategoryVertexToMappingVertex y wu) = u := by
      intro wu hwu
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · have heqFst : ∀ {z₂ : D _⦋0⦌} (hzz : z₂ = z),
            eqToHom (by rw [hzz] :
              LeanFormalizations.Quasicategories.rightMappingSpace z₂ y =
              LeanFormalizations.Quasicategories.rightMappingSpace z y) ≫
            pullback.fst π (SSet.const z) =
            pullback.fst π (SSet.const z₂) := by
          rintro z₂ rfl; simp only [eqToHom_refl, Category.id_comp]
        rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, heqFst hwu]
        change (SSet.yonedaEquiv.symm (overcategoryVertexToMappingVertex y wu)) ≫
          pullback.fst π (SSet.const (π.app (op ⦋0⦌) wu)) = _
        dsimp only [overcategoryVertexToMappingVertex]
        rw [Equiv.symm_apply_apply, pullback.lift_fst, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hwTrunc : IsHomotopyTruncated (k - 1)
        (LeanFormalizations.Quasicategories.rightMappingSpace w vDiag) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso w vDiag).hom) (k - 1)).1
        (hvDiag w)
    have hSh := (hFiberIff w).1 hwTrunc
    -- Transport along the equality `π(fst w) = z`!
    have hπ1 : π.app (op ⦋0⦌) ((pullback.fst π π).app (op ⦋0⦌) w) = z := by rw [hwfst, hw₁]
    have hπ21 : π.app (op ⦋0⦌) ((pullback.snd π π).app (op ⦋0⦌) w) =
        π.app (op ⦋0⦌) ((pullback.fst π π).app (op ⦋0⦌) w) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := π) (g := π)) (op ⦋0⦌)) w).symm
    let eZ : LeanFormalizations.Quasicategories.rightMappingSpace
        (π.app (op ⦋0⦌) ((pullback.fst π π).app (op ⦋0⦌) w)) y ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace z y :=
      eqToHom (by rw [hπ1])
    let e21 : LeanFormalizations.Quasicategories.rightMappingSpace
        (π.app (op ⦋0⦌) ((pullback.snd π π).app (op ⦋0⦌) w)) y ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace
        (π.app (op ⦋0⦌) ((pullback.fst π π).app (op ⦋0⦌) w)) y :=
      eqToHom (by rw [hπ21])
    have heZ₁ : eZ.app (op ⦋0⦌)
        (overcategoryVertexToMappingVertex y ((pullback.fst π π).app (op ⦋0⦌) w)) = u₁ := by
      have h := hu_rec u₁
      dsimp only [eZ]
      generalize hq : (pullback.fst π π).app (op ⦋0⦌) w = a at hwfst hπ1 ⊢
      subst hwfst
      exact h
    have heZ₂ : eZ.app (op ⦋0⦌)
        (e21.app (op ⦋0⦌)
          (overcategoryVertexToMappingVertex y ((pullback.snd π π).app (op ⦋0⦌) w))) = u₂ := by
      have h := hu_rec u₂
      change ((e21 ≫ eZ).app (op ⦋0⦌) _) = u₂
      rw [show e21 ≫ eZ = eqToHom (by rw [hwsnd, hw₂] :
          LeanFormalizations.Quasicategories.rightMappingSpace
            (π.app (op ⦋0⦌) ((pullback.snd π π).app (op ⦋0⦌) w)) y =
          LeanFormalizations.Quasicategories.rightMappingSpace z y) from eqToHom_trans _ _]
      generalize hq : (pullback.snd π π).app (op ⦋0⦌) w = a at hwsnd ⊢
      subst hwsnd
      exact h
    have hTransport : ∀ {z₁ : D _⦋0⦌} (hz1 : z₁ = z)
        (a b : (LeanFormalizations.Quasicategories.rightMappingSpace z₁ y) _⦋0⦌),
        IsHomotopyTruncated (k - 1) (LeanFormalizations.Quasicategories.rightMappingSpace a b) →
        IsHomotopyTruncated (k - 1) (LeanFormalizations.Quasicategories.rightMappingSpace
          ((eqToHom (by rw [hz1] :
            LeanFormalizations.Quasicategories.rightMappingSpace z₁ y =
            LeanFormalizations.Quasicategories.rightMappingSpace z y)).app (op ⦋0⦌) a)
          ((eqToHom (by rw [hz1] :
            LeanFormalizations.Quasicategories.rightMappingSpace z₁ y =
            LeanFormalizations.Quasicategories.rightMappingSpace z y)).app (op ⦋0⦌) b)) := by
      rintro z₁ rfl a b h; exact h
    have hTrans : IsHomotopyTruncated (k - 1)
        (LeanFormalizations.Quasicategories.rightMappingSpace u₂ u₁) := by
      have hmap := hTransport hπ1
        (e21.app (op ⦋0⦌) (overcategoryVertexToMappingVertex y ((pullback.snd π π).app (op ⦋0⦌) w)))
        (overcategoryVertexToMappingVertex y ((pullback.fst π π).app (op ⦋0⦌) w)) hSh
      change IsHomotopyTruncated (k - 1) (LeanFormalizations.Quasicategories.rightMappingSpace
        (eZ.app (op ⦋0⦌) (e21.app (op ⦋0⦌)
          (overcategoryVertexToMappingVertex y ((pullback.snd π π).app (op ⦋0⦌) w))))
        (eZ.app (op ⦋0⦌)
          (overcategoryVertexToMappingVertex y ((pullback.fst π π).app (op ⦋0⦌) w)))) at hmap
      rwa [heZ₁, heZ₂] at hmap
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso u₂ u₁).hom) (k - 1)).2 hTrans

/-- The symmetric cospan `c → d ← c` on `Λ[2, 2]` with both legs equal to `f : c → d`. -/
@[expose] def cospanDiag {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    (Λ[2, 2] : SSet.{u}) ⟶ C :=
  SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm f.edge) rfl

@[reassoc (attr := simp)]
theorem horn₂₂_ι₀₂_comp_cospanDiag {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    SSet.horn₂₂.ι₀₂ ≫ cospanDiag f = SSet.yonedaEquiv.symm f.edge :=
  SSet.horn₂₂.isPushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem horn₂₂_ι₁₂_comp_cospanDiag {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    SSet.horn₂₂.ι₁₂ ≫ cospanDiag f = SSet.yonedaEquiv.symm f.edge :=
  SSet.horn₂₂.isPushout.inr_desc _ _ _

/-- The canonical diagonal cone `Δ[0] ★ Λ[2, 2] ⟶ C` over `cospanDiag f`, with apex `c` and
both triangles given by the degenerate 2-simplex `σ₀(f)`. -/
@[expose] def selfPullbackCone {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ C :=
  LeanFormalizations.Quasicategories.isPushout_cospanCone.desc
    (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge)
    (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge) rfl

set_option backward.isDefEq.respectTransparency false in
theorem simplicialJoinInr_selfPullbackCone {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ selfPullbackCone f =
      cospanDiag f := by
  have hδ0σ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    rw [CosimplicialObject.δ, CosimplicialObject.σ, ← CategoryTheory.Functor.map_comp,
      ← stdSimplex.map_id]
    exact congrArg stdSimplex.map (by ext i : 3; fin_cases i <;> rfl)
  have htri (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
      leg ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] =
        stdSimplex.δ (0 : Fin 3) ≫ LeanFormalizations.Quasicategories.cospanConeTriangle leg := by
    unfold LeanFormalizations.Quasicategories.cospanConeTriangle
    rw [← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
      congr 1; ext i : 3; fin_cases i <;> rfl
    rw [h0]
    exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) leg).symm
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, htri SSet.horn₂₂.ι₀₂, Category.assoc]
    dsimp only [selfPullbackCone]
    rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc, ← Category.assoc,
      hδ0σ0, Category.id_comp, horn₂₂_ι₀₂_comp_cospanDiag]
  · rw [← Category.assoc, htri SSet.horn₂₂.ι₁₂, Category.assoc]
    dsimp only [selfPullbackCone]
    rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc, ← Category.assoc,
      hδ0σ0, Category.id_comp, horn₂₂_ι₁₂_comp_cospanDiag]

/-- The diagonal cone `selfPullbackCone f` viewed as a vertex of the Book overcategory
`simplicialOvercategory (cospanDiag f)`. -/
@[expose] def selfPullbackVertex {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    (simplicialOvercategory (cospanDiag f)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm
    ⟨selfPullbackCone f, simplicialJoinInr_selfPullbackCone f⟩

set_option backward.isDefEq.respectTransparency false in
theorem selfPullbackVertex_projection {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    (simplicialOvercategoryProjection (cospanDiag f)).app (op ⦋0⦌) (selfPullbackVertex f) = c := by
  have h1 : (simplicialOvercategoryProjection (cospanDiag f)).app (op ⦋0⦌) (selfPullbackVertex f) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ selfPullbackCone f) := by
    have h := simplicialOvercategoryProjection_homEquiv (cospanDiag f)
      (SSet.yonedaEquiv.symm (selfPullbackVertex f))
    have hval : (simplicialOvercategoryHomEquiv (cospanDiag f) (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm (selfPullbackVertex f))).val = selfPullbackCone f := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
    rw [hval, SSet.yonedaEquiv_symm_zero, SSet.const_comp] at h
    have hy := congrArg SSet.yonedaEquiv h
    simpa only [SSet.yonedaEquiv_const] using hy
  rw [h1]
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
    unfold LeanFormalizations.Quasicategories.cospanConeTriangle
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        CosimplicialObject.δ, CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i; rfl
    rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ (1 : Fin 2)), h0]
    exact ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 Δ[0])
      SSet.horn₂₂.ι₀₂).trans (Category.id_comp _)).symm
  rw [hinl, Category.assoc, Category.assoc]
  dsimp only [selfPullbackCone]
  rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc,
    ← Category.assoc (stdSimplex.δ (2 : Fin 3)), ← Category.assoc (stdSimplex.δ (1 : Fin 2))]
  have hcomp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.δ (1 : Fin 2) := by
    rw [CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.σ,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1; ext i : 3; fin_cases i; rfl
  rw [hcomp, f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.5.6.15.** Let `f : c → d` be a morphism in an ∞-category `C`, let `k ≥ -1`,
let `vQ` be a limit cone over the cospan `c → d ← c` (`IsInfinityLimit (cospanDiag f) vQ`),
and let `eDiag : selfPullbackVertex f → vQ` be a morphism in `C_{/cospanDiag f}` representing
the diagonal `δ : c → c ×_d c` (its projection `eDiag.map (simplicialOvercategoryProjection _)`
in `C`). Then `f` is `k`-truncated if and only if `δ` is `(k - 1)`-truncated. -/
theorem isTruncatedMorphism_iff_diagonal {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} (hk : -1 ≤ k) {c d : C _⦋0⦌} (f : SSet.Edge c d)
    {vQ : (simplicialOvercategory (cospanDiag f)) _⦋0⦌}
    (hvQ : IsInfinityLimit (cospanDiag f) vQ)
    (eDiag : SSet.Edge (selfPullbackVertex f) vQ) :
    IsTruncatedMorphism k f ↔
      IsTruncatedMorphism (k - 1) (eDiag.map (simplicialOvercategoryProjection (cospanDiag f))) := by
  have : (simplicialOvercategory (cospanDiag f)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (leftJoinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  -- Step 1: By Lemma 5.5.6.11 and Lemma 5.5.6.14, `IsTruncatedMorphism (k - 1) δ` iff
  -- `IsTruncatedObject (k - 1) (selfPullbackVertex f)` in `simplicialOvercategory (cospanDiag f)`.
  have h1 : IsTruncatedMorphism (k - 1) (eDiag.map (simplicialOvercategoryProjection (cospanDiag f))) ↔
      IsTruncatedMorphism (k - 1) eDiag :=
    ((isRightFibration_simplicialOvercategoryProjection (cospanDiag f)).isTruncatedMorphism_map_iff
      (k - 1) eDiag).symm
  have hvQ_trunc : IsTruncatedObject (k - 1) vQ := isTruncatedObject_of_isFinal (k - 1) hvQ
  have h2 : IsTruncatedMorphism (k - 1) eDiag ↔ IsTruncatedObject (k - 1) (selfPullbackVertex f) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (f := eDiag) hvQ_trunc).symm
  -- Step 2: Identify `simplicialOvercategory (cospanDiag f)` with `pullback π π`
  -- where `D = leftJoinExtensions (const d)`, `y = sharedOvercategoryVertex f`, `π : D_{/y} ⟶ D`!
  let D := leftJoinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  let y : D _⦋0⦌ := sharedOvercategoryVertex f
  let π := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hpbBook := isPullback_simplicialOvercategoryRestrict_of_isPushout SSet.horn₂₂.isPushout
    (p := cospanDiag f) (pB := SSet.yonedaEquiv.symm f.edge)
    (pD := SSet.yonedaEquiv.symm f.edge) (pA := SSet.const d)
    (horn₂₂_ι₀₂_comp_cospanDiag f) (horn₂₂_ι₁₂_comp_cospanDiag f)
    (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))
    (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))
  let eIter : leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≅
      leftJoinExtensions (SSet.yonedaEquiv.symm f.edge) := by
    let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have hfac : eJ.inv ≫ overcategoryConeDiagram (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) y =
        SSet.yonedaEquiv.symm f.edge := by
      rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
    have : IsIso (leftJoinExtensionsRestrict eJ.inv (overcategoryConeDiagram (SSet.const d) y)) :=
      LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict _ _
    exact iteratedOvercategoryIsoLocal (SSet.const d) y ≪≫
      asIso (leftJoinExtensionsRestrict eJ.inv (overcategoryConeDiagram (SSet.const d) y)) ≪≫
      eqToIso (congrArg leftJoinExtensions hfac)
  let eEdge : simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) ≅
      leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm f.edge) ≪≫ eIter.symm
  let eD : simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ≅ D :=
    simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have hIterProj : eIter.hom ≫
      leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm f.edge) ≫
      eqToHom (congrArg leftJoinExtensions
        (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))) = π := by
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
    let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
    let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have hfac : eJ.inv ≫ overcategoryConeDiagram p y = q := by
      rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ eJ.inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      apply (cancel_mono eJ.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
      congr 1; ext i : 3; fin_cases i; rfl
    have htrans : ∀ {r₁ r₂ : (Δ[1] : SSet.{u}) ⟶ C} (hr : r₁ = r₂)
        (h2 : stdSimplex.δ (0 : Fin 2) ≫ r₂ = p),
        eqToHom (congrArg leftJoinExtensions hr) ≫
          leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) r₂ ≫
            eqToHom (congrArg leftJoinExtensions h2) =
          leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) r₁ ≫
            eqToHom (congrArg leftJoinExtensions (by rw [hr, h2])) := by
      rintro r₁ r₂ rfl h2; simp
    have hEq : ∀ {m₁ m₂ : (Δ[0] : SSet.{u}) ⟶
        LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]}
        (hm : m₁ = m₂) (h2 : m₂ ≫ overcategoryConeDiagram p y = p),
        leftJoinExtensionsRestrict m₁ (overcategoryConeDiagram p y) ≫
          eqToHom (congrArg leftJoinExtensions (by rw [hm, h2])) =
        leftJoinExtensionsRestrict m₂ (overcategoryConeDiagram p y) ≫
          eqToHom (congrArg leftJoinExtensions h2) := by
      rintro m₁ m₂ rfl h2; simp
    have hcomp := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_comp
      (stdSimplex.δ (0 : Fin 2)) eJ.inv (overcategoryConeDiagram p y)
    dsimp only [eIter, Iso.trans_hom, asIso_hom, eqToIso.hom]
    rw [Category.assoc, Category.assoc,
      htrans hfac (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))]
    have hstep := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions
      (show (stdSimplex.δ (0 : Fin 2) ≫ eJ.inv) ≫ overcategoryConeDiagram p y = p by
        rw [Category.assoc, hfac, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))) hcomp
    simp only [Category.assoc, eqToHom_trans] at hstep
    rw [← hstep, hEq hδ (LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram p y)]
    exact iteratedOvercategoryIsoLocal_hom_inr p y
  have hcommEdge : eEdge.hom ≫ π =
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d)) ≫ eD.hom := by
    have h1 : eIter.inv ≫ π =
        leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm f.edge) ≫
        eqToHom (congrArg leftJoinExtensions
          (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))) := by
      rw [← hIterProj, Iso.inv_hom_id_assoc]
    dsimp only [eEdge, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, h1]
    exact (simplicialOvercategoryIsoShared_restrict (SSet.yonedaEquiv.symm f.edge)
      (stdSimplex.δ (0 : Fin 2))
      (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))).symm
  let r0 := simplicialOvercategoryRestrict SSet.horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag f) ≫ eEdge.hom
  let r1 := simplicialOvercategoryRestrict SSet.horn₂₂.ι₁₂ (horn₂₂_ι₁₂_comp_cospanDiag f) ≫ eEdge.hom
  have hpbPull : IsPullback r0 r1 π π :=
    hpbBook.of_iso (Iso.refl _) eEdge eEdge eD
      (by simp [r0]) (by simp [r1]) hcommEdge.symm hcommEdge.symm
  let eCospan : simplicialOvercategory (cospanDiag f) ≅ pullback π π := hpbPull.isoPullback
  let idY := LeanFormalizations.Quasicategories.pointOvercategoryIdentity y
  let vDiag : (pullback π π) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const idY) (SSet.const idY) rfl)
  -- Show `eCospan.hom` carries `selfPullbackVertex f` to `vDiag`!
  have hSelf_leg (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
      (hleg : leg ≫ cospanDiag f = SSet.yonedaEquiv.symm f.edge)
      (htri : LeanFormalizations.Quasicategories.cospanConeTriangle leg ≫ selfPullbackCone f =
        stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge) :
      (simplicialOvercategoryRestrict leg hleg ≫ eEdge.hom).app (op ⦋0⦌) (selfPullbackVertex f) = idY := by
    apply (ConcreteCategory.bijective_of_isIso (eIter.hom.app (op ⦋0⦌))).1
    have hlhs : (eIter.hom.app (op ⦋0⦌))
        ((simplicialOvercategoryRestrict leg hleg ≫ eEdge.hom).app (op ⦋0⦌) (selfPullbackVertex f)) =
        (simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm f.edge)).hom.app (op ⦋0⦌)
          ((simplicialOvercategoryRestrict leg hleg).app (op ⦋0⦌) (selfPullbackVertex f)) := by
      dsimp only [eEdge, Iso.trans_hom]
      change (((simplicialOvercategoryRestrict leg hleg ≫
        (simplicialOvercategoryIsoShared _).hom) ≫ (eIter.inv ≫ eIter.hom)).app
        (op ⦋0⦌) (selfPullbackVertex f)) = _
      rw [Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [hlhs]
    apply Under.UnderMorphism.ext
    -- Compute LHS `.right : Δ[0] ★ Δ[1] ⟶ C`!
    have hL : (((simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm f.edge)).hom.app (op ⦋0⦌)
          ((simplicialOvercategoryRestrict leg hleg).app (op ⦋0⦌) (selfPullbackVertex f))).right) =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge := by
      have h1 : (((simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm f.edge)).hom.app (op ⦋0⦌)
            ((simplicialOvercategoryRestrict leg hleg).app (op ⦋0⦌) (selfPullbackVertex f))).right) =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leg) ≫
            selfPullbackCone f := by
        let q := SSet.yonedaEquiv.symm f.edge
        let wVtx := (simplicialOvercategoryRestrict leg hleg).app (op ⦋0⦌) (selfPullbackVertex f)
        have hIso := simplicialOvercategoryIsoShared_homEquiv q (SSet.yonedaEquiv.symm wVtx)
        let adj1 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{u})
        have happ := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
          ((adj1.homEquiv (Δ[0] : SSet.{u}) (Under.mk q)).symm
            (SSet.yonedaEquiv.symm wVtx ≫ (simplicialOvercategoryIsoShared q).hom))
          (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
        rw [(adj1.homEquiv (Δ[0] : SSet.{u}) (Under.mk q)).apply_symm_apply,
          Equiv.symm_apply_apply] at happ
        have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{u}), Δ[1])) = 𝟙 _ :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
        have hlhs0 : ((SSet.yonedaEquiv.symm wVtx ≫ (simplicialOvercategoryIsoShared q).hom).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right =
            ((simplicialOvercategoryIsoShared q).hom.app (op ⦋0⦌) wVtx).right := by
          change ((simplicialOvercategoryIsoShared q).hom.app (op ⦋0⦌)
            ((SSet.yonedaEquiv.symm wVtx).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))).right = _
          rw [SSet.yonedaEquiv_symm_app_id]
        have happ' : ((simplicialOvercategoryIsoShared q).hom.app (op ⦋0⦌) wVtx).right =
            (simplicialOvercategoryHomEquiv q (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm wVtx)).val :=
          hlhs0.symm.trans (happ.trans (by
            change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{u}), Δ[1])) ≫ _ = _
            rw [hid, Category.id_comp, hIso]))
        rw [happ']
        have hv := simplicialOvercategoryHomEquiv_restrict leg hleg (SSet.yonedaEquiv.symm (selfPullbackVertex f))
        rw [← simplicialOvercategoryVertexEquiv_apply_val] at hv
        have hv0 : (simplicialOvercategoryVertexEquiv (cospanDiag f) (selfPullbackVertex f)).val =
            selfPullbackCone f :=
          congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
        rw [hv0] at hv
        dsimp only [wVtx]
        change (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm f.edge) (Δ[0] : SSet.{u})
            (SSet.yonedaEquiv.symm ((simplicialOvercategoryRestrict leg hleg).app (op ⦋0⦌)
              (selfPullbackVertex f)))).val =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leg) ≫ selfPullbackCone f
        simpa only [← SSet.yonedaEquiv_symm_comp] using hv
      rw [h1]
      apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv).1
      rw [Iso.inv_hom_id_assoc]
      exact htri
    -- Compute RHS `.right : Δ[0] ★ Δ[1] ⟶ C` via `iteratedOvercategoryIsoLocal_hom_app_identity`!
    have hR : ((eIter.hom.app (op ⦋0⦌) idY).right) =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge := by
      let e00 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
      let e01 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
      have htr : ∀ {r₁ r₂ : (Δ[1] : SSet.{u}) ⟶ C} (hr : r₁ = r₂) (u : (leftJoinExtensions r₁) _⦋0⦌),
          ((eqToHom (congrArg leftJoinExtensions hr)).app (op ⦋0⦌) u).right = u.right := by
        rintro r₁ r₂ rfl u; rfl
      have hfac : e00.inv ≫ overcategoryConeDiagram (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) y =
          SSet.yonedaEquiv.symm f.edge := by
        rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
      have hstep : ((eIter.hom.app (op ⦋0⦌) idY).right) =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e00.inv) ≫
            ((iteratedOvercategoryIsoLocal (SSet.const d) y).hom.app (op ⦋0⦌) idY).right := by
        dsimp only [eIter, Iso.trans_hom, asIso_hom, eqToIso.hom]
        change ((eqToHom (congrArg leftJoinExtensions hfac)).app (op ⦋0⦌)
          ((leftJoinExtensionsRestrict e00.inv (overcategoryConeDiagram (SSet.const d) y)).app (op ⦋0⦌)
            ((iteratedOvercategoryIsoLocal (SSet.const d) y).hom.app (op ⦋0⦌) idY))).right = _
        rw [htr hfac]
        rfl
      rw [hstep, iteratedOvercategoryIsoLocal_hom_app_identity,
        overcategoryConeDiagram_sharedOvercategoryVertex]
      -- It remains to check the simplicial identity on `Δ[0] ★ Δ[1] ⟶ Δ[1]`:
      -- `(𝟙 Δ[0] ×ₘ e00.inv) ≫ associator.inv ≫ (from (Δ[0]★Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ e00.hom = e01.hom ≫ σ 0`!
      have hσ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ e00.inv) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.isTerminalObj₀.from
              (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
              𝟙 (Δ[0] : SSet.{u})) ≫ e00.hom =
          e01.hom ≫ stdSimplex.σ (0 : Fin 2) := by
        apply (cancel_epi e01.inv).1
        rw [Iso.inv_hom_id_assoc]
        apply stdSimplex_hom_ext_of_vertices
        intro v
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        -- Test on the three vertices `j = 0, 1, 2` of `Δ[2]`!
        have hv0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫ e01.inv =
            LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
          apply (cancel_mono e01.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
        have hv1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ≫ e01.inv =
            stdSimplex.δ (1 : Fin 2) ≫
              LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
          apply (cancel_mono e01.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
        have hv2 : SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ e01.inv =
            stdSimplex.δ (0 : Fin 2) ≫
              LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
          apply (cancel_mono e01.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
        have hδ1e : stdSimplex.δ (1 : Fin 2) ≫ e00.inv =
            LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
          apply (cancel_mono e00.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, CosimplicialObject.δ]
          congr 1; ext i : 3; fin_cases i; rfl
        have hδ0e : stdSimplex.δ (0 : Fin 2) ≫ e00.inv =
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
          apply (cancel_mono e00.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
          congr 1; ext i : 3; fin_cases i; rfl
        have h0_eq : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
            (e01.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ e00.inv) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                (stdSimplex.isTerminalObj₀.from
                  (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
                  𝟙 (Δ[0] : SSet.{u})) ≫ e00.hom) =
            (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
              stdSimplex.σ (0 : Fin 2) := by
          fin_cases j
          · -- j = 0: goes through `inl` to `inl` of `Δ[0] ★ Δ[0]`, i.e., vertex 0 of `Δ[1]`!
            change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ =
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _
            rw [← Category.assoc, hv0,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
              LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
            have hInlAssoc : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u})
                (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) ≫
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator Δ[0] Δ[0] Δ[0]).inv =
                LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
                  LeanFormalizations.Quasicategories.simplicialJoinInl
                    (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0] := by
              apply (cancel_mono
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom).1
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
                LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator,
                LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
            rw [← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).inv,
              hInlAssoc, Category.assoc,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl
                (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0]),
              LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0]),
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0]),
              stdSimplex.isTerminalObj₀.hom_ext
                (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
                  stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
            apply SSet.yonedaEquiv.injective
            apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
          · -- j = 1: goes through `inr ∘ δ 1` to `inr ∘ inl`, i.e., `inl` of `(Δ[0]★Δ[0])★Δ[0]`, vertex 0 of `Δ[1]`!
            change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ =
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _
            rw [← Category.assoc, hv1, Category.assoc,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
              Category.assoc e00.inv, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hδ1e]
            have hMid : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u})
                  (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) ≫
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator Δ[0] Δ[0] Δ[0]).inv =
                LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
                  LeanFormalizations.Quasicategories.simplicialJoinInl
                    (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0] := by
              apply (cancel_mono
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom).1
              rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
                LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator,
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
            have hMid' := reassoc_of% hMid
            rw [hMid',
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl
                (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0]),
              LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0]),
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0]),
              stdSimplex.isTerminalObj₀.hom_ext
                (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
                  stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]), Category.id_comp,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
            apply SSet.yonedaEquiv.injective
            apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
          · -- j = 2: goes through `inr ∘ δ 0` to `inr ∘ inr`, i.e., `inr` of `(Δ[0]★Δ[0])★Δ[0]`, vertex 1 of `Δ[1]`!
            change (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ =
              (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _
            rw [← Category.assoc, hv2, Category.assoc,
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
              Category.assoc e00.inv, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), hδ0e]
            have hLast : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u})
                  (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) ≫
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator Δ[0] Δ[0] Δ[0]).inv =
                LeanFormalizations.Quasicategories.simplicialJoinInr
                  (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0] := by
              apply (cancel_mono
                (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom).1
              rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
                ← LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator,
                ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
                Category.id_comp]
            have hLast' := reassoc_of% hLast
            rw [hLast',
              ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr
                (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) Δ[0]),
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
            apply SSet.yonedaEquiv.injective
            apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl
        have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h0_eq (op ⦋0⦌))
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
        simpa [SSet.const_app] using hpt
      simp only [← Category.assoc] at hσ ⊢
      rw [hσ]
    exact hL.trans hR.symm
  have hSelf : eCospan.hom.app (op ⦋0⦌) (selfPullbackVertex f) = vDiag := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hpbPull.isoPullback_hom_fst,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        hSelf_leg SSet.horn₂₂.ι₀₂ (horn₂₂_ι₀₂_comp_cospanDiag f)
          (LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc _ _ _)]
      dsimp only [vDiag]
      rw [Equiv.symm_apply_apply, pullback.lift_fst]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hpbPull.isoPullback_hom_snd,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        hSelf_leg SSet.horn₂₂.ι₁₂ (horn₂₂_ι₁₂_comp_cospanDiag f)
          (LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc _ _ _)]
      dsimp only [vDiag]
      rw [Equiv.symm_apply_apply, pullback.lift_snd]
  have : (pullback π π).Quasicategory := quasicategory_of_iso eCospan.symm
  have h3 : IsTruncatedObject (k - 1) (selfPullbackVertex f) ↔ IsTruncatedObject (k - 1) vDiag := by
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := k - 1)
      (SSet.categoricalEquivalences.of_isIso eCospan.hom) (selfPullbackVertex f)
    rw [hSelf] at h
    exact h.symm
  have h4 : IsTruncatedObject k y ↔ IsTruncatedObject (k - 1) vDiag :=
    isTruncatedObject_selfDiagonal_iff y hk
  have h5 : IsTruncatedMorphism k f ↔ IsTruncatedObject k y := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory k f]
    have : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have h := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
      (SSet.categoricalEquivalences.of_isIso eD.hom) (overcategoryVertex f)
    have hv : eD.hom.app (op ⦋0⦌) (overcategoryVertex f) = y := by
      dsimp only [overcategoryVertex, eD, y]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).inv_hom_id
          (op ⦋0⦌)) (sharedOvercategoryVertex f)
    rw [hv] at h
    exact h.symm
  exact h5.trans (h4.trans (h3.symm.trans (h2.symm.trans h1.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.6.16 (preservation of finite limits by left exact functors).** A left
exact functor between ∞-categories preserves every limit diagram of finite shape. -/
theorem IsLeftExact.isLimitDiagram_postcomp {K C D : SSet.{u}} {F : C ⟶ D}
    (hF : IsLeftExact F) (hK : K.Finite)
    {q : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ F) := by
  have hFop : IsRightExact (SSet.opFunctor.map F) := (isKappaLeftExact_iff_op F _).1 hF
  have hKop : HasCardinalLT K.op.N Cardinal.aleph0.{u} :=
    (hasCardinalLT_nondegenerate_op_iff K _).2
      ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK)
  have hqop : IsColimitDiagram (oppositeLimitConeDiagram q) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
  have hFqop : IsColimitDiagram (oppositeLimitConeDiagram q ≫ SSet.opFunctor.map F) :=
    hFop.isColimitDiagram_postcomp hKop hqop
  have heq : oppositeLimitConeDiagram (q ≫ F) = oppositeLimitConeDiagram q ≫ SSet.opFunctor.map F := by
    dsimp only [oppositeLimitConeDiagram]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [isLimitDiagram_iff_isColimitDiagram_opposite, heq]
  exact hFqop

/-- A left exact functor preserves final objects. -/
theorem IsLeftExact.isFinal_image {C D : SSet.{u}} {F : C ⟶ D} (hF : IsLeftExact F)
    {t : C _⦋0⦌} (ht : IsFinal C t) : IsFinal D (F.app (op ⦋0⦌) t) := by
  have hFop : IsRightExact (SSet.opFunctor.map F) := (isKappaLeftExact_iff_op F _).1 hF
  have hInit := hFop.isInitial_image ((isFinal_iff_isInitial_op_local t).1 ht)
  exact (isFinal_iff_isInitial_op_local (F.app (op ⦋0⦌) t)).2 hInit

private theorem finite_horn₂₂ : (Λ[2, 2] : SSet.{u}).Finite :=
  inferInstance

private theorem finite_bot_subcomplex :
    (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).Finite :=
  inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.6.16 (for morphisms).** Let `F : C ⟶ D` be a left exact functor between
∞-categories where `C` admits all finite limits. Then `F` carries every `k`-truncated morphism
in `C` to a `k`-truncated morphism in `D`. -/
theorem IsLeftExact.isTruncatedMorphism_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : IsLeftExact F)
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    (k : ℤ) {c d : C _⦋0⦌} (f : SSet.Edge c d) (hf : IsTruncatedMorphism k f) :
    IsTruncatedMorphism k (f.map F) := by
  -- Helper for the base case `k ≤ -2` via Example 5.5.6.13(1).
  have hBase : ∀ (j : ℤ), j ≤ -2 →
      ∀ {x y : C _⦋0⦌} (u : SSet.Edge x y), IsTruncatedMorphism j u →
        IsTruncatedMorphism j (u.map F) := by
    intro j hj x y u hu
    have huNeg2 : IsTruncatedMorphism (-2) u := fun e ↦ by
      have : (LeanFormalizations.Quasicategories.rightMappingSpace e x).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e x
      have : (LeanFormalizations.Quasicategories.rightMappingSpace e y).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e y
      intro R v
      have : (pullback R.p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
        kanComplex_vertexFiber R.p v
      exact (isHomotopyTruncated_iff_neg_two_of_le hj).1 (hu e R v)
    have hIso : IsIso (SSet.HomotopyCategory.homMk u) :=
      (isTruncatedMorphism_neg_two_iff_isIso u).1 huNeg2
    have hIsoF : IsIso (SSet.HomotopyCategory.homMk (u.map F)) := by
      have hmap : (SSet.hoFunctor.map F).toFunctor.map (SSet.HomotopyCategory.homMk u) =
          SSet.HomotopyCategory.homMk (u.map F) := rfl
      rw [← hmap]
      exact Functor.map_isIso (SSet.hoFunctor.map F).toFunctor (SSet.HomotopyCategory.homMk u)
    have hFuNeg2 : IsTruncatedMorphism (-2) (u.map F) :=
      (isTruncatedMorphism_neg_two_iff_isIso (u.map F)).2 hIsoF
    intro e
    have : (LeanFormalizations.Quasicategories.rightMappingSpace e (F.app (op ⦋0⦌) x)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace e (F.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e _
    intro R v
    have : (pullback R.p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
      kanComplex_vertexFiber R.p v
    exact (isHomotopyTruncated_iff_neg_two_of_le hj).2 (hFuNeg2 e R v)
  by_cases hk : k ≤ -2
  · exact hBase k hk f hf
  · -- Induct on `m : ℕ` where `k = (m : ℤ) - 2`.
    have hInd : ∀ (m : ℕ) {x y : C _⦋0⦌} (u : SSet.Edge x y),
        IsTruncatedMorphism ((m : ℤ) - 2) u → IsTruncatedMorphism ((m : ℤ) - 2) (u.map F) := by
      intro m
      induction m with
      | zero =>
        intro x y u hu
        exact hBase (-2) (le_refl _) u hu
      | succ m ih =>
        intro x y u hu
        have hm1 : (-1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 2 := by omega
        have hmEq : (((m + 1 : ℕ) : ℤ) - 2) - 1 = (m : ℤ) - 2 := by omega
        -- Obtain a limit cone `vQ` over `cospanDiag u`.
        obtain ⟨vQ, hvQ⟩ := hC finite_horn₂₂ (cospanDiag u)
        have : (simplicialOvercategory (cospanDiag u)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        -- Pick an edge `eDiag : selfPullbackVertex u → vQ` in `C_{/cospanDiag u}` (using finality of `vQ`).
        have : (rightMappingSpace (selfPullbackVertex u) vQ).KanComplex :=
          rightMappingSpace_kanComplex _ _
        have htrMap : IsHomotopyTruncated (-2) (rightMappingSpace (selfPullbackVertex u) vQ) :=
          (isTruncatedObject_neg_two_iff_isFinal vQ).2 hvQ (selfPullbackVertex u)
        obtain ⟨eVtx, _⟩ := htrMap.exists_simplex_extension 0 (by omega)
          (by
            have h0 : (boundary.{u} 0 : SSet.{u}) = ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
              congrArg Subcomplex.toSSet SSet.boundary_zero
            exact eqToHom h0 ≫ SSet.Subcomplex.isInitialBot.to _)
        let eDiag : SSet.Edge (selfPullbackVertex u) vQ :=
          LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (selfPullbackVertex u) vQ
            ((rightMappingSpaceIso (selfPullbackVertex u) vQ).hom.app (op ⦋0⦌) (SSet.yonedaEquiv eVtx))
        have hδ : IsTruncatedMorphism ((m : ℤ) - 2)
            (eDiag.map (simplicialOvercategoryProjection (cospanDiag u))) := by
          rw [← hmEq]
          exact (isTruncatedMorphism_iff_diagonal hm1 u hvQ eDiag).1 hu
        have hFδ : IsTruncatedMorphism ((m : ℤ) - 2)
            ((eDiag.map (simplicialOvercategoryProjection (cospanDiag u))).map F) :=
          ih _ hδ
        -- Transport `vQ` and `eDiag` along `simplicialOvercategoryChange (cospanDiag u) (𝟙 _) F _`.
        have hcospanF : cospanDiag u ≫ F = cospanDiag (u.map F) := by
          apply SSet.horn₂₂.isPushout.hom_ext
          · rw [← Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, horn₂₂_ι₀₂_comp_cospanDiag]
            exact SSet.yonedaEquiv_symm_comp u.edge F
          · rw [← Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, horn₂₂_ι₁₂_comp_cospanDiag]
            exact SSet.yonedaEquiv_symm_comp u.edge F
        let postF : simplicialOvercategory (cospanDiag u) ⟶
            simplicialOvercategory (cospanDiag (u.map F)) :=
          simplicialOvercategoryChange (cospanDiag u) (𝟙 _) F (by rw [Category.id_comp, hcospanF])
        have hpostF_proj : postF ≫ simplicialOvercategoryProjection (cospanDiag (u.map F)) =
            simplicialOvercategoryProjection (cospanDiag u) ≫ F :=
          simplicialOvercategoryChange_projection (cospanDiag u) (𝟙 _) F _
        have hpostF_vtx (v : (simplicialOvercategory (cospanDiag u)) _⦋0⦌) :
            (simplicialOvercategoryVertexEquiv (cospanDiag (u.map F))
              (postF.app (op ⦋0⦌) v)).val =
            (simplicialOvercategoryVertexEquiv (cospanDiag u) v).val ≫ F := by
          rw [simplicialOvercategoryVertexEquiv_apply_val,
            ← SSet.yonedaEquiv_symm_comp,
            simplicialOvercategoryHomEquiv_change,
            show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) = 𝟙 _ from
              simplicialJoinBifunctor.map_id _,
            Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val]
        have hpostF_self : postF.app (op ⦋0⦌) (selfPullbackVertex u) =
            selfPullbackVertex (u.map F) := by
          apply (simplicialOvercategoryVertexEquiv (cospanDiag (u.map F))).injective
          apply Subtype.ext
          rw [hpostF_vtx]
          have hv0 : (simplicialOvercategoryVertexEquiv (cospanDiag u) (selfPullbackVertex u)).val =
              selfPullbackCone u :=
            congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag u)).apply_symm_apply _)
          have hv1 : (simplicialOvercategoryVertexEquiv (cospanDiag (u.map F))
              (selfPullbackVertex (u.map F))).val = selfPullbackCone (u.map F) :=
            congrArg Subtype.val
              ((simplicialOvercategoryVertexEquiv (cospanDiag (u.map F))).apply_symm_apply _)
          rw [hv0, hv1]
          apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
          · dsimp only [selfPullbackCone]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc,
              LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc, Category.assoc,
              SSet.yonedaEquiv_symm_comp]; rfl
          · dsimp only [selfPullbackCone]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc,
              LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc, Category.assoc,
              SSet.yonedaEquiv_symm_comp]; rfl
        let vQF : (simplicialOvercategory (cospanDiag (u.map F))) _⦋0⦌ := postF.app (op ⦋0⦌) vQ
        have hvQF : IsInfinityLimit (cospanDiag (u.map F)) vQF := by
          rw [isInfinityLimit_iff_isLimitDiagram]
          dsimp only [vQF]
          rw [hpostF_vtx]
          exact hF.isLimitDiagram_postcomp finite_horn₂₂
            ((isInfinityLimit_iff_isLimitDiagram (cospanDiag u) vQ).1 hvQ)
        let eDiagF : SSet.Edge (selfPullbackVertex (u.map F)) vQF :=
          SSet.Edge.mk (eDiag.map postF).edge
            ((eDiag.map postF).src_eq.trans hpostF_self) (eDiag.map postF).tgt_eq
        have hFδ' : IsTruncatedMorphism (((m + 1 : ℕ) : ℤ) - 2 - 1)
            (eDiagF.map (simplicialOvercategoryProjection (cospanDiag (u.map F)))) := by
          rw [hmEq]
          intro e
          have hed : (eDiagF.map (simplicialOvercategoryProjection (cospanDiag (u.map F)))).edge =
              ((eDiag.map (simplicialOvercategoryProjection (cospanDiag u))).map F).edge :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hpostF_proj (op ⦋1⦌)) eDiag.edge
          have hsrc : (simplicialOvercategoryProjection (cospanDiag (u.map F))).app (op ⦋0⦌)
              (selfPullbackVertex (u.map F)) =
              F.app (op ⦋0⦌) ((simplicialOvercategoryProjection (cospanDiag u)).app (op ⦋0⦌)
                (selfPullbackVertex u)) := by
            rw [← hpostF_self]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hpostF_proj (op ⦋0⦌)) _
          have htgt : (simplicialOvercategoryProjection (cospanDiag (u.map F))).app (op ⦋0⦌) vQF =
              F.app (op ⦋0⦌) ((simplicialOvercategoryProjection (cospanDiag u)).app (op ⦋0⦌) vQ) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hpostF_proj (op ⦋0⦌)) vQ
          have hEdgeEq : ∀ {a₁ a₂ b₁ b₂ : D _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
              (g₁ : SSet.Edge a₁ b₁) (g₂ : SSet.Edge a₂ b₂), g₁.edge = g₂.edge →
              IsTruncatedKanMap ((m : ℤ) - 2) (edgePostcompose e g₂) →
              IsTruncatedKanMap ((m : ℤ) - 2) (edgePostcompose e g₁) := by
            rintro a₁ a₂ b₁ b₂ rfl rfl g₁ g₂ hge hg₂
            have : g₁ = g₂ := SSet.Edge.ext hge
            rwa [this]
          exact hEdgeEq hsrc htgt _ _ hed (hFδ e)
        exact (isTruncatedMorphism_iff_diagonal hm1 (u.map F) hvQF eDiagF).2 hFδ'
    have hm : ((k + 2).toNat : ℤ) - 2 = k := by omega
    rw [← hm] at hf ⊢
    exact hInd (k + 2).toNat f hf

/-- **HTT Proposition 5.5.6.16 (for objects).** Let `F : C ⟶ D` be a left exact functor between
∞-categories where `C` admits all finite limits. Then `F` carries every `k`-truncated object of
`C` to a `k`-truncated object of `D`. -/
theorem IsLeftExact.isTruncatedObject_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : IsLeftExact F)
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    (k : ℤ) {c : C _⦋0⦌} (hc : IsTruncatedObject k c) :
    IsTruncatedObject k (F.app (op ⦋0⦌) c) := by
  -- Obtain a final object `t` of `C` as a limit of the empty diagram `⊥ ⟶ C`.
  let bot0 : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let pBot : bot0 ⟶ C := SSet.Subcomplex.isInitialBot.to C
  obtain ⟨vt, hvt⟩ := hC finite_bot_subcomplex pBot
  have : IsIso (simplicialOvercategoryProjection pBot) :=
    isIso_simplicialOvercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot pBot
  let t : C _⦋0⦌ := (simplicialOvercategoryProjection pBot).app (op ⦋0⦌) vt
  have ht : IsFinal C t := hvt.map_iso (asIso (simplicialOvercategoryProjection pBot))
  have hFt : IsFinal D (F.app (op ⦋0⦌) t) := hF.isFinal_image ht
  -- Pick a morphism `u : c → t` in `C`.
  have : (rightMappingSpace c t).KanComplex := rightMappingSpace_kanComplex c t
  have htrMap : IsHomotopyTruncated (-2) (rightMappingSpace c t) :=
    (isTruncatedObject_neg_two_iff_isFinal t).2 ht c
  obtain ⟨uVtx, _⟩ := htrMap.exists_simplex_extension 0 (by omega)
    (by
      have h0 : (boundary.{u} 0 : SSet.{u}) = ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
        congrArg Subcomplex.toSSet SSet.boundary_zero
      exact eqToHom h0 ≫ SSet.Subcomplex.isInitialBot.to _)
  let u : SSet.Edge c t :=
    LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv c t
      ((rightMappingSpaceIso c t).hom.app (op ⦋0⦌) (SSet.yonedaEquiv uVtx))
  have hu : IsTruncatedMorphism k u :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (f := u) (isTruncatedObject_of_isFinal k ht)).1 hc
  have hFu : IsTruncatedMorphism k (u.map F) := hF.isTruncatedMorphism_map hC k u hu
  exact (isTruncatedObject_source_iff_isTruncatedMorphism (f := u.map F)
    (isTruncatedObject_of_isFinal k hFt)).2 hFu

end

end HigherToposTheory
