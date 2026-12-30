module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.HomogeneousBarCover
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.EnoughPointsHypercompleteness
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.FilteredGeometricColimits
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.GroupRelativeNerveSections
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.NerveProductComparison
import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter4.StrictKanLimitCones
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter5.SpacesEdges
import HigherToposTheory.Chapter5.StronglySaturatedClosure
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization
import HigherToposTheory.Chapter6.CompactOvercategoryCofinality
import HigherToposTheory.Chapter6.DescentToDiscreteObjects
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import all HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PresheafReflections
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Galois.Examples
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Topology.Category.FinTopCat

/-!
# Compact-object obstruction for a coherent ordinary profinite topos (HTT Remark 6.5.4.6)

This module formalizes the first clause of
[HTT Remark 6.5.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=702)
(April 9, 2017, printed p. 684 / PDF p. 702): the analogue of HTT Proposition 6.5.4.4 (compact
generation of `Shv(X)` for a coherent topological space `X`) fails in general if we replace the
coherent topological space `X` by a coherent topos.

We construct the profinite group `ProfiniteC2 := ℕ → Multiplicative (ZMod 2)` with the product
topology, its small coherent site `(FiniteSite, finiteTopology)` of finite continuous discrete
`ProfiniteC2`-sets with finite jointly surjective covers, and the uncompleted `∞`-topos
`profiniteSheaves := SiteSheaves.sheavesOnSite infinityTopology`.

## Attribution

The mathematical architecture and simplicial obstruction follow the source-level analysis and
verified combinatorial receivers on Hub #4081 and Hub #4326:
- Keima Akasaka (`@Yonoha`),
  [Hub #4081 body](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081)
  (profinite `G = ∏_{i ∈ ℕ} C₂` coherent ordinary site and uncompleted `∞`-topos);
- Keima Akasaka (`@Yonoha`),
  [Hub #4081 comment 8023186638](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8023186638)
  (simplified proof working directly inside `X_G` with coordinate-dependent test towers);
- Keima Akasaka (`@Yonoha`),
  [Hub #4081 comment 8023560211](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8023560211)
  (direct reconstruction of the ordinary sheaf topos equivalence with continuous discrete `G`-sets);
- Keima Akasaka (`@Yonoha`),
  [Hub #4081 comment 8028482572](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8028482572)
  and
  [comment 8028534125](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8028534125)
  (simplicial homogeneous bar skeleta, degeneracy reflection, unique nondegenerate generator in
  each degree, and inner/outer face calculation for the mod-2 obstruction, adapted to
  `HigherToposTheory.HomogeneousBar` and `nerve (Codiscrete C2)`);
- Keima Akasaka (`@Yonoha`),
  [Hub #4081 comment 8037809476](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8037809476)
  (coherent finite-coordinate restriction `S_j : P(C_G) ⟶ Fun(BC₂, 𝒮)` inverting covering sieves);
- cf. Émillie de Chanterive (`@windshower`),
  [Hub #4326 comment 8084483095](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4326#issuecomment-8084483095)
  (general profinite classification via Miller's Theorem A; this Lean module uses only the
  elementary split-coordinate mod-2 simplicial homology obstruction for `∏_{i ∈ ℕ} C₂`).

## Scope boundary

- Proves the first clause of HTT Remark 6.5.4.6 unconditionally for the coherent ordinary topos of
  continuous discrete `ProfiniteC2`-sets: `profiniteSheaves` is a `1`-localic `∞`-topos whose
  ordinary `0`-truncation is equivalent to continuous discrete `ProfiniteC2`-sets, yet every
  compact object of `profiniteSheaves` is initial, its final object is not compact, and
  `profiniteSheaves` is not compactly generated.
- Does **not** formalize the étale-sheaf example on an algebraic variety or the positive Nisnevich
  clause of printed Remark 6.5.4.6; row `6.5.4.6` of `docs/ledger.csv` therefore remains `planned`.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open FintypeCatDiscrete HomotopicalAlgebra
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open HigherToposTheory.OrdinarySiteInternalTruncation
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.ProfiniteCompactObstruction

/-! ### Section 1: The profinite group `G = ∏_{i ∈ ℕ} C₂` and its coherent site -/

/-- The cyclic group of order two, equipped with the discrete topology. -/
abbrev C2 : Type 0 := Multiplicative (ZMod 2)

instance : Fintype C2 := inferInstanceAs (Fintype (ZMod 2))
instance : Finite C2 := inferInstance

/-- The non-identity generator of `C2`. -/
@[expose] def c2Gen : C2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem c2Gen_ne_one : c2Gen ≠ 1 := by decide

theorem c2Gen_mul_self : c2Gen * c2Gen = 1 := by decide

theorem c2_eq_one_or_gen (g : C2) : g = 1 ∨ g = c2Gen := by revert g; decide

theorem c2_inv_eq (g : C2) : g⁻¹ = g := by
  rcases c2_eq_one_or_gen g with rfl | rfl <;> decide

instance : TopologicalSpace C2 := ⊥
instance : DiscreteTopology C2 := ⟨rfl⟩
instance : IsTopologicalGroup C2 := inferInstance

/-- The profinite group `G = ∏_{i ∈ ℕ} C₂` with the product topology. -/
abbrev ProfiniteC2 : Type 0 := ℕ → C2

/-- The `i`-th coordinate projection `G ↠ C₂`. -/
@[expose] def coordProj (i : ℕ) : ProfiniteC2 →* C2 where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `i`-th split coordinate inclusion `C₂ ↪ G`. -/
@[expose] def coordIncl (i : ℕ) : C2 →* ProfiniteC2 where
  toFun q k := if k = i then q else 1
  map_one' := by funext k; split_ifs <;> rfl
  map_mul' a b := by
    funext k
    change (if k = i then a * b else 1) = (if k = i then a else 1) * (if k = i then b else 1)
    by_cases h : k = i <;> simp [h]

@[simp]
theorem coordProj_coordIncl (i : ℕ) (q : C2) : coordProj i (coordIncl i q) = q := by
  simp [coordProj, coordIncl]

theorem coordProj_coordIncl_ne {i j : ℕ} (h : j ≠ i) (q : C2) :
    coordProj j (coordIncl i q) = 1 := by
  simp [coordProj, coordIncl, h]

/-- The open subgroup `N_k = {g ∈ G | ∀ m < k, g m = 1}` of `ProfiniteC2`. -/
@[expose] def levelSubgroup (k : ℕ) : OpenSubgroup ProfiniteC2 where
  carrier := Set.ofPred fun g : ProfiniteC2 ↦ ∀ m < k, g m = 1
  mul_mem' ha hb m hm := by simp [ha m hm, hb m hm]
  one_mem' _ _ := rfl
  inv_mem' ha m hm := by simp [ha m hm]
  isOpen' := by
    have hEq : (Set.ofPred fun g : ProfiniteC2 ↦ ∀ m < k, g m = 1) =
        ⋂ m : Fin k, (fun g : ProfiniteC2 ↦ g m.1) ⁻¹' {(1 : C2)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h m ↦ h m.1 m.2, fun h m hm ↦ h ⟨m, hm⟩⟩
    rw [hEq]
    exact isOpen_iInter_of_finite fun m ↦
      (isOpen_discrete _).preimage (continuous_apply m.1)

theorem mem_levelSubgroup_iff {k : ℕ} {g : ProfiniteC2} :
    g ∈ levelSubgroup k ↔ ∀ m < k, g m = 1 :=
  Iff.rfl

theorem levelSubgroup_antitone {k l : ℕ} (h : k ≤ l) : levelSubgroup l ≤ levelSubgroup k :=
  fun _ hg m hm ↦ hg m (lt_of_lt_of_le hm h)

theorem coordIncl_mem_levelSubgroup {k i : ℕ} (h : k ≤ i) (q : C2) :
    coordIncl i q ∈ levelSubgroup k := by
  rw [mem_levelSubgroup_iff]
  intro m hm
  have hne : m ≠ i := Nat.ne_of_lt (lt_of_lt_of_le hm h)
  simp [coordIncl, hne]

/-- Every open subgroup of `ProfiniteC2` contains `levelSubgroup k` for some `k : ℕ`. -/
theorem exists_levelSubgroup_le (H : OpenSubgroup ProfiniteC2) :
    ∃ k : ℕ, levelSubgroup k ≤ H := by
  obtain ⟨S, u, hu, hS⟩ := isOpen_pi_iff.1 H.isOpen (1 : ProfiniteC2) H.one_mem
  refine ⟨S.sup id + 1, fun g hg ↦ hS fun m hm ↦ ?_⟩
  have hm' : m < S.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  rw [mem_levelSubgroup_iff.1 hg m hm']
  exact (hu m hm).2

/-- Finite continuous discrete `ProfiniteC2`-sets (Mathlib Galois category). -/
abbrev FiniteActions := ContAction FintypeCat.{0} ProfiniteC2

/-- Forgetting continuity and passing to the skeleton of `FintypeCat.{0}` shows that
`FiniteActions` is essentially small. -/
theorem essentiallySmall_finiteActions : EssentiallySmall.{0} FiniteActions :=
  essentiallySmall_of_fully_faithful
    ((Action.isContinuous FintypeCat.{0} ProfiniteC2).ι ⋙
      (FintypeCat.Skeleton.equivalence.symm.mapAction ProfiniteC2).functor)

attribute [local instance] essentiallySmall_finiteActions

/-- The small coherent site of finite continuous discrete `ProfiniteC2`-sets. -/
abbrev FiniteSite : Type 0 := SmallModel.{0} FiniteActions

/-- Equivalence between the small site and Mathlib's `ContAction FintypeCat.{0} ProfiniteC2`. -/
abbrev finiteSiteEquiv : FiniteSite ≌ FiniteActions :=
  (equivSmallModel.{0} FiniteActions).symm

instance finiteSite_hasFiniteLimits : HasFiniteLimits FiniteSite where
  out _ _ _ := Adjunction.hasLimitsOfShape_of_equivalence finiteSiteEquiv.functor

/-- The underlying finite set of an object of `FiniteSite`. -/
abbrev finitePoints : FiniteSite ⥤ Type 0 :=
  finiteSiteEquiv.functor ⋙ (Action.isContinuous FintypeCat.{0} ProfiniteC2).ι ⋙
    forget (Action FintypeCat.{0} ProfiniteC2)

/-- Every object of `FiniteSite` has a finite underlying set. -/
instance finitePoints_finite (X : FiniteSite) : Finite (finitePoints.obj X) :=
  (finiteSiteEquiv.functor.obj X).obj.V.property

/-- The Grothendieck topology of jointly surjective sieves on `FiniteSite`. -/
@[expose] def finiteTopology : GrothendieckTopology FiniteSite where
  sieves X := Set.ofPred fun S ↦ ∀ x : finitePoints.obj X,
    ∃ (Y : FiniteSite) (f : Y ⟶ X), S f ∧ ∃ y, finitePoints.map f y = x
  top_mem' X x := ⟨X, 𝟙 X, trivial, x, by simp⟩
  pullback_stable' X Y S f hS y := by
    obtain ⟨Z, g, hg, z, hz⟩ := hS (finitePoints.map f y)
    have hpull := (IsPullback.of_hasPullback f g).map finitePoints
    obtain ⟨w, hw, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpull).2.2 y z hz.symm
    refine ⟨_, pullback.fst f g, ?_, w, hw⟩
    change S (pullback.fst f g ≫ f)
    rw [pullback.condition]
    exact S.downward_closed hg _
  transitive' X S hS R hR x := by
    obtain ⟨Y, f, hf, y, rfl⟩ := hS x
    obtain ⟨Z, g, hg, z, rfl⟩ := hR hf y
    exact ⟨Z, g ≫ f, hg, z, by simp⟩

theorem mem_finiteTopology_iff {X : FiniteSite} (S : Sieve X) :
    S ∈ finiteTopology X ↔ ∀ x : finitePoints.obj X,
      ∃ (Y : FiniteSite) (f : Y ⟶ X), S f ∧ ∃ y, finitePoints.map f y = x :=
  Iff.rfl

/-- Every covering sieve on `FiniteSite` contains a finite covering family, so
`(FiniteSite, finiteTopology)` is a coherent site (`HasFiniteCovers` + `HasFiniteLimits`). -/
theorem hasFiniteCovers_finiteTopology :
    EnoughPointsHypercompleteness.HasFiniteCovers finiteTopology := by
  intro X R hR
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (finitePoints.obj X)
  choose Y f hf y hy using fun k : Fin n ↦ hR (e.symm k)
  refine ⟨n, Y, f, ?_, hf⟩
  intro x
  refine ⟨Y (e x), f (e x), Sieve.ofArrows_mk Y f (e x), y (e x), ?_⟩
  rw [hy (e x), e.symm_apply_apply]

/-- Classical Deligne completeness holds for the coherent ordinary site
`(FiniteSite, finiteTopology)`. -/
theorem hasEnoughPoints_finiteTopology : finiteTopology.HasEnoughPoints.{0} :=
  EnoughPointsHypercompleteness.hasEnoughPoints_of_hasFiniteCovers
    hasFiniteCovers_finiteTopology

/-- The `ProfiniteC2`-action on the finite quotient `Fin k → C2`. -/
@[instance_reducible, expose] def levelOrbitMulAction (k : ℕ) : MulAction ProfiniteC2 (Fin k → C2) where
  smul g f m := g m.1 * f m
  one_smul f := by funext m; exact one_mul _
  mul_smul g₁ g₂ f := by funext m; exact mul_assoc _ _ _

attribute [local instance] levelOrbitMulAction

/-- The finite quotient `O_k := Fin k → C₂` as a continuous discrete `ProfiniteC2`-set. -/
@[expose] def levelOrbitAction (k : ℕ) : FiniteActions :=
  ⟨Action.FintypeCat.ofMulAction ProfiniteC2 (FintypeCat.of (Fin k → C2)),
    Action.trivialOnSet_le_isContinuous (levelSubgroup k) _ fun g hg ↦ by
      ext f
      funext m
      change g m.1 * f m = f m
      rw [mem_levelSubgroup_iff.1 hg m.1 m.2, one_mul]⟩

/-- The level-`k` quotient orbit inside the small site `FiniteSite`. -/
abbrev levelOrbit (k : ℕ) : FiniteSite :=
  finiteSiteEquiv.inverse.obj (levelOrbitAction k)

/-- Comparison isomorphism identifying the realized level-`k` orbit with `levelOrbitAction k`. -/
abbrev levelOrbitComparison (k : ℕ) :
    finiteSiteEquiv.functor.obj (levelOrbit k) ≅ levelOrbitAction k :=
  finiteSiteEquiv.counitIso.app (levelOrbitAction k)

/-- The quotient projection `O_l ⟶ O_k` for `k ≤ l` in `FiniteActions`. -/
@[expose] def levelProjAction {k l : ℕ} (h : k ≤ l) : levelOrbitAction l ⟶ levelOrbitAction k :=
  ⟨{ hom := FintypeCat.homMk (X := FintypeCat.of (Fin l → C2)) (Y := FintypeCat.of (Fin k → C2))
       fun f m ↦ f ⟨m.1, lt_of_lt_of_le m.2 h⟩
     comm := fun _ ↦ rfl }⟩

/-- The quotient projection `O_l ⟶ O_k` for `k ≤ l` in `FiniteSite`. -/
abbrev levelProj {k l : ℕ} (h : k ≤ l) : levelOrbit l ⟶ levelOrbit k :=
  finiteSiteEquiv.inverse.map (levelProjAction h)

/-- Right translation by `g ∈ ProfiniteC2` on `O_k` in `FiniteActions` (equivariant because
`ProfiniteC2` is abelian). -/
@[expose] def levelTranslateAction (k : ℕ) (g : ProfiniteC2) : levelOrbitAction k ⟶ levelOrbitAction k :=
  ⟨{ hom := FintypeCat.homMk (X := FintypeCat.of (Fin k → C2)) (Y := FintypeCat.of (Fin k → C2))
       fun f m ↦ f m * g m.1
     comm := fun h ↦ by
       ext f
       funext m
       change h m.1 * f m * g m.1 = h m.1 * (f m * g m.1)
       exact mul_assoc _ _ _ }⟩

/-- Right translation by `g ∈ ProfiniteC2` on `O_k` in `FiniteSite`. -/
abbrev levelTranslate (k : ℕ) (g : ProfiniteC2) : levelOrbit k ⟶ levelOrbit k :=
  finiteSiteEquiv.inverse.map (levelTranslateAction k g)

/-- The canonical basepoint `1 N_k` of `levelOrbitAction k`. -/
@[expose] def levelBasepoint (k : ℕ) : Fin k → C2 := fun _ ↦ 1

/-- Every object of `FiniteActions` is trivial on `levelSubgroup k` for some `k : ℕ`. -/
theorem exists_level_trivial (X : FiniteActions) :
    ∃ k : ℕ, ∀ g ∈ levelSubgroup k, X.obj.ρ g = 1 := by
  have hcont : (⨆ (H : OpenSubgroup ProfiniteC2), Action.trivialOnSet FintypeCat.{0} (H : Set ProfiniteC2))
      X.obj := by
    rw [← Action.isContinuous_eq_iSup]
    exact X.property
  rw [ObjectProperty.prop_iSup_iff] at hcont
  obtain ⟨H, hH⟩ := hcont
  obtain ⟨k, hk⟩ := exists_levelSubgroup_le H
  exact ⟨k, fun g hg ↦ hH g (hk hg)⟩

/-- Lift a tuple `f : Fin k → C2` to `ProfiniteC2` by padding with `1` above `k`. -/
private def padTuple {k : ℕ} (f : Fin k → C2) : ProfiniteC2 :=
  fun m ↦ if h : m < k then f ⟨m, h⟩ else 1

/-- Given a finite action `X` trivial on `levelSubgroup k` and a point `x ∈ X`, there is a unique
equivariant map `levelOrbitAction k ⟶ X` sending `levelBasepoint k` to `x`. -/
def fromLevelOrbitAction (k : ℕ) (X : FiniteActions)
    (hX : ∀ g ∈ levelSubgroup k, X.obj.ρ g = 1) (x : X.obj.V) :
    levelOrbitAction k ⟶ X := by
  have hlift (g : ProfiniteC2) (f : Fin k → C2) :
      (g * padTuple f)⁻¹ * padTuple (fun m ↦ g m.1 * f m) ∈ levelSubgroup k := by
    rw [mem_levelSubgroup_iff]
    intro m hm
    change (g m * padTuple f m)⁻¹ * padTuple (fun m ↦ g m.1 * f m) m = 1
    simp [padTuple, hm]
  refine ⟨{ hom := FintypeCat.homMk (X := FintypeCat.of (Fin k → C2)) (Y := X.obj.V)
              fun f ↦ (X.obj.ρ (padTuple f)).asHom x
            comm := fun g ↦ ?_ }⟩
  ext f
  change (X.obj.ρ (padTuple (fun m ↦ g m.1 * f m))).asHom x =
    (X.obj.ρ g).asHom ((X.obj.ρ (padTuple f)).asHom x)
  have hmul : (X.obj.ρ g).asHom ((X.obj.ρ (padTuple f)).asHom x) =
      (X.obj.ρ (g * padTuple f)).asHom x := by
    rw [map_mul]
    rfl
  rw [hmul]
  have htriv := congrArg (fun u : End X.obj.V ↦ u.asHom x) (hX _ (hlift g f))
  have hcomp : padTuple (fun m ↦ g m.1 * f m) = (g * padTuple f) * ((g * padTuple f)⁻¹ *
      padTuple (fun m ↦ g m.1 * f m)) := by
    simp [mul_assoc]
  rw [hcomp, map_mul]
  change (X.obj.ρ (g * padTuple f)).asHom ((X.obj.ρ _).asHom x) = _
  rw [htriv]
  rfl

theorem fromLevelOrbitAction_basepoint (k : ℕ) (X : FiniteActions)
    (hX : ∀ g ∈ levelSubgroup k, X.obj.ρ g = 1) (x : X.obj.V) :
    (fromLevelOrbitAction k X hX x).hom.hom (levelBasepoint k) = x := by
  have hone : padTuple (levelBasepoint k) = (1 : ProfiniteC2) := by
    funext m; dsimp only [padTuple, levelBasepoint]; split_ifs <;> rfl
  change (X.obj.ρ (padTuple (levelBasepoint k))).asHom x = x
  rw [hone, map_one]
  rfl

theorem levelOrbitAction_hom_ext {k : ℕ} {X : FiniteActions}
    {f₁ f₂ : levelOrbitAction k ⟶ X}
    (h : f₁.hom.hom (levelBasepoint k) = f₂.hom.hom (levelBasepoint k)) : f₁ = f₂ := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  ext u
  let u' : Fin k → C2 := u
  let g : ProfiniteC2 := padTuple u'
  have hu : u' = fun m : Fin k ↦ g m.1 * levelBasepoint k m := by
    funext m
    simp [g, padTuple, levelBasepoint]
  have h1 := ConcreteCategory.congr_hom (f₁.hom.comm g) (levelBasepoint k)
  have h2 := ConcreteCategory.congr_hom (f₂.hom.comm g) (levelBasepoint k)
  change f₁.hom.hom (fun m ↦ g m.1 * levelBasepoint k m) =
    (X.obj.ρ g).asHom (f₁.hom.hom (levelBasepoint k)) at h1
  change f₂.hom.hom (fun m ↦ g m.1 * levelBasepoint k m) =
    (X.obj.ρ g).asHom (f₂.hom.hom (levelBasepoint k)) at h2
  change f₁.hom.hom u' = f₂.hom.hom u'
  rw [hu, h1, h2, h]

/-! ### Section 2: Ordinary continuous `ProfiniteC2`-sets and the `∞`-topos `X_G` -/

/-- The category of continuous discrete `ProfiniteC2`-sets in `Type 0`. -/
structure ContinuousProfiniteC2Set : Type 1 where
  carrier : Type 0
  mulAction : MulAction ProfiniteC2 carrier
  isOpen_stabilizer : ∀ x : carrier, IsOpen (Set.ofPred fun g : ProfiniteC2 ↦ g • x = x)

attribute [instance] ContinuousProfiniteC2Set.mulAction

/-- Equivariant maps of continuous discrete `ProfiniteC2`-sets. -/
structure ContinuousProfiniteC2Hom (X Y : ContinuousProfiniteC2Set) : Type 0 where
  toFun : X.carrier → Y.carrier
  map_smul' : ∀ (g : ProfiniteC2) (x : X.carrier), toFun (g • x) = g • toFun x

instance : Category.{0, 1} ContinuousProfiniteC2Set where
  Hom := ContinuousProfiniteC2Hom
  id X := ⟨id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun a x ↦ by
    change g.toFun (f.toFun (a • x)) = a • g.toFun (f.toFun x)
    rw [f.map_smul', g.map_smul']⟩

theorem ContinuousProfiniteC2Hom.ext {X Y : ContinuousProfiniteC2Set}
    {f g : ContinuousProfiniteC2Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

/-- The `MulAction` of `ProfiniteC2` on the underlying finite set of a `FiniteActions` object. -/
@[instance_reducible, expose] def finiteActionMulAction (X : FiniteActions) :
    MulAction ProfiniteC2 X.obj.V where
  smul g x := (X.obj.ρ g).asHom x
  one_smul x := by change (X.obj.ρ 1).asHom x = x; rw [map_one]; rfl
  mul_smul a b x := by change (X.obj.ρ (a * b)).asHom x = _; rw [map_mul]; rfl

/-- The underlying continuous discrete `ProfiniteC2`-set of a finite continuous action. -/
abbrev finiteActionToContinuous (X : FiniteActions) : ContinuousProfiniteC2Set where
  carrier := X.obj.V
  mulAction := finiteActionMulAction X
  isOpen_stabilizer x := by
    have hcont := (Action.isContinuous_def X.obj).1 X.property
    exact (hcont.comp (continuous_id.prodMk (continuous_const (y := x)))).isOpen_preimage
      {x} (show @IsOpen X.obj.V ⊥ {x} from trivial)

/-- A continuous discrete `ProfiniteC2`-set defines a presheaf `U ↦ Hom_G(U, E)` on `FiniteSite`. -/
abbrev continuousSetPresheaf (E : ContinuousProfiniteC2Set) : FiniteSiteᵒᵖ ⥤ Type 0 where
  obj U := ContinuousProfiniteC2Hom (finiteActionToContinuous (finiteSiteEquiv.functor.obj U.unop)) E
  map {U V} f := ↾fun α ↦
    { toFun := fun x ↦ α.toFun ((finiteSiteEquiv.functor.map f.unop).hom.hom x)
      map_smul' := fun g x ↦ by
        have hcomm := ConcreteCategory.congr_hom ((finiteSiteEquiv.functor.map f.unop).hom.comm g) x
        change α.toFun ((finiteSiteEquiv.functor.map f.unop).hom.hom
          (((finiteSiteEquiv.functor.obj V.unop).obj.ρ g).asHom x)) = _
        have hcomm' : (finiteSiteEquiv.functor.map f.unop).hom.hom
            (((finiteSiteEquiv.functor.obj V.unop).obj.ρ g).asHom x) =
            ((finiteSiteEquiv.functor.obj U.unop).obj.ρ g).asHom
              ((finiteSiteEquiv.functor.map f.unop).hom.hom x) := hcomm
        rw [hcomm']
        exact α.map_smul' g _ }
  map_id U := by
    apply ConcreteCategory.hom_ext; intro α
    apply ContinuousProfiniteC2Hom.ext; intro x
    change α.toFun ((finiteSiteEquiv.functor.map (𝟙 U.unop)).hom.hom x) = α.toFun x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext; intro α
    apply ContinuousProfiniteC2Hom.ext; intro x
    change α.toFun ((finiteSiteEquiv.functor.map (g.unop ≫ f.unop)).hom.hom x) = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- `continuousSetPresheaf E` is a sheaf for `finiteTopology`. -/
theorem isSheaf_continuousSetPresheaf (E : ContinuousProfiniteC2Set) :
    Presheaf.IsSheaf finiteTopology (continuousSetPresheaf E) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS x hx
  have hlift (u : finitePoints.obj U) :
      ∃ (Y : FiniteSite) (f : Y ⟶ U), S f ∧ ∃ y : finitePoints.obj Y,
        finitePoints.map f y = u := hS u
  have hcompat {Y₁ Y₂ : FiniteSite} {f₁ : Y₁ ⟶ U} {f₂ : Y₂ ⟶ U}
      (hf₁ : S f₁) (hf₂ : S f₂) {y₁ : finitePoints.obj Y₁} {y₂ : finitePoints.obj Y₂}
      (heq : finitePoints.map f₁ y₁ = finitePoints.map f₂ y₂) :
      (x f₁ hf₁).toFun y₁ = (x f₂ hf₂).toFun y₂ := by
    have hpull := (IsPullback.of_hasPullback f₁ f₂).map finitePoints
    obtain ⟨w, hw₁, hw₂⟩ := ((Types.isPullback_iff _ _ _ _).1 hpull).2.2 y₁ y₂ heq
    have h1 := hx (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hf₁ hf₂ pullback.condition
    have h1w := congrArg (fun α : (continuousSetPresheaf E).obj (op (pullback f₁ f₂)) ↦ α.toFun w) h1
    change (x f₁ hf₁).toFun (finitePoints.map (pullback.fst f₁ f₂) w) =
      (x f₂ hf₂).toFun (finitePoints.map (pullback.snd f₁ f₂) w) at h1w
    rw [hw₁, hw₂] at h1w
    exact h1w
  let gFun : finitePoints.obj U → E.carrier := fun u ↦
    let f := (hlift u).choose_spec.choose
    let hf := (hlift u).choose_spec.choose_spec.1
    let y := (hlift u).choose_spec.choose_spec.2.choose
    (x f hf).toFun y
  have hgFun_eq {Y : FiniteSite} {f : Y ⟶ U} (hf : S f) (y : finitePoints.obj Y) :
      gFun (finitePoints.map f y) = (x f hf).toFun y := by
    dsimp only [gFun]
    exact hcompat _ hf (hlift (finitePoints.map f y)).choose_spec.choose_spec.2.choose_spec
  let g : (continuousSetPresheaf E).obj (op U) :=
    { toFun := gFun
      map_smul' := fun a u ↦ by
        obtain ⟨Y, f, hf, y, rfl⟩ := hlift u
        have hcomm := ConcreteCategory.congr_hom ((finiteSiteEquiv.functor.map f).hom.comm a) y
        change gFun (((finiteSiteEquiv.functor.obj U).obj.ρ a).asHom (finitePoints.map f y)) = _
        have hcomm' : ((finiteSiteEquiv.functor.obj U).obj.ρ a).asHom (finitePoints.map f y) =
            finitePoints.map f (((finiteSiteEquiv.functor.obj Y).obj.ρ a).asHom y) := hcomm.symm
        rw [hcomm']
        rw [hgFun_eq hf, hgFun_eq hf]
        exact (x f hf).map_smul' a y }
  refine ⟨g, ?_, ?_⟩
  · intro Y f hf
    apply ContinuousProfiniteC2Hom.ext
    intro y
    exact hgFun_eq hf y
  · intro g' hg'
    apply ContinuousProfiniteC2Hom.ext
    intro u
    obtain ⟨Y, f, hf, y, rfl⟩ := hlift u
    have := congrArg (fun α : (continuousSetPresheaf E).obj (op Y) ↦ α.toFun y) (hg' f hf)
    exact this.trans (hgFun_eq hf y).symm

/-- The functor from continuous discrete `ProfiniteC2`-sets to ordinary sheaves on `FiniteSite`. -/
abbrev continuousSetToSheaf : ContinuousProfiniteC2Set ⥤ Sheaf finiteTopology (Type 0) where
  obj E := ⟨continuousSetPresheaf E, isSheaf_continuousSetPresheaf E⟩
  map {E₁ E₂} φ := ⟨{
    app U := ↾fun (α : (continuousSetPresheaf E₁).obj U) ↦
      ContinuousProfiniteC2Hom.mk (φ.toFun ∘ α.toFun) (fun a x ↦ by
        change φ.toFun (α.toFun (a • x)) = a • φ.toFun (α.toFun x)
        rw [α.map_smul', φ.map_smul'])
    naturality U V f := by
      apply ConcreteCategory.hom_ext; intro α
      apply ContinuousProfiniteC2Hom.ext; intro x
      rfl }⟩
  map_id _ := by
    apply InducedCategory.hom_ext; apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro α
    apply ContinuousProfiniteC2Hom.ext; intro x; rfl
  map_comp _ _ := by
    apply InducedCategory.hom_ext; apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro α
    apply ContinuousProfiniteC2Hom.ext; intro x; rfl

/-- The directed stalk `E(F) = colim_k F(O_k)` of an ordinary sheaf `F` on `FiniteSite`,
constructed directly following Hub #4081 comment 8023560211 (`@Yonoha`). -/
abbrev sheafStalkDiagram (F : Sheaf finiteTopology (Type 0)) : ℕ ⥤ Type 0 where
  obj k := F.obj.obj (op (levelOrbit k))
  map {k l} h := F.obj.map (levelProj (leOfHom h)).op
  map_id k := by
    have h1 : levelProjAction (le_refl k) = 𝟙 (levelOrbitAction k) := by
      apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; rfl
    have h : levelProj (le_refl k) = 𝟙 (levelOrbit k) := by
      dsimp only [levelProj, levelOrbit]
      rw [h1, finiteSiteEquiv.inverse.map_id]
    rw [h, op_id, F.obj.map_id]
  map_comp {k l m} h₁ h₂ := by
    have h1 : levelProjAction (leOfHom (h₁ ≫ h₂)) =
        levelProjAction (leOfHom h₂) ≫ levelProjAction (leOfHom h₁) := by
      apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; rfl
    have h : levelProj (leOfHom (h₁ ≫ h₂)) = levelProj (leOfHom h₂) ≫ levelProj (leOfHom h₁) := by
      dsimp only [levelProj, levelOrbit]
      rw [h1, finiteSiteEquiv.inverse.map_comp]
    rw [h, op_comp, F.obj.map_comp]

private theorem levelTranslate_comp_proj {k l : ℕ} (h : k ≤ l) (g : ProfiniteC2) :
    levelTranslate l g ≫ levelProj h = levelProj h ≫ levelTranslate k g := by
  have h1 : levelTranslateAction l g ≫ levelProjAction h =
      levelProjAction h ≫ levelTranslateAction k g := by
    apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; rfl
  dsimp only [levelTranslate, levelProj, levelOrbit]
  rw [← finiteSiteEquiv.inverse.map_comp, ← finiteSiteEquiv.inverse.map_comp, h1]

private theorem levelTranslate_one (k : ℕ) : levelTranslate k 1 = 𝟙 (levelOrbit k) := by
  have h : levelTranslateAction k 1 = 𝟙 (levelOrbitAction k) := by
    apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; funext m
    exact mul_one _
  dsimp only [levelTranslate, levelOrbit]
  rw [h, finiteSiteEquiv.inverse.map_id]

private theorem levelTranslate_mul (k : ℕ) (a b : ProfiniteC2) :
    levelTranslate k (a * b) = levelTranslate k a ≫ levelTranslate k b := by
  have h1 : levelTranslateAction k (a * b) =
      levelTranslateAction k a ≫ levelTranslateAction k b := by
    apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; funext m
    change (f : Fin k → C2) m * (a m.1 * b m.1) = ((f : Fin k → C2) m * a m.1) * b m.1
    rw [mul_assoc]
  dsimp only [levelTranslate, levelOrbit]
  rw [← finiteSiteEquiv.inverse.map_comp, h1]

/-- Every transition map `F(O_k) → F(O_l)` (`k ≤ l`) of a sheaf is injective, because
`levelProj : O_l ⟶ O_k` is surjective (a covering family). -/
theorem sheafStalkDiagram_map_injective (F : Sheaf finiteTopology (Type 0)) {k l : ℕ} (h : k ≤ l) :
    Function.Injective (F.obj.map (levelProj h).op) := by
  intro a b hab
  have hcov : Sieve.ofArrows (fun _ : Unit ↦ levelOrbit l) (fun _ ↦ levelProj h) ∈
      finiteTopology (levelOrbit k) := by
    intro x
    let u : Fin k → C2 := (levelOrbitComparison k).hom.hom.hom x
    let v : Fin l → C2 := fun m ↦ if hm : m.1 < k then u ⟨m.1, hm⟩ else 1
    refine ⟨levelOrbit l, levelProj h, Sieve.ofArrows_mk _ _ (),
      (levelOrbitComparison l).inv.hom.hom v, ?_⟩
    have hnat := (finiteSiteEquiv.counitIso.inv.naturality (levelProjAction h)).symm
    have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat) v
    change finitePoints.map (levelProj h) ((levelOrbitComparison l).inv.hom.hom v) =
      (levelOrbitComparison k).inv.hom.hom ((levelProjAction h).hom.hom v) at h1
    rw [h1]
    have hv : (levelProjAction h).hom.hom v = u := by
      funext m
      change (if hm : m.1 < k then u ⟨m.1, hm⟩ else 1) = u m
      simp [m.2]
    rw [hv]
    change ((levelOrbitComparison k).hom ≫ (levelOrbitComparison k).inv).hom.hom x = x
    rw [Iso.hom_inv_id]
    rfl
  have hsheaf := (isSheaf_iff_isSheaf_of_type finiteTopology F.obj).1 F.property _ hcov
  refine hsheaf.isSeparatedFor.ext fun Y f hf ↦ ?_
  obtain ⟨_, g, _, ⟨_⟩, rfl⟩ := hf
  rw [op_comp, Functor.map_comp]
  exact congrArg (F.obj.map g.op) hab

/-- Action of `g ∈ ProfiniteC2` on the colimit `colimit (sheafStalkDiagram F)`. -/
@[expose] def sheafStalkActCocone (F : Sheaf finiteTopology (Type 0)) (g : ProfiniteC2) :
    Cocone (sheafStalkDiagram F) where
  pt := colimit (sheafStalkDiagram F)
  ι :=
    { app := fun k ↦
        (F.obj.map (levelTranslate k g).op : (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
          colimit.ι (sheafStalkDiagram F) k
      naturality := fun {k l} h ↦ by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id]
        have hcomm : (sheafStalkDiagram F).map h ≫
            (F.obj.map (levelTranslate l g).op : (sheafStalkDiagram F).obj l ⟶ (sheafStalkDiagram F).obj l) =
            (F.obj.map (levelTranslate k g).op : (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
            (sheafStalkDiagram F).map h := by
          change F.obj.map (levelProj (leOfHom h)).op ≫ F.obj.map (levelTranslate l g).op =
            F.obj.map (levelTranslate k g).op ≫ F.obj.map (levelProj (leOfHom h)).op
          rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, levelTranslate_comp_proj]
        rw [← Category.assoc, hcomm, Category.assoc, colimit.w] }

@[expose] def sheafStalkAct (F : Sheaf finiteTopology (Type 0)) (g : ProfiniteC2) :
    colimit (sheafStalkDiagram F) ⟶ colimit (sheafStalkDiagram F) :=
  colimit.desc (sheafStalkDiagram F) (sheafStalkActCocone F g)

theorem sheafStalkAct_ι (F : Sheaf finiteTopology (Type 0)) (g : ProfiniteC2) (k : ℕ)
    (a : (sheafStalkDiagram F).obj k) :
    sheafStalkAct F g (colimit.ι (sheafStalkDiagram F) k a) =
      colimit.ι (sheafStalkDiagram F) k (F.obj.map (levelTranslate k g).op a) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (sheafStalkActCocone F g) k) a

theorem sheafStalkAct_one (F : Sheaf finiteTopology (Type 0)) :
    sheafStalkAct F 1 = 𝟙 (colimit (sheafStalkDiagram F)) := by
  apply colimit.hom_ext; intro k
  rw [sheafStalkAct, colimit.ι_desc, Category.comp_id]
  change (F.obj.map (levelTranslate k 1).op : (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
    colimit.ι (sheafStalkDiagram F) k = colimit.ι (sheafStalkDiagram F) k
  rw [levelTranslate_one, op_id, F.obj.map_id]
  exact Category.id_comp _

theorem sheafStalkAct_mul (F : Sheaf finiteTopology (Type 0)) (a b : ProfiniteC2) :
    sheafStalkAct F (a * b) = sheafStalkAct F b ≫ sheafStalkAct F a := by
  apply colimit.hom_ext; intro k
  rw [sheafStalkAct, colimit.ι_desc, sheafStalkAct, colimit.ι_desc_assoc]
  change (F.obj.map (levelTranslate k (a * b)).op :
      (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
    colimit.ι (sheafStalkDiagram F) k =
    ((F.obj.map (levelTranslate k b).op :
      (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
      colimit.ι (sheafStalkDiagram F) k) ≫ sheafStalkAct F a
  rw [Category.assoc, sheafStalkAct, colimit.ι_desc]
  change (F.obj.map (levelTranslate k (a * b)).op :
      (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
    colimit.ι (sheafStalkDiagram F) k =
    (F.obj.map (levelTranslate k b).op :
      (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
    (F.obj.map (levelTranslate k a).op :
      (sheafStalkDiagram F).obj k ⟶ (sheafStalkDiagram F).obj k) ≫
    colimit.ι (sheafStalkDiagram F) k
  rw [← Category.assoc]
  congr 1
  rw [levelTranslate_mul, op_comp, F.obj.map_comp]

/-- The `MulAction` of `ProfiniteC2` on `colimit (sheafStalkDiagram F)`. -/
@[instance_reducible, expose] def sheafStalkMulAction (F : Sheaf finiteTopology (Type 0)) :
    MulAction ProfiniteC2 (colimit (sheafStalkDiagram F)) where
  smul g x := sheafStalkAct F g x
  one_smul x := ConcreteCategory.congr_hom (sheafStalkAct_one F) x
  mul_smul a b x := ConcreteCategory.congr_hom (sheafStalkAct_mul F a b) x

instance instMulActionSheafStalk (F : Sheaf finiteTopology (Type 0)) :
    MulAction ProfiniteC2 (colimit (sheafStalkDiagram F)) :=
  sheafStalkMulAction F

/-- The continuous discrete `ProfiniteC2`-set reconstructed from an ordinary sheaf `F`. -/
abbrev sheafToContinuousObj (F : Sheaf finiteTopology (Type 0)) : ContinuousProfiniteC2Set where
  carrier := colimit (sheafStalkDiagram F)
  mulAction := sheafStalkMulAction F
  isOpen_stabilizer x := by
    obtain ⟨k, a, rfl⟩ :=
      Types.jointly_surjective_of_isColimit (colimit.isColimit (sheafStalkDiagram F)) x
    let : MulAction ProfiniteC2 (colimit (sheafStalkDiagram F)) := sheafStalkMulAction F
    have hle : (levelSubgroup k).toSubgroup ≤
        MulAction.stabilizer ProfiniteC2 (colimit.ι (sheafStalkDiagram F) k a) := by
      intro g hg
      change sheafStalkAct F g (colimit.ι (sheafStalkDiagram F) k a) =
        colimit.ι (sheafStalkDiagram F) k a
      rw [sheafStalkAct_ι]
      have htr : levelTranslate k g = 𝟙 (levelOrbit k) := by
        have h : levelTranslateAction k g = 𝟙 (levelOrbitAction k) := by
          apply InducedCategory.hom_ext; apply Action.Hom.ext; ext f; funext m
          change (f : Fin k → C2) m * g m.1 = (f : Fin k → C2) m
          rw [mem_levelSubgroup_iff.1 hg m.1 m.2, mul_one]
        dsimp only [levelTranslate, levelOrbit]
        rw [h, finiteSiteEquiv.inverse.map_id]
      rw [htr, op_id, F.obj.map_id]
      rfl
    exact Subgroup.isOpen_mono hle (levelSubgroup k).isOpen

@[expose] def sheafStalkDiagramMap {F₁ F₂ : Sheaf finiteTopology (Type 0)} (φ : F₁ ⟶ F₂) :
    sheafStalkDiagram F₁ ⟶ sheafStalkDiagram F₂ where
  app k := φ.hom.app (op (levelOrbit k))
  naturality {_k _l} h := φ.hom.naturality (levelProj (leOfHom h)).op

/-- The functor from ordinary sheaves on `FiniteSite` to continuous discrete `ProfiniteC2`-sets. -/
abbrev sheafToContinuous : Sheaf finiteTopology (Type 0) ⥤ ContinuousProfiniteC2Set where
  obj := sheafToContinuousObj
  map {F₁ F₂} φ :=
    { toFun := colimMap (sheafStalkDiagramMap φ)
      map_smul' := fun g x ↦ by
        obtain ⟨k, a, rfl⟩ :=
          Types.jointly_surjective_of_isColimit (colimit.isColimit (sheafStalkDiagram F₁)) x
        have h1 : colimMap (sheafStalkDiagramMap φ) (colimit.ι (sheafStalkDiagram F₁) k a) =
            colimit.ι (sheafStalkDiagram F₂) k (φ.hom.app (op (levelOrbit k)) a) :=
          ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap φ) k) a
        change colimMap (sheafStalkDiagramMap φ)
            (sheafStalkAct F₁ g (colimit.ι (sheafStalkDiagram F₁) k a)) =
          sheafStalkAct F₂ g
            (colimMap (sheafStalkDiagramMap φ) (colimit.ι (sheafStalkDiagram F₁) k a))
        rw [sheafStalkAct_ι, h1, sheafStalkAct_ι]
        have h2 := ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap φ) k)
          (F₁.obj.map (levelTranslate k g).op a)
        exact h2.trans (congrArg (colimit.ι (sheafStalkDiagram F₂) k)
          (ConcreteCategory.congr_hom (φ.hom.naturality (levelTranslate k g).op) a)) }
  map_id F := by
    apply ContinuousProfiniteC2Hom.ext; intro x
    obtain ⟨k, a, rfl⟩ :=
      Types.jointly_surjective_of_isColimit (colimit.isColimit (sheafStalkDiagram F)) x
    exact ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap (𝟙 F)) k) a
  map_comp {F₁ F₂ F₃} f g := by
    apply ContinuousProfiniteC2Hom.ext; intro x
    obtain ⟨k, a, rfl⟩ :=
      Types.jointly_surjective_of_isColimit (colimit.isColimit (sheafStalkDiagram F₁)) x
    have h1 : colimMap (sheafStalkDiagramMap (f ≫ g)) (colimit.ι (sheafStalkDiagram F₁) k a) =
        colimit.ι (sheafStalkDiagram F₃) k ((f ≫ g).hom.app (op (levelOrbit k)) a) :=
      ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap (f ≫ g)) k) a
    have h2 : colimMap (sheafStalkDiagramMap f) (colimit.ι (sheafStalkDiagram F₁) k a) =
        colimit.ι (sheafStalkDiagram F₂) k (f.hom.app (op (levelOrbit k)) a) :=
      ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap f) k) a
    have h3 : colimMap (sheafStalkDiagramMap g)
          (colimit.ι (sheafStalkDiagram F₂) k (f.hom.app (op (levelOrbit k)) a)) =
        colimit.ι (sheafStalkDiagram F₃) k (g.hom.app (op (levelOrbit k)) (f.hom.app (op (levelOrbit k)) a)) :=
      ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap g) k)
        (f.hom.app (op (levelOrbit k)) a)
    change colimMap (sheafStalkDiagramMap (f ≫ g)) (colimit.ι (sheafStalkDiagram F₁) k a) =
      colimMap (sheafStalkDiagramMap g)
        (colimMap (sheafStalkDiagramMap f) (colimit.ι (sheafStalkDiagram F₁) k a))
    rw [h1, h2, h3]
    rfl

/-- Helper: in `sheafStalkDiagram F`, two elements at stage `k` become equal in the colimit iff
they are already equal at stage `k`. -/
private theorem sheafStalk_ι_injective (F : Sheaf finiteTopology (Type 0)) (k : ℕ) :
    Function.Injective (colimit.ι (sheafStalkDiagram F) k) := by
  intro a b hab
  obtain ⟨l, h₁, h₂, heq⟩ :=
    (Types.FilteredColimit.colimit_eq_iff (sheafStalkDiagram F)).1 hab
  have hle : k ≤ l := leOfHom h₁
  have h12 : h₁ = h₂ := Subsingleton.elim _ _
  subst h12
  exact sheafStalkDiagram_map_injective F hle heq

/-- An element of `sheafToContinuousObj F` fixed by `levelSubgroup k` already lives at stage `k`. -/
private theorem exists_stage_of_fixed (F : Sheaf finiteTopology (Type 0)) (k : ℕ)
    (x : (sheafToContinuousObj F).carrier) (hx : ∀ g ∈ levelSubgroup k, g • x = x) :
    ∃ a : F.obj.obj (op (levelOrbit k)), colimit.ι (sheafStalkDiagram F) k a = x := by
  obtain ⟨m, b, rfl⟩ :=
    Types.jointly_surjective_of_isColimit (colimit.isColimit (sheafStalkDiagram F)) x
  let l := max k m
  have hkl : k ≤ l := le_max_left _ _
  have hml : m ≤ l := le_max_right _ _
  let c : F.obj.obj (op (levelOrbit l)) := F.obj.map (levelProj hml).op b
  have hc_eq : colimit.ι (sheafStalkDiagram F) l c =
      (colimit.cocone (sheafStalkDiagram F)).ι.app m b :=
    ConcreteCategory.congr_hom (colimit.w (sheafStalkDiagram F) (homOfLE hml)) b
  have hc_fix : ∀ g ∈ levelSubgroup k, F.obj.map (levelTranslate l g).op c = c := by
    intro g hg
    apply sheafStalk_ι_injective F l
    have hsmul : sheafStalkAct F g (colimit.ι (sheafStalkDiagram F) l c) =
        colimit.ι (sheafStalkDiagram F) l (F.obj.map (levelTranslate l g).op c) :=
      sheafStalkAct_ι F g l c
    have hact : sheafStalkAct F g (colimit.ι (sheafStalkDiagram F) l c) =
        colimit.ι (sheafStalkDiagram F) l c :=
      (congrArg (sheafStalkAct F g) hc_eq).trans ((hx g hg).trans hc_eq.symm)
    exact hsmul.symm.trans hact
  have hcov : Sieve.ofArrows (fun _ : Unit ↦ levelOrbit l) (fun _ ↦ levelProj hkl) ∈
      finiteTopology (levelOrbit k) := by
    intro u
    let u' : Fin k → C2 := (levelOrbitComparison k).hom.hom.hom u
    let v : Fin l → C2 := fun r ↦ if hr : r.1 < k then u' ⟨r.1, hr⟩ else 1
    refine ⟨levelOrbit l, levelProj hkl, Sieve.ofArrows_mk _ _ (),
      (levelOrbitComparison l).inv.hom.hom v, ?_⟩
    have hnat := (finiteSiteEquiv.counitIso.inv.naturality (levelProjAction hkl)).symm
    have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat) v
    change finitePoints.map (levelProj hkl)
        ((levelOrbitComparison l).inv.hom.hom v) =
      (levelOrbitComparison k).inv.hom.hom ((levelProjAction hkl).hom.hom v) at h1
    rw [h1]
    have hv : (levelProjAction hkl).hom.hom v = u' := by
      funext r
      change (if hr : r.1 < k then u' ⟨r.1, hr⟩ else 1) = u' r
      simp [r.2]
    rw [hv]
    change ((levelOrbitComparison k).hom ≫ (levelOrbitComparison k).inv).hom.hom u = u
    rw [Iso.hom_inv_id]
    rfl
  have hsheaf := (isSheaf_iff_isSheaf_of_type finiteTopology F.obj).1 F.property _ hcov
  have hpair : ∀ {Y₀ : FiniteSite} (f₁ f₂ : Y₀ ⟶ levelOrbit l),
      f₁ ≫ levelProj hkl = f₂ ≫ levelProj hkl →
      F.obj.map f₁.op c = F.obj.map f₂.op c := by
    intro Y₀ f₁ f₂ hEq
    obtain ⟨r, hr⟩ := exists_level_trivial (finiteSiteEquiv.functor.obj Y₀)
    have hcovY : Sieve.ofArrows (fun _ : finitePoints.obj Y₀ ↦ levelOrbit r)
        (fun y ↦ finiteSiteEquiv.functor.preimage
          ((levelOrbitComparison r).hom ≫
            fromLevelOrbitAction r (finiteSiteEquiv.functor.obj Y₀) hr y)) ∈
        finiteTopology Y₀ := by
      intro y
      let φ : levelOrbit r ⟶ Y₀ := finiteSiteEquiv.functor.preimage
        ((levelOrbitComparison r).hom ≫
          fromLevelOrbitAction r (finiteSiteEquiv.functor.obj Y₀) hr y)
      refine ⟨levelOrbit r, φ, Sieve.ofArrows_mk _ _ y,
        (levelOrbitComparison r).inv.hom.hom (levelBasepoint r), ?_⟩
      change (finiteSiteEquiv.functor.map φ).hom.hom
        ((levelOrbitComparison r).inv.hom.hom (levelBasepoint r)) = y
      rw [Functor.map_preimage]
      change ((levelOrbitComparison r).inv ≫ (levelOrbitComparison r).hom ≫
        fromLevelOrbitAction r (finiteSiteEquiv.functor.obj Y₀) hr y).hom.hom (levelBasepoint r) = y
      rw [Iso.inv_hom_id_assoc]
      exact fromLevelOrbitAction_basepoint r _ hr y
    have hsep := ((isSheaf_iff_isSheaf_of_type finiteTopology F.obj).1 F.property _ hcovY).isSeparatedFor
    refine hsep.ext fun Z h hh ↦ ?_
    obtain ⟨_, t, _, ⟨y⟩, rfl⟩ := hh
    rw [op_comp, Functor.map_comp]
    apply congrArg (F.obj.map t.op)
    let q : levelOrbit r ⟶ Y₀ := finiteSiteEquiv.functor.preimage
      ((levelOrbitComparison r).hom ≫
        fromLevelOrbitAction r (finiteSiteEquiv.functor.obj Y₀) hr y)
    let p₁ : levelOrbit r ⟶ levelOrbit l := q ≫ f₁
    let p₂ : levelOrbit r ⟶ levelOrbit l := q ≫ f₂
    have hp : p₁ ≫ levelProj hkl = p₂ ≫ levelProj hkl := by
      dsimp only [p₁, p₂]
      rw [Category.assoc, Category.assoc, hEq]
    let p₁' : levelOrbitAction r ⟶ levelOrbitAction l :=
      (levelOrbitComparison r).inv ≫ finiteSiteEquiv.functor.map p₁ ≫ (levelOrbitComparison l).hom
    let p₂' : levelOrbitAction r ⟶ levelOrbitAction l :=
      (levelOrbitComparison r).inv ≫ finiteSiteEquiv.functor.map p₂ ≫ (levelOrbitComparison l).hom
    let v₁ : Fin l → C2 := p₁'.hom.hom (levelBasepoint r)
    let v₂ : Fin l → C2 := p₂'.hom.hom (levelBasepoint r)
    let g : ProfiniteC2 := fun m ↦ if hm : m < l then (v₁ ⟨m, hm⟩)⁻¹ * v₂ ⟨m, hm⟩ else 1
    have hg_mem : g ∈ levelSubgroup k := by
      rw [mem_levelSubgroup_iff]
      intro m hm
      have hml' : m < l := lt_of_lt_of_le hm hkl
      have hp' : p₁' ≫ levelProjAction hkl = p₂' ≫ levelProjAction hkl := by
        have hcomp : finiteSiteEquiv.functor.map (p₁ ≫ levelProj hkl) =
            finiteSiteEquiv.functor.map (p₂ ≫ levelProj hkl) := congrArg _ hp
        simp only [Functor.map_comp] at hcomp
        dsimp only [p₁', p₂']
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        have h1 : (levelOrbitComparison l).hom ≫ levelProjAction hkl =
            finiteSiteEquiv.functor.map (levelProj hkl) ≫ (levelOrbitComparison k).hom :=
          (finiteSiteEquiv.counitIso.hom.naturality (levelProjAction hkl)).symm
        rw [h1, ← Category.assoc (finiteSiteEquiv.functor.map p₁),
          ← Category.assoc (finiteSiteEquiv.functor.map p₂), hcomp]
      have hv_eq := congrFun (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hp')
        (levelBasepoint r)) ⟨m, hm⟩
      change v₁ ⟨m, hml'⟩ = v₂ ⟨m, hml'⟩ at hv_eq
      simp [g, hml', hv_eq]
    have htr_eq : p₁' ≫ levelTranslateAction l g = p₂' := by
      apply levelOrbitAction_hom_ext
      funext m
      change v₁ m * g m.1 = v₂ m
      simp [g, m.2]
    have htr_site : p₁ ≫ levelTranslate l g = p₂ := by
      apply finiteSiteEquiv.functor.map_injective
      rw [Functor.map_comp]
      have hnat : finiteSiteEquiv.functor.map (levelTranslate l g) ≫ (levelOrbitComparison l).hom =
          (levelOrbitComparison l).hom ≫ levelTranslateAction l g :=
        finiteSiteEquiv.counitIso.hom.naturality (levelTranslateAction l g)
      have hcancel : (levelOrbitComparison r).inv ≫
          (finiteSiteEquiv.functor.map p₁ ≫ finiteSiteEquiv.functor.map (levelTranslate l g)) ≫
          (levelOrbitComparison l).hom =
          (levelOrbitComparison r).inv ≫ finiteSiteEquiv.functor.map p₂ ≫
          (levelOrbitComparison l).hom := by
        calc
          _ = (levelOrbitComparison r).inv ≫ finiteSiteEquiv.functor.map p₁ ≫
              ((levelOrbitComparison l).hom ≫ levelTranslateAction l g) := by
            rw [Category.assoc, hnat]
          _ = p₁' ≫ levelTranslateAction l g := by simp [p₁', Category.assoc]
          _ = p₂' := htr_eq
          _ = _ := by simp [p₂']
      exact (cancel_epi (levelOrbitComparison r).inv).1
        ((cancel_mono (levelOrbitComparison l).hom).1 hcancel)
    have hL : F.obj.map q.op (F.obj.map f₁.op c) = F.obj.map p₁.op c := by
      dsimp only [p₁]; rw [op_comp, F.obj.map_comp]; rfl
    have hR : F.obj.map q.op (F.obj.map f₂.op c) = F.obj.map p₂.op c := by
      dsimp only [p₂]; rw [op_comp, F.obj.map_comp]; rfl
    have hstep : F.obj.map p₁.op c = F.obj.map p₂.op c := by
      have hcomp : F.obj.map (p₁ ≫ levelTranslate l g).op c =
          F.obj.map p₁.op (F.obj.map (levelTranslate l g).op c) := by
        rw [op_comp, F.obj.map_comp]; rfl
      rw [← htr_site, hcomp]
      exact congrArg (F.obj.map p₁.op) (hc_fix g hg_mem).symm
    exact hL.trans (hstep.trans hR.symm)
  have hf_decomp {Y : FiniteSite} {f : Y ⟶ levelOrbit k}
      (hf : (Sieve.ofArrows (fun _ : Unit ↦ levelOrbit l) (fun _ ↦ levelProj hkl)).arrows f) :
      ∃ g : Y ⟶ levelOrbit l, g ≫ levelProj hkl = f := by
    obtain ⟨_, g, _, ⟨_⟩, rfl⟩ := hf
    exact ⟨g, rfl⟩
  let fam : Presieve.FamilyOfElements F.obj
      (Sieve.ofArrows (fun _ : Unit ↦ levelOrbit l) (fun _ ↦ levelProj hkl)).arrows :=
    fun _ _ hf ↦ F.obj.map (hf_decomp hf).choose.op c
  have hfam_compat : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hEq
    have h1 : F.obj.map g₁.op (F.obj.map (hf_decomp hf₁).choose.op c) =
        F.obj.map (g₁ ≫ (hf_decomp hf₁).choose).op c := by
      rw [op_comp, F.obj.map_comp]; rfl
    have h2 : F.obj.map g₂.op (F.obj.map (hf_decomp hf₂).choose.op c) =
        F.obj.map (g₂ ≫ (hf_decomp hf₂).choose).op c := by
      rw [op_comp, F.obj.map_comp]; rfl
    change F.obj.map g₁.op (F.obj.map (hf_decomp hf₁).choose.op c) =
      F.obj.map g₂.op (F.obj.map (hf_decomp hf₂).choose.op c)
    rw [h1, h2]
    apply hpair
    rw [Category.assoc, Category.assoc, (hf_decomp hf₁).choose_spec, (hf_decomp hf₂).choose_spec]
    exact hEq
  obtain ⟨a, ha, _⟩ := hsheaf fam hfam_compat
  refine ⟨a, ?_⟩
  have hproj : F.obj.map (levelProj hkl).op a = c := by
    have hmem := Sieve.ofArrows_mk (fun _ : Unit ↦ levelOrbit l) (fun _ ↦ levelProj hkl) ()
    have h1 : F.obj.map (levelProj hkl).op a = F.obj.map (hf_decomp hmem).choose.op c :=
      ha (levelProj hkl) hmem
    rw [h1]
    have hfac := (hf_decomp hmem).choose_spec
    have := hpair _ (𝟙 (levelOrbit l)) (hfac.trans (Category.id_comp _).symm)
    rw [op_id, F.obj.map_id] at this
    exact this
  calc
    colimit.ι (sheafStalkDiagram F) k a =
        colimit.ι (sheafStalkDiagram F) l (F.obj.map (levelProj hkl).op a) :=
      (ConcreteCategory.congr_hom (colimit.w (sheafStalkDiagram F) (homOfLE hkl)) a).symm
    _ = colimit.ι (sheafStalkDiagram F) l c := by rw [hproj]
    _ = colimit.ι (sheafStalkDiagram F) m b := hc_eq

/-- Evaluation cocone defining the counit `sheafToContinuousObj (continuousSetToSheaf.obj E) ⟶ E`. -/
@[expose] def counitEvalCocone (E : ContinuousProfiniteC2Set) :
    Cocone (sheafStalkDiagram (continuousSetToSheaf.obj E)) where
  pt := E.carrier
  ι :=
    { app := fun k ↦ ↾fun (α : (continuousSetPresheaf E).obj (op (levelOrbit k))) ↦
        α.toFun ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k))
      naturality := fun {k l} h ↦ by
        apply ConcreteCategory.hom_ext
        intro (α : (continuousSetPresheaf E).obj (op (levelOrbit k)))
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        change α.toFun ((finiteSiteEquiv.functor.map (levelProj (leOfHom h))).hom.hom
          ((levelOrbitComparison l).inv.hom.hom (levelBasepoint l))) =
          α.toFun ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k))
        have hnat := (finiteSiteEquiv.counitIso.inv.naturality (levelProjAction (leOfHom h))).symm
        have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat) (levelBasepoint l)
        change (finiteSiteEquiv.functor.map (levelProj (leOfHom h))).hom.hom
          ((levelOrbitComparison l).inv.hom.hom (levelBasepoint l)) =
          (levelOrbitComparison k).inv.hom.hom ((levelProjAction (leOfHom h)).hom.hom (levelBasepoint l)) at h1
        rw [h1]
        rfl }

/-- Evaluation at the basepoint identifies `sheafToContinuousObj (continuousSetToSheaf.obj E) ≅ E`. -/
def counitContinuousIso (E : ContinuousProfiniteC2Set) :
    sheafToContinuousObj (continuousSetToSheaf.obj E) ≅ E := by
  let D := sheafStalkDiagram (continuousSetToSheaf.obj E)
  let evalCocone : Cocone D := counitEvalCocone E
  let toFun : (sheafToContinuousObj (continuousSetToSheaf.obj E)).carrier → E.carrier :=
    colimit.desc D evalCocone
  have htoFun_ι (k : ℕ) (α : (continuousSetPresheaf E).obj (op (levelOrbit k))) :
      toFun (colimit.ι D k α) = α.toFun ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) :=
    ConcreteCategory.congr_hom (colimit.ι_desc evalCocone k) α
  have htoFun_smul (g : ProfiniteC2) (x : (sheafToContinuousObj (continuousSetToSheaf.obj E)).carrier) :
      toFun (g • x) = g • toFun x := by
    obtain ⟨k, α, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x
    have hL : g • colimit.ι D k α =
        colimit.ι D k ((continuousSetPresheaf E).map (levelTranslate k g).op α) :=
      sheafStalkAct_ι (continuousSetToSheaf.obj E) g k α
    change toFun (g • colimit.ι D k α) = g • toFun (colimit.ι D k α)
    rw [hL, htoFun_ι, htoFun_ι]
    change α.toFun ((finiteSiteEquiv.functor.map (levelTranslate k g)).hom.hom
      ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k))) = _
    have hnat := (finiteSiteEquiv.counitIso.inv.naturality (levelTranslateAction k g)).symm
    have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat) (levelBasepoint k)
    change (finiteSiteEquiv.functor.map (levelTranslate k g)).hom.hom
      ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) =
      (levelOrbitComparison k).inv.hom.hom ((levelTranslateAction k g).hom.hom (levelBasepoint k)) at h1
    rw [h1]
    have h2 : (levelTranslateAction k g).hom.hom (levelBasepoint k) =
        ((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k) := by
      funext m
      change 1 * g m.1 = g m.1 * 1
      rw [one_mul, mul_one]
    rw [h2]
    have hcomm : (levelOrbitComparison k).inv.hom.hom
        (((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k)) =
        ((finiteSiteEquiv.functor.obj (levelOrbit k)).obj.ρ g).asHom
          ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) :=
      ConcreteCategory.congr_hom ((levelOrbitComparison k).inv.hom.comm g) (levelBasepoint k)
    change α.toFun ((levelOrbitComparison k).inv.hom.hom
      (((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k))) = _
    rw [hcomm]
    exact α.map_smul' g _
  have hbij : Function.Bijective toFun := by
    constructor
    · intro x y hxy
      obtain ⟨k₁, α₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x
      obtain ⟨k₂, α₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) y
      let k := max k₁ k₂
      have h1 : colimit.ι D k₁ α₁ = colimit.ι D k (D.map (homOfLE (le_max_left _ _)) α₁) :=
        (ConcreteCategory.congr_hom (colimit.w D (homOfLE (le_max_left _ _))) α₁).symm
      have h2 : colimit.ι D k₂ α₂ = colimit.ι D k (D.map (homOfLE (le_max_right _ _)) α₂) :=
        (ConcreteCategory.congr_hom (colimit.w D (homOfLE (le_max_right _ _))) α₂).symm
      change toFun (colimit.ι D k₁ α₁) = toFun (colimit.ι D k₂ α₂) at hxy
      change colimit.ι D k₁ α₁ = colimit.ι D k₂ α₂
      rw [h1, h2] at hxy ⊢
      congr 1
      rw [htoFun_ι, htoFun_ι] at hxy
      apply ContinuousProfiniteC2Hom.ext
      intro u
      let v : Fin k → C2 := (levelOrbitComparison k).hom.hom.hom u
      let g : ProfiniteC2 := padTuple v
      have hv : v = ((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k) := by
        funext m
        change v m = g m.1 * (1 : C2)
        simp [g, padTuple, m.2]
      have hu : u = g • (levelOrbitComparison k).inv.hom.hom (levelBasepoint k) := by
        have hcomm := ConcreteCategory.congr_hom ((levelOrbitComparison k).inv.hom.comm g) (levelBasepoint k)
        have hinv : (levelOrbitComparison k).inv.hom.hom v = u := by
          change ((levelOrbitComparison k).hom ≫ (levelOrbitComparison k).inv).hom.hom u = u
          rw [Iso.hom_inv_id]; rfl
        rw [← hinv, hv]
        exact hcomm
      change (D.map _ α₁).toFun u = (D.map _ α₂).toFun u
      rw [hu, ContinuousProfiniteC2Hom.map_smul', ContinuousProfiniteC2Hom.map_smul', hxy]
    · intro e
      let H : OpenSubgroup ProfiniteC2 :=
        ⟨MulAction.stabilizer ProfiniteC2 e, E.isOpen_stabilizer e⟩
      obtain ⟨k, hk⟩ := exists_levelSubgroup_le H
      let α : (continuousSetPresheaf E).obj (op (levelOrbit k)) :=
        { toFun := fun u ↦ padTuple ((levelOrbitComparison k).hom.hom.hom u) • e
          map_smul' := fun g u ↦ by
            have hcomm : (levelOrbitComparison k).hom.hom.hom
                (((finiteSiteEquiv.functor.obj (levelOrbit k)).obj.ρ g).asHom u) =
                ((levelOrbitAction k).obj.ρ g).asHom ((levelOrbitComparison k).hom.hom.hom u) :=
              ConcreteCategory.congr_hom ((levelOrbitComparison k).hom.hom.comm g) u
            change padTuple ((levelOrbitComparison k).hom.hom.hom
              (((finiteSiteEquiv.functor.obj (levelOrbit k)).obj.ρ g).asHom u)) • e =
              g • (padTuple ((levelOrbitComparison k).hom.hom.hom u) • e)
            rw [hcomm, ← mul_smul]
            let f : Fin k → C2 := (levelOrbitComparison k).hom.hom.hom u
            have hmem : (g * padTuple f)⁻¹ * padTuple (fun m ↦ g m.1 * f m) ∈ levelSubgroup k := by
              rw [mem_levelSubgroup_iff]
              intro m hm
              change (g m * padTuple f m)⁻¹ * padTuple (fun m ↦ g m.1 * f m) m = 1
              simp [padTuple, hm]
            have hfix : ((g * padTuple f)⁻¹ * padTuple (fun m ↦ g m.1 * f m)) • e = e := hk hmem
            have hcomp : padTuple (fun m ↦ g m.1 * f m) =
                (g * padTuple f) * ((g * padTuple f)⁻¹ * padTuple (fun m ↦ g m.1 * f m)) := by
              simp [mul_assoc]
            change padTuple (fun m ↦ g m.1 * f m) • e = (g * padTuple f) • e
            rw [hcomp, mul_smul, hfix] }
      refine ⟨colimit.ι D k α, ?_⟩
      rw [htoFun_ι]
      have hinv : (levelOrbitComparison k).hom.hom.hom
          ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) = levelBasepoint k := by
        change ((levelOrbitComparison k).inv ≫ (levelOrbitComparison k).hom).hom.hom (levelBasepoint k) = _
        rw [Iso.inv_hom_id]; rfl
      change padTuple ((levelOrbitComparison k).hom.hom.hom
        ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k))) • e = e
      rw [hinv]
      have hone : padTuple (levelBasepoint k) = 1 := by
        funext m; simp [padTuple, levelBasepoint]
      rw [hone, one_smul]
  let eqv := Equiv.ofBijective toFun hbij
  exact
    { hom := ⟨eqv, htoFun_smul⟩
      inv :=
        ⟨eqv.symm, fun g e ↦ eqv.injective (by
          change toFun (eqv.symm (g • e)) = toFun (g • eqv.symm e)
          rw [htoFun_smul]
          exact (eqv.apply_symm_apply _).trans (congrArg (g • ·) (eqv.apply_symm_apply _).symm))⟩
      hom_inv_id := ContinuousProfiniteC2Hom.ext fun x ↦ eqv.symm_apply_apply x
      inv_hom_id := ContinuousProfiniteC2Hom.ext fun e ↦ eqv.apply_symm_apply e }

/-- Canonical comparison `F ⟶ continuousSetPresheaf (sheafToContinuousObj F)`. -/
@[expose] def unitSheafHom (F : Sheaf finiteTopology (Type 0)) :
    F.obj ⟶ continuousSetPresheaf (sheafToContinuousObj F) where
  app U := ↾fun s ↦
    let k := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose
    let hk := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose_spec
    ContinuousProfiniteC2Hom.mk
      (fun u ↦
        let f : levelOrbit k ⟶ U.unop := finiteSiteEquiv.functor.preimage
          ((levelOrbitComparison k).hom ≫
            fromLevelOrbitAction k (finiteSiteEquiv.functor.obj U.unop) hk u)
        colimit.ι (sheafStalkDiagram F) k (F.obj.map f.op s))
      (fun g u ↦ by
        let f₁ : levelOrbit k ⟶ U.unop := finiteSiteEquiv.functor.preimage
          ((levelOrbitComparison k).hom ≫
            fromLevelOrbitAction k (finiteSiteEquiv.functor.obj U.unop) hk u)
        let f₂ : levelOrbit k ⟶ U.unop := finiteSiteEquiv.functor.preimage
          ((levelOrbitComparison k).hom ≫
            fromLevelOrbitAction k (finiteSiteEquiv.functor.obj U.unop) hk
              (((finiteSiteEquiv.functor.obj U.unop).obj.ρ g).asHom u))
        have hf_eq : levelTranslate k g ≫ f₁ = f₂ := by
          apply finiteSiteEquiv.functor.map_injective
          rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
          have hnat : finiteSiteEquiv.functor.map (levelTranslate k g) ≫
              (levelOrbitComparison k).hom =
              (levelOrbitComparison k).hom ≫ levelTranslateAction k g :=
            finiteSiteEquiv.counitIso.hom.naturality (levelTranslateAction k g)
          rw [← Category.assoc, hnat, Category.assoc]
          congr 1
          apply levelOrbitAction_hom_ext
          change (fromLevelOrbitAction k _ hk u).hom.hom
              ((levelTranslateAction k g).hom.hom (levelBasepoint k)) =
            (fromLevelOrbitAction k _ hk _).hom.hom (levelBasepoint k)
          rw [fromLevelOrbitAction_basepoint]
          have htr : (levelTranslateAction k g).hom.hom (levelBasepoint k) =
              ((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k) := by
            funext m; change 1 * g m.1 = g m.1 * 1; rw [one_mul, mul_one]
          rw [htr]
          have hcomm : (fromLevelOrbitAction k _ hk u).hom.hom
              (((levelOrbitAction k).obj.ρ g).asHom (levelBasepoint k)) =
              ((finiteSiteEquiv.functor.obj U.unop).obj.ρ g).asHom
                ((fromLevelOrbitAction k _ hk u).hom.hom (levelBasepoint k)) :=
            ConcreteCategory.congr_hom
              ((fromLevelOrbitAction k _ hk u).hom.comm g) (levelBasepoint k)
          rw [hcomm, fromLevelOrbitAction_basepoint]
        have hsmul : g • colimit.ι (sheafStalkDiagram F) k (F.obj.map f₁.op s) =
            colimit.ι (sheafStalkDiagram F) k
              (F.obj.map (levelTranslate k g).op (F.obj.map f₁.op s)) :=
          sheafStalkAct_ι F g k _
        change colimit.ι (sheafStalkDiagram F) k (F.obj.map f₂.op s) =
          g • colimit.ι (sheafStalkDiagram F) k (F.obj.map f₁.op s)
        rw [hsmul]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, hf_eq])
  naturality {U V} p := by
    apply ConcreteCategory.hom_ext; intro s
    apply ContinuousProfiniteC2Hom.ext; intro v
    let kU := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose
    let hkU := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose_spec
    let kV := (exists_level_trivial (finiteSiteEquiv.functor.obj V.unop)).choose
    let hkV := (exists_level_trivial (finiteSiteEquiv.functor.obj V.unop)).choose_spec
    let k := max kU kV
    let fV : levelOrbit kV ⟶ V.unop := finiteSiteEquiv.functor.preimage
      ((levelOrbitComparison kV).hom ≫
        fromLevelOrbitAction kV (finiteSiteEquiv.functor.obj V.unop) hkV v)
    let fU : levelOrbit kU ⟶ U.unop := finiteSiteEquiv.functor.preimage
      ((levelOrbitComparison kU).hom ≫
        fromLevelOrbitAction kU (finiteSiteEquiv.functor.obj U.unop) hkU
          ((finiteSiteEquiv.functor.map p.unop).hom.hom v))
    have hfac : levelProj (le_max_right kU kV) ≫ fV ≫ p.unop =
        levelProj (le_max_left kU kV) ≫ fU := by
      apply finiteSiteEquiv.functor.map_injective
      simp only [Functor.map_comp, fV, fU, Functor.map_preimage]
      have hnatV : finiteSiteEquiv.functor.map (levelProj (le_max_right kU kV)) ≫
          (levelOrbitComparison kV).hom =
          (levelOrbitComparison k).hom ≫ levelProjAction (le_max_right kU kV) :=
        finiteSiteEquiv.counitIso.hom.naturality (levelProjAction (le_max_right kU kV))
      have hnatU : finiteSiteEquiv.functor.map (levelProj (le_max_left kU kV)) ≫
          (levelOrbitComparison kU).hom =
          (levelOrbitComparison k).hom ≫ levelProjAction (le_max_left kU kV) :=
        finiteSiteEquiv.counitIso.hom.naturality (levelProjAction (le_max_left kU kV))
      rw [← Category.assoc _ _ (finiteSiteEquiv.functor.map p.unop),
        ← Category.assoc (finiteSiteEquiv.functor.map (levelProj _)), hnatV,
        ← Category.assoc (finiteSiteEquiv.functor.map (levelProj _)), hnatU]
      simp only [Category.assoc]
      congr 1
      apply levelOrbitAction_hom_ext
      change (finiteSiteEquiv.functor.map p.unop).hom.hom
          ((fromLevelOrbitAction kV _ hkV v).hom.hom
            ((levelProjAction (le_max_right kU kV)).hom.hom (levelBasepoint k))) =
        (fromLevelOrbitAction kU _ hkU _).hom.hom
          ((levelProjAction (le_max_left kU kV)).hom.hom (levelBasepoint k))
      change (finiteSiteEquiv.functor.map p.unop).hom.hom
          ((fromLevelOrbitAction kV _ hkV v).hom.hom (levelBasepoint kV)) =
        (fromLevelOrbitAction kU _ hkU _).hom.hom (levelBasepoint kU)
      rw [fromLevelOrbitAction_basepoint, fromLevelOrbitAction_basepoint]
    have hL : colimit.ι (sheafStalkDiagram F) kV (F.obj.map fV.op (F.obj.map p s)) =
        colimit.ι (sheafStalkDiagram F) k
          (F.obj.map (levelProj (le_max_right kU kV)).op (F.obj.map fV.op (F.obj.map p s))) :=
      (ConcreteCategory.congr_hom (colimit.w (sheafStalkDiagram F) (homOfLE (le_max_right kU kV))) _).symm
    have hR : colimit.ι (sheafStalkDiagram F) kU (F.obj.map fU.op s) =
        colimit.ι (sheafStalkDiagram F) k
          (F.obj.map (levelProj (le_max_left kU kV)).op (F.obj.map fU.op s)) :=
      (ConcreteCategory.congr_hom (colimit.w (sheafStalkDiagram F) (homOfLE (le_max_left kU kV))) _).symm
    change colimit.ι (sheafStalkDiagram F) kV (F.obj.map fV.op (F.obj.map p s)) =
      colimit.ι (sheafStalkDiagram F) kU (F.obj.map fU.op s)
    rw [hL, hR]
    congr 1
    have hA : F.obj.map (levelProj (le_max_right kU kV)).op (F.obj.map fV.op (F.obj.map p s)) =
        F.obj.map (levelProj (le_max_right kU kV) ≫ fV ≫ p.unop).op s := by
      rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]; rfl
    have hB : F.obj.map (levelProj (le_max_left kU kV)).op (F.obj.map fU.op s) =
        F.obj.map (levelProj (le_max_left kU kV) ≫ fU).op s := by
      rw [op_comp, F.obj.map_comp]; rfl
    rw [hA, hB, hfac]

set_option maxHeartbeats 400000 in
private theorem isIso_unitSheafHom_app (F : Sheaf finiteTopology (Type 0)) (U : FiniteSiteᵒᵖ) :
    IsIso ((unitSheafHom F).app U) := by
  let E := sheafToContinuousObj F
  rw [isIso_iff_bijective]
  let k := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose
  let hk := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose_spec
  let mkArr (u : finitePoints.obj U.unop) : levelOrbit k ⟶ U.unop :=
    finiteSiteEquiv.functor.preimage
      ((levelOrbitComparison k).hom ≫
        fromLevelOrbitAction k (finiteSiteEquiv.functor.obj U.unop) hk u)
  have hcovU : Sieve.ofArrows (fun _ : finitePoints.obj U.unop ↦ levelOrbit k) mkArr ∈
      finiteTopology U.unop := by
    intro u
    refine ⟨levelOrbit k, mkArr u, Sieve.ofArrows_mk _ _ u,
      (levelOrbitComparison k).inv.hom.hom (levelBasepoint k), ?_⟩
    change (finiteSiteEquiv.functor.map (mkArr u)).hom.hom
      ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) = u
    dsimp only [mkArr]
    rw [Functor.map_preimage]
    change ((levelOrbitComparison k).inv ≫ (levelOrbitComparison k).hom ≫
      fromLevelOrbitAction k _ hk u).hom.hom (levelBasepoint k) = u
    rw [Iso.inv_hom_id_assoc, fromLevelOrbitAction_basepoint]
  have hsheafU := (isSheaf_iff_isSheaf_of_type finiteTopology F.obj).1 F.property _ hcovU
  constructor
  · intro s₁ s₂ hs
    refine hsheafU.isSeparatedFor.ext fun Y f hf ↦ ?_
    obtain ⟨_, g, _, ⟨u⟩, rfl⟩ := hf
    rw [op_comp, Functor.map_comp]
    apply congrArg (F.obj.map g.op)
    apply sheafStalk_ι_injective F k
    exact congrArg (fun α : (continuousSetPresheaf E).obj U ↦ α.toFun u) hs
  · intro (α : (continuousSetPresheaf E).obj U)
    have hlift (u : finitePoints.obj U.unop) :
        ∃ a : F.obj.obj (op (levelOrbit k)),
          colimit.ι (sheafStalkDiagram F) k a = α.toFun u := by
      apply exists_stage_of_fixed F k (α.toFun u)
      intro g hg
      rw [← α.map_smul' g u]
      congr 1
      exact ConcreteCategory.congr_hom (congrArg (fun φ : End _ ↦ φ.asHom) (hk g hg)) u
    choose a ha using hlift
    have hpair : ∀ (u₁ u₂ : finitePoints.obj U.unop) {Y₀ : FiniteSite}
        (g₁ g₂ : Y₀ ⟶ levelOrbit k), g₁ ≫ mkArr u₁ = g₂ ≫ mkArr u₂ →
        F.obj.map g₁.op (a u₁) = F.obj.map g₂.op (a u₂) := by
      intro u₁ u₂ Y₀ g₁ g₂ hEq
      obtain ⟨r, hr⟩ := exists_level_trivial (finiteSiteEquiv.functor.obj Y₀)
      let mkY (y : finitePoints.obj Y₀) : levelOrbit r ⟶ Y₀ :=
        finiteSiteEquiv.functor.preimage
          ((levelOrbitComparison r).hom ≫
            fromLevelOrbitAction r (finiteSiteEquiv.functor.obj Y₀) hr y)
      have hcovY : Sieve.ofArrows (fun _ : finitePoints.obj Y₀ ↦ levelOrbit r) mkY ∈
          finiteTopology Y₀ := by
        intro y
        refine ⟨levelOrbit r, mkY y, Sieve.ofArrows_mk _ _ y,
          (levelOrbitComparison r).inv.hom.hom (levelBasepoint r), ?_⟩
        change (finiteSiteEquiv.functor.map (mkY y)).hom.hom
          ((levelOrbitComparison r).inv.hom.hom (levelBasepoint r)) = y
        dsimp only [mkY]
        rw [Functor.map_preimage]
        change ((levelOrbitComparison r).inv ≫ (levelOrbitComparison r).hom ≫
          fromLevelOrbitAction r _ hr y).hom.hom (levelBasepoint r) = y
        rw [Iso.inv_hom_id_assoc, fromLevelOrbitAction_basepoint]
      refine ((isSheaf_iff_isSheaf_of_type finiteTopology F.obj).1 F.property _ hcovY).isSeparatedFor.ext
        fun Z t ht ↦ ?_
      obtain ⟨_, q, _, ⟨y⟩, rfl⟩ := ht
      rw [op_comp, Functor.map_comp]
      apply congrArg (F.obj.map q.op)
      let m := max r k
      let p₁ : levelOrbit m ⟶ levelOrbit k := levelProj (le_max_left r k) ≫ mkY y ≫ g₁
      let p₂ : levelOrbit m ⟶ levelOrbit k := levelProj (le_max_left r k) ≫ mkY y ≫ g₂
      have hfactor (p : levelOrbit m ⟶ levelOrbit k) :
          ∃ h : ProfiniteC2, p = levelProj (le_max_right r k) ≫ levelTranslate k h := by
        let p' : levelOrbitAction m ⟶ levelOrbitAction k :=
          (levelOrbitComparison m).inv ≫ finiteSiteEquiv.functor.map p ≫ (levelOrbitComparison k).hom
        let v : Fin k → C2 := p'.hom.hom (levelBasepoint m)
        let h : ProfiniteC2 := padTuple v
        refine ⟨h, ?_⟩
        apply finiteSiteEquiv.functor.map_injective
        rw [Functor.map_comp]
        have hnat1 : finiteSiteEquiv.functor.map (levelProj (le_max_right r k)) ≫
            (levelOrbitComparison k).hom =
            (levelOrbitComparison m).hom ≫ levelProjAction (le_max_right r k) :=
          finiteSiteEquiv.counitIso.hom.naturality (levelProjAction (le_max_right r k))
        have hnat2 : finiteSiteEquiv.functor.map (levelTranslate k h) ≫
            (levelOrbitComparison k).hom =
            (levelOrbitComparison k).hom ≫ levelTranslateAction k h :=
          finiteSiteEquiv.counitIso.hom.naturality (levelTranslateAction k h)
        apply (cancel_epi (levelOrbitComparison m).inv).1
        apply (cancel_mono (levelOrbitComparison k).hom).1
        change p' = (levelOrbitComparison m).inv ≫
          (finiteSiteEquiv.functor.map (levelProj (le_max_right r k)) ≫
            finiteSiteEquiv.functor.map (levelTranslate k h)) ≫ (levelOrbitComparison k).hom
        rw [Category.assoc, hnat2, ← Category.assoc (finiteSiteEquiv.functor.map (levelProj _)),
          hnat1, Category.assoc, Iso.inv_hom_id_assoc]
        apply levelOrbitAction_hom_ext
        funext i
        change v i = 1 * h i.1
        simp [h, padTuple, i.2]
      obtain ⟨h₁, hp₁⟩ := hfactor p₁
      obtain ⟨h₂, hp₂⟩ := hfactor p₂
      have hu_eq : ((finiteSiteEquiv.functor.obj U.unop).obj.ρ h₁).asHom u₁ =
          ((finiteSiteEquiv.functor.obj U.unop).obj.ρ h₂).asHom u₂ := by
        have hcomp : p₁ ≫ mkArr u₁ = p₂ ≫ mkArr u₂ := by
          dsimp only [p₁, p₂]
          rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hEq]
        rw [hp₁, hp₂] at hcomp
        have hfun := congrArg (fun φ ↦ ((levelOrbitComparison m).inv ≫
          finiteSiteEquiv.functor.map φ).hom.hom (levelBasepoint m)) hcomp
        have eval_side (h : ProfiniteC2) (u : finitePoints.obj U.unop) :
            ((levelOrbitComparison m).inv ≫
              finiteSiteEquiv.functor.map
                (levelProj (le_max_right r k) ≫ levelTranslate k h ≫ mkArr u)).hom.hom
              (levelBasepoint m) =
            ((finiteSiteEquiv.functor.obj U.unop).obj.ρ h).asHom u := by
          simp only [CategoryTheory.Functor.map_comp, mkArr, Functor.map_preimage]
          have hnat1 : finiteSiteEquiv.functor.map (levelProj (le_max_right r k)) ≫
              (levelOrbitComparison k).hom =
              (levelOrbitComparison m).hom ≫ levelProjAction (le_max_right r k) :=
            finiteSiteEquiv.counitIso.hom.naturality (levelProjAction (le_max_right r k))
          have hnat2 : finiteSiteEquiv.functor.map (levelTranslate k h) ≫
              (levelOrbitComparison k).hom =
              (levelOrbitComparison k).hom ≫ levelTranslateAction k h :=
            finiteSiteEquiv.counitIso.hom.naturality (levelTranslateAction k h)
          have hmor : (levelOrbitComparison m).inv ≫
              finiteSiteEquiv.functor.map (levelProj (le_max_right r k)) ≫
              finiteSiteEquiv.functor.map (levelTranslate k h) ≫
              (levelOrbitComparison k).hom ≫ fromLevelOrbitAction k _ hk u =
              levelProjAction (le_max_right r k) ≫ levelTranslateAction k h ≫
                fromLevelOrbitAction k _ hk u := by
            rw [← Category.assoc (finiteSiteEquiv.functor.map (levelTranslate k h)),
              hnat2, Category.assoc, ← Category.assoc (finiteSiteEquiv.functor.map (levelProj _)),
              hnat1, Category.assoc, Iso.inv_hom_id_assoc]
          rw [hmor]
          change (fromLevelOrbitAction k _ hk u).hom.hom
            ((levelTranslateAction k h).hom.hom (levelBasepoint k)) = _
          have htr : (levelTranslateAction k h).hom.hom (levelBasepoint k) =
              ((levelOrbitAction k).obj.ρ h).asHom (levelBasepoint k) := by
            funext i; change 1 * h i.1 = h i.1 * 1; rw [one_mul, mul_one]
          rw [htr]
          have hcomm : (fromLevelOrbitAction k _ hk u).hom.hom
              (((levelOrbitAction k).obj.ρ h).asHom (levelBasepoint k)) =
              ((finiteSiteEquiv.functor.obj U.unop).obj.ρ h).asHom
                ((fromLevelOrbitAction k _ hk u).hom.hom (levelBasepoint k)) :=
            ConcreteCategory.congr_hom
              ((fromLevelOrbitAction k _ hk u).hom.comm h) (levelBasepoint k)
          rw [hcomm, fromLevelOrbitAction_basepoint]
        rw [Category.assoc, Category.assoc] at hfun
        rw [eval_side h₁ u₁, eval_side h₂ u₂] at hfun
        exact hfun
      apply sheafStalkDiagram_map_injective F (le_max_left r k)
      apply sheafStalk_ι_injective F m
      have eval_stalk (p : levelOrbit m ⟶ levelOrbit k) (h : ProfiniteC2)
          (hp : p = levelProj (le_max_right r k) ≫ levelTranslate k h)
          (u : finitePoints.obj U.unop) :
          colimit.ι (sheafStalkDiagram F) m (F.obj.map p.op (a u)) =
            sheafStalkAct F h (α.toFun u) := by
        have hp_map : F.obj.map p.op (a u) =
            F.obj.map (levelProj (le_max_right r k)).op (F.obj.map (levelTranslate k h).op (a u)) := by
          rw [hp, op_comp, F.obj.map_comp]; rfl
        have hw : colimit.ι (sheafStalkDiagram F) m
            (F.obj.map (levelProj (le_max_right r k)).op (F.obj.map (levelTranslate k h).op (a u))) =
            colimit.ι (sheafStalkDiagram F) k (F.obj.map (levelTranslate k h).op (a u)) :=
          ConcreteCategory.congr_hom (colimit.w (sheafStalkDiagram F) (homOfLE (le_max_right r k)))
            (F.obj.map (levelTranslate k h).op (a u))
        rw [hp_map, hw, ← sheafStalkAct_ι F h k (a u), ha u]
      have hL : F.obj.map (levelProj (le_max_left r k)).op
          (F.obj.map (mkY y).op (F.obj.map g₁.op (a u₁))) = F.obj.map p₁.op (a u₁) := by
        dsimp only [p₁]
        rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
        rfl
      have hR : F.obj.map (levelProj (le_max_left r k)).op
          (F.obj.map (mkY y).op (F.obj.map g₂.op (a u₂))) = F.obj.map p₂.op (a u₂) := by
        dsimp only [p₂]
        rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
        rfl
      have hsmul1 : sheafStalkAct F h₁ (α.toFun u₁) =
          α.toFun (((finiteSiteEquiv.functor.obj U.unop).obj.ρ h₁).asHom u₁) :=
        (α.map_smul' h₁ u₁).symm
      have hsmul2 : sheafStalkAct F h₂ (α.toFun u₂) =
          α.toFun (((finiteSiteEquiv.functor.obj U.unop).obj.ρ h₂).asHom u₂) :=
        (α.map_smul' h₂ u₂).symm
      change colimit.ι (sheafStalkDiagram F) m
          (F.obj.map (levelProj (le_max_left r k)).op (F.obj.map (mkY y).op (F.obj.map g₁.op (a u₁)))) =
        colimit.ι (sheafStalkDiagram F) m
          (F.obj.map (levelProj (le_max_left r k)).op (F.obj.map (mkY y).op (F.obj.map g₂.op (a u₂))))
      rw [hL, hR, eval_stalk p₁ h₁ hp₁ u₁, eval_stalk p₂ h₂ hp₂ u₂, hsmul1, hsmul2]
      exact congrArg α.toFun hu_eq
    have hf_decomp {Y : FiniteSite} {f : Y ⟶ U.unop}
        (hf : (Sieve.ofArrows (fun _ : finitePoints.obj U.unop ↦ levelOrbit k) mkArr).arrows f) :
        ∃ (u : finitePoints.obj U.unop) (g : Y ⟶ levelOrbit k), g ≫ mkArr u = f := by
      obtain ⟨_, g, _, ⟨u⟩, rfl⟩ := hf
      exact ⟨u, g, rfl⟩
    let fam : Presieve.FamilyOfElements F.obj
        (Sieve.ofArrows (fun _ : finitePoints.obj U.unop ↦ levelOrbit k) mkArr).arrows :=
      fun _ _ hf ↦ F.obj.map (hf_decomp hf).choose_spec.choose.op (a (hf_decomp hf).choose)
    have hfam_compat : fam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hEq
      let u₁ := (hf_decomp hf₁).choose
      let q₁ := (hf_decomp hf₁).choose_spec.choose
      have hq₁ : q₁ ≫ mkArr u₁ = f₁ := (hf_decomp hf₁).choose_spec.choose_spec
      let u₂ := (hf_decomp hf₂).choose
      let q₂ := (hf_decomp hf₂).choose_spec.choose
      have hq₂ : q₂ ≫ mkArr u₂ = f₂ := (hf_decomp hf₂).choose_spec.choose_spec
      have h1 : F.obj.map g₁.op (F.obj.map q₁.op (a u₁)) = F.obj.map (g₁ ≫ q₁).op (a u₁) := by
        rw [op_comp, F.obj.map_comp]; rfl
      have h2 : F.obj.map g₂.op (F.obj.map q₂.op (a u₂)) = F.obj.map (g₂ ≫ q₂).op (a u₂) := by
        rw [op_comp, F.obj.map_comp]; rfl
      change F.obj.map g₁.op (F.obj.map q₁.op (a u₁)) = F.obj.map g₂.op (F.obj.map q₂.op (a u₂))
      rw [h1, h2]
      apply hpair u₁ u₂ (g₁ ≫ q₁) (g₂ ≫ q₂)
      rw [Category.assoc, Category.assoc, hq₁, hq₂]
      exact hEq
    obtain ⟨s, hs, _⟩ := hsheafU fam hfam_compat
    refine ⟨s, ContinuousProfiniteC2Hom.ext fun u ↦ ?_⟩
    have hmem := Sieve.ofArrows_mk (fun _ : finitePoints.obj U.unop ↦ levelOrbit k) mkArr u
    have h1 := hs (mkArr u) hmem
    let u' := (hf_decomp hmem).choose
    let q' := (hf_decomp hmem).choose_spec.choose
    have hq' : q' ≫ mkArr u' = mkArr u := (hf_decomp hmem).choose_spec.choose_spec
    have h2 : F.obj.map q'.op (a u') = a u := by
      have := hpair u' u q' (𝟙 (levelOrbit k)) (hq'.trans (Category.id_comp _).symm)
      rw [op_id, F.obj.map_id] at this
      exact this
    have h3 : F.obj.map (mkArr u).op s = a u := h1.trans h2
    change colimit.ι (sheafStalkDiagram F) k (F.obj.map (mkArr u).op s) = α.toFun u
    rw [h3, ha u]

/-- The ordinary sheaf topos `Sheaf finiteTopology (Type 0)` is equivalent to the category of
continuous discrete `ProfiniteC2`-sets (Hub #4081 comment 8023560211, `@Yonoha`). -/
def sheafEquivContinuousSet :
    Sheaf finiteTopology (Type 0) ≌ ContinuousProfiniteC2Set := by
  refine CategoryTheory.Equivalence.mk sheafToContinuous continuousSetToSheaf ?_ ?_
  · refine NatIso.ofComponents (fun F ↦ ?_) (fun {F₁ F₂} φ ↦ ?_)
    · have : ∀ U, IsIso ((unitSheafHom F).app U) := isIso_unitSheafHom_app F
      have : IsIso (unitSheafHom F) := NatIso.isIso_of_isIso_app (unitSheafHom F)
      exact
        { hom := ⟨unitSheafHom F⟩
          inv := ⟨inv (unitSheafHom F)⟩
          hom_inv_id := InducedCategory.hom_ext (IsIso.hom_inv_id _)
          inv_hom_id := InducedCategory.hom_ext (IsIso.inv_hom_id _) }
    · apply InducedCategory.hom_ext; apply NatTrans.ext; funext U
      apply ConcreteCategory.hom_ext; intro s
      apply ContinuousProfiniteC2Hom.ext; intro u
      let k := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose
      let hk := (exists_level_trivial (finiteSiteEquiv.functor.obj U.unop)).choose_spec
      let f : levelOrbit k ⟶ U.unop := finiteSiteEquiv.functor.preimage
        ((levelOrbitComparison k).hom ≫
          fromLevelOrbitAction k (finiteSiteEquiv.functor.obj U.unop) hk u)
      change colimit.ι (sheafStalkDiagram F₂) k (F₂.obj.map f.op (φ.hom.app U s)) =
        colimMap (sheafStalkDiagramMap φ) (colimit.ι (sheafStalkDiagram F₁) k (F₁.obj.map f.op s))
      have h1 : colimMap (sheafStalkDiagramMap φ)
            (colimit.ι (sheafStalkDiagram F₁) k (F₁.obj.map f.op s)) =
          colimit.ι (sheafStalkDiagram F₂) k (φ.hom.app (op (levelOrbit k)) (F₁.obj.map f.op s)) :=
        ConcreteCategory.congr_hom (ι_colimMap (sheafStalkDiagramMap φ) k) (F₁.obj.map f.op s)
      rw [h1]
      exact congrArg (colimit.ι (sheafStalkDiagram F₂) k)
        (ConcreteCategory.congr_hom (φ.hom.naturality f.op) s).symm
  · refine NatIso.ofComponents counitContinuousIso fun {E₁ E₂} φ ↦ ?_
    apply ContinuousProfiniteC2Hom.ext; intro x
    let D₁ := sheafStalkDiagram (continuousSetToSheaf.obj E₁)
    let D₂ := sheafStalkDiagram (continuousSetToSheaf.obj E₂)
    obtain ⟨k, α, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D₁) x
    let τ := sheafStalkDiagramMap (continuousSetToSheaf.map φ)
    have h1 : colimMap τ (colimit.ι D₁ k α) = colimit.ι D₂ k (τ.app k α) :=
      ConcreteCategory.congr_hom (ι_colimMap τ k) α
    change (counitContinuousIso E₂).hom.toFun (colimMap τ (colimit.ι D₁ k α)) =
      φ.toFun ((counitContinuousIso E₁).hom.toFun (colimit.ι D₁ k α))
    rw [h1]
    change (colimit.desc D₂ (counitEvalCocone E₂)) (colimit.ι D₂ k (τ.app k α)) =
      φ.toFun ((colimit.desc D₁ (counitEvalCocone E₁)) (colimit.ι D₁ k α))
    have hd₂ : (colimit.desc D₂ (counitEvalCocone E₂)) (colimit.ι D₂ k (τ.app k α)) =
        (τ.app k α).toFun ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) :=
      ConcreteCategory.congr_hom (colimit.ι_desc (counitEvalCocone E₂) k) (τ.app k α)
    have hd₁ : (colimit.desc D₁ (counitEvalCocone E₁)) (colimit.ι D₁ k α) =
        α.toFun ((levelOrbitComparison k).inv.hom.hom (levelBasepoint k)) :=
      ConcreteCategory.congr_hom (colimit.ι_desc (counitEvalCocone E₁) k) α
    rw [hd₂, hd₁]
    rfl

/-- The `∞`-Grothendieck topology on `nerve FiniteSite` corresponding to `finiteTopology`. -/
@[expose] def infinityTopology : InfinityGrothendieckTopology (nerve FiniteSite) :=
  (infinityGrothendieckTopologyNerveEquiv FiniteSite).symm finiteTopology

/-- The uncompleted `∞`-topos `X_G = Shv(C_G; 𝒮)` of space-valued sheaves on `FiniteSite`. -/
abbrev profiniteSheaves : SSet.{1} := SiteSheaves.sheavesOnSite infinityTopology

/-- `profiniteSheaves` is an `∞`-topos (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_profiniteSheaves : IsInfinityTopos.{0, 1} profiniteSheaves :=
  isInfinityTopos_sheavesOnSite infinityTopology

/-- `profiniteSheaves` is `1`-localic (HTT Lemma 6.4.5.6, since `FiniteSite` has finite limits). -/
theorem isLocalic_profiniteSheaves : IsLocalic.{0, 1} 1 profiniteSheaves :=
  isLocalic_sheavesOnSite (n := 1) (isNCategory_one_nerve FiniteSite)
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve infinityTopology

/-- The `0`-truncated objects of `profiniteSheaves` recover the ordinary sheaf topos
`Sheaf finiteTopology (Type 0)`. -/
def internalZeroTruncationEquiv :
    (truncatedObjects 0 profiniteSheaves : SSet.{1}).HomotopyCategory ≌
      Sheaf finiteTopology (Type 0) :=
  internalOrdinarySiteEquivalence FiniteSite finiteTopology
    ⟨isInfinityTopos_profiniteSheaves, isGeometricPushforward_sheavesOnSite_ι _⟩

/-- The `0`-truncated objects of `profiniteSheaves` recover the ordinary coherent topos of
continuous discrete `ProfiniteC2`-sets. -/
def internalZeroTruncationEquivContinuousSet :
    (truncatedObjects 0 profiniteSheaves : SSet.{1}).HomotopyCategory ≌
      ContinuousProfiniteC2Set :=
  internalZeroTruncationEquiv.trans sheafEquivContinuousSet

/-! ### Section 3: Homogeneous bar skeleta and the mod-2 simplicial homology obstruction -/

/-- The free contractible simplicial `C2`-space `E C₂ := N(Codiscrete C₂)`. -/
abbrev freeC2Space : SSet.{0} := nerve (Codiscrete C2)

/-- The classifying simplicial set `B C₂ := N(SingleObj C₂)`. -/
abbrev classifyingC2 : SSet.{0} := nerve (SingleObj C2)

/-- Left translation by `a ∈ C2` on `freeC2Space`. -/
@[expose] def freeC2Shift (a : C2) : freeC2Space ⟶ freeC2Space :=
  nerveMap (Codiscrete.functorOfFun (fun x : C2 ↦ a * x))

theorem freeC2Shift_one : freeC2Shift 1 = 𝟙 freeC2Space := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
  apply Codiscrete.equivFun.injective; funext i
  exact one_mul _

theorem freeC2Shift_comp (a b : C2) : freeC2Shift b ≫ freeC2Shift a = freeC2Shift (a * b) := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
  apply Codiscrete.equivFun.injective; funext i
  exact (mul_assoc _ _ _).symm

/-- Isomorphism between `freeC2Space` and `HigherToposTheory.HomogeneousBar.coordinates C2`. -/
@[expose] def freeC2IsoBar : freeC2Space ≅ HomogeneousBar.coordinates C2 :=
  NatIso.ofComponents (fun k ↦ (Codiscrete.equivFun (X := C2) (n := k.unop.len)).toIso)
    fun _ ↦ rfl

/-- The quotient projection `q : E C₂ ⟶ B C₂`, via `HigherToposTheory.HomogeneousBar.projection`. -/
@[expose] def freeC2Proj : freeC2Space ⟶ classifyingC2 :=
  freeC2IsoBar.hom ≫ HomogeneousBar.projection C2

theorem freeC2Proj_app (k : SimplexCategoryᵒᵖ) (z : freeC2Space.obj k) :
    freeC2Proj.app k z = HomogeneousBar.simplex (Codiscrete.equivFun z) := rfl

theorem freeC2Proj_map {k l : SimplexCategoryᵒᵖ} (α : k ⟶ l) (z : freeC2Space.obj k) :
    freeC2Proj.app l (freeC2Space.map α z) = classifyingC2.map α (freeC2Proj.app k z) := by
  rw [freeC2Proj_app, freeC2Proj_app]
  refine ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ ?_)
  simp [SingleObj.id_as_one, SingleObj.comp_as_mul]
  rfl

theorem freeC2Shift_comp_proj (a : C2) : freeC2Shift a ≫ freeC2Proj = freeC2Proj := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
  change freeC2Proj.app k ((freeC2Shift a).app k z) = freeC2Proj.app k z
  rw [freeC2Proj_app, freeC2Proj_app]
  exact HomogeneousBar.simplex_translate a (Codiscrete.equivFun z)

theorem freeC2Proj_eq_iff_shift (k : SimplexCategoryᵒᵖ) (x y : freeC2Space.obj k) :
    freeC2Proj.app k x = freeC2Proj.app k y ↔ ∃ a : C2, (freeC2Shift a).app k y = x := by
  constructor
  · intro h
    rw [freeC2Proj_app, freeC2Proj_app] at h
    refine ⟨Codiscrete.equivFun x 0 * (Codiscrete.equivFun y 0)⁻¹, ?_⟩
    apply Codiscrete.equivFun.injective
    funext i
    have hi : HomogeneousBar.liftZero (HomogeneousBar.simplex (Codiscrete.equivFun x)) i =
        HomogeneousBar.liftZero (HomogeneousBar.simplex (Codiscrete.equivFun y)) i :=
      congrArg (fun s ↦ HomogeneousBar.liftZero s i) h
    rw [HomogeneousBar.liftZero_simplex, HomogeneousBar.liftZero_simplex] at hi
    change (Codiscrete.equivFun x 0 * (Codiscrete.equivFun y 0)⁻¹) * Codiscrete.equivFun y i =
      Codiscrete.equivFun x i
    rw [mul_assoc, ← hi, mul_inv_cancel_left]
  · rintro ⟨a, rfl⟩
    rw [freeC2Proj_app, freeC2Proj_app]
    exact HomogeneousBar.simplex_translate a (Codiscrete.equivFun y)

theorem freeC2Proj_surjective (k : SimplexCategoryᵒᵖ) :
    Function.Surjective (freeC2Proj.app k) := fun s ↦
  ⟨Codiscrete.equivFun.symm (HomogeneousBar.liftZero s), by
    rw [freeC2Proj_app, Equiv.apply_symm_apply]
    exact HomogeneousBar.liftZero_spec s⟩

theorem freeC2Shift_free (a : C2) (k : SimplexCategoryᵒᵖ) (x : freeC2Space.obj k)
    (h : (freeC2Shift a).app k x = x) : a = 1 := by
  have h0 := congrFun (congrArg Codiscrete.equivFun h) 0
  change a * Codiscrete.equivFun x 0 = Codiscrete.equivFun x 0 at h0
  exact mul_right_cancel (h0.trans (one_mul _).symm)

/-! #### Degeneracy reflection and unique nondegenerate generator of `B C₂` (Hub #4081 #8028482572) -/

theorem freeC2_repeat_iff (n : ℕ) (x : freeC2Space _⦋n + 1⦌) (i : Fin (n + 1)) :
    x ∈ Set.range (freeC2Space.σ i) ↔
      Codiscrete.equivFun x i.castSucc = Codiscrete.equivFun x i.succ := by
  constructor
  · rintro ⟨y, rfl⟩
    change Codiscrete.equivFun y (i.predAbove i.castSucc) = Codiscrete.equivFun y (i.predAbove i.succ)
    simp
  · intro h
    refine ⟨freeC2Space.δ i.castSucc x, Codiscrete.equivFun.injective (funext fun j ↦ ?_)⟩
    change Codiscrete.equivFun x (i.castSucc.succAbove (i.predAbove j)) = Codiscrete.equivFun x j
    by_cases h₁ : i.castSucc < j
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h₁)
      rw [Fin.predAbove_of_castSucc_lt _ _ h₁, Fin.pred_succ,
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 h₁)]
    · simp only [not_lt] at h₁
      obtain hi | hi := h₁.lt_or_eq
      · rw [Fin.predAbove_of_le_castSucc _ _ h₁, Fin.succAbove_of_castSucc_lt]
        · rw [Fin.castSucc_castPred]
        · exact hi
      · subst j
        simpa using h.symm

theorem freeC2Proj_repeat_iff (n : ℕ) (x : freeC2Space _⦋n + 1⦌) (i : Fin (n + 1)) :
    freeC2Proj.app (op ⦋n + 1⦌) x ∈ Set.range (classifyingC2.σ i) ↔
      Codiscrete.equivFun x i.castSucc = Codiscrete.equivFun x i.succ := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨y, hy⟩ := freeC2Proj_surjective (op ⦋n⦌) F
    have hnat : freeC2Proj.app (op ⦋n + 1⦌) (freeC2Space.σ i y) =
        classifyingC2.σ i (freeC2Proj.app (op ⦋n⦌) y) :=
      freeC2Proj_map (SimplexCategory.σ i).op y
    have heq : freeC2Proj.app (op ⦋n + 1⦌) x = freeC2Proj.app (op ⦋n + 1⦌) (freeC2Space.σ i y) := by
      rw [hnat, hy, hF]
    obtain ⟨a, ha⟩ := (freeC2Proj_eq_iff_shift _ _ _).1 heq
    rw [← ha]
    change a * Codiscrete.equivFun y (i.predAbove i.castSucc) =
      a * Codiscrete.equivFun y (i.predAbove i.succ)
    simp
  · intro h
    obtain ⟨y, hy⟩ := (freeC2_repeat_iff n x i).2 h
    refine ⟨freeC2Proj.app (op ⦋n⦌) y, ?_⟩
    have hnat : freeC2Proj.app (op ⦋n + 1⦌) (freeC2Space.σ i y) =
        classifyingC2.σ i (freeC2Proj.app (op ⦋n⦌) y) :=
      freeC2Proj_map (SimplexCategory.σ i).op y
    rw [← hnat, hy]

theorem freeC2Proj_nonDegenerate_iff (n : ℕ) (x : freeC2Space _⦋n⦌) :
    freeC2Proj.app (op ⦋n⦌) x ∈ classifyingC2.nonDegenerate n ↔
      x ∈ freeC2Space.nonDegenerate n := by
  cases n with
  | zero =>
    simp [SSet.nonDegenerate_zero]
  | succ m =>
    rw [← not_iff_not, ← SSet.mem_degenerate_iff_notMem_nonDegenerate,
      ← SSet.mem_degenerate_iff_notMem_nonDegenerate]
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion,
      freeC2Proj_repeat_iff, freeC2_repeat_iff]

/-- The alternating simplex `i ↦ c2Gen ^ i` in `freeC2Space _⦋n⦌`. -/
@[expose] def altSimplex (n : ℕ) : freeC2Space _⦋n⦌ :=
  Codiscrete.equivFun.symm (fun i : Fin (n + 1) ↦ c2Gen ^ i.val)

/-- Its projection to `classifyingC2 _⦋n⦌`, the unique nondegenerate `n`-simplex of `B C₂`. -/
@[expose] def genSimplex (n : ℕ) : classifyingC2 _⦋n⦌ :=
  freeC2Proj.app (op ⦋n⦌) (altSimplex n)

theorem altSimplex_apply (n : ℕ) (i : Fin (n + 1)) :
    Codiscrete.equivFun (altSimplex n) i = c2Gen ^ i.val := by
  change Codiscrete.equivFun (Codiscrete.equivFun.symm _) i = _
  rw [Equiv.apply_symm_apply]

theorem genSimplex_nonDegenerate (n : ℕ) :
    genSimplex n ∈ classifyingC2.nonDegenerate n := by
  cases n with
  | zero => simp [SSet.nonDegenerate_zero]
  | succ m =>
    by_contra hn
    rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate,
      SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hn
    obtain ⟨i, hi⟩ := hn
    have e := (freeC2Proj_repeat_iff m (altSimplex (m + 1)) i).1 hi
    rw [altSimplex_apply, altSimplex_apply] at e
    change c2Gen ^ i.val = c2Gen ^ (i.val + 1) at e
    rw [pow_succ] at e
    exact c2Gen_ne_one (mul_left_cancel (e.symm.trans (mul_one _).symm))

theorem classifyingC2_nonDegenerate_unique (n : ℕ) (s : classifyingC2 _⦋n⦌)
    (hs : s ∈ classifyingC2.nonDegenerate n) : s = genSimplex n := by
  cases n with
  | zero =>
    apply ComposableArrows.ext₀
    exact Subsingleton.elim _ _
  | succ m =>
    obtain ⟨x, rfl⟩ := freeC2Proj_surjective (op ⦋m + 1⦌) s
    have hstep (i : Fin (m + 1)) :
        Codiscrete.equivFun x i.succ = c2Gen * Codiscrete.equivFun x i.castSucc := by
      rcases c2_eq_one_or_gen (Codiscrete.equivFun x i.succ * (Codiscrete.equivFun x i.castSucc)⁻¹) with e | e
      · exfalso
        have eh : Codiscrete.equivFun x i.castSucc = Codiscrete.equivFun x i.succ := by
          have h := congrArg (fun z : C2 ↦ z * Codiscrete.equivFun x i.castSucc) e
          simpa [mul_assoc] using h.symm
        have hd : freeC2Proj.app (op ⦋m + 1⦌) x ∈ classifyingC2.degenerate (m + 1) := by
          rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
          exact ⟨i, (freeC2Proj_repeat_iff m x i).2 eh⟩
        rw [SSet.mem_degenerate_iff_notMem_nonDegenerate] at hd
        exact hd hs
      · have h := congrArg (fun z : C2 ↦ z * Codiscrete.equivFun x i.castSucc) e
        simpa [mul_assoc] using h
    apply (freeC2Proj_eq_iff_shift _ _ _).2
    refine ⟨Codiscrete.equivFun x 0, Codiscrete.equivFun.injective (funext fun i ↦ ?_)⟩
    change Codiscrete.equivFun x 0 * Codiscrete.equivFun (altSimplex (m + 1)) i =
      Codiscrete.equivFun x i
    rw [altSimplex_apply]
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [hstep j, ← ih, Fin.val_succ, pow_succ, mul_comm c2Gen, mul_assoc]
      rfl

theorem genSimplex_innerFace_degenerate (n : ℕ) (i : Fin (n + 1)) :
    classifyingC2.δ i.castSucc.succ (genSimplex (n + 2)) ∈ classifyingC2.degenerate (n + 1) := by
  have hnat : classifyingC2.δ i.castSucc.succ (genSimplex (n + 2)) =
      freeC2Proj.app (op ⦋n + 1⦌) (freeC2Space.δ i.castSucc.succ (altSimplex (n + 2))) :=
    (ConcreteCategory.congr_hom (freeC2Proj.naturality (SimplexCategory.δ i.castSucc.succ).op) _).symm
  rw [hnat, SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  refine ⟨i, (freeC2Proj_repeat_iff n _ i).2 ?_⟩
  change Codiscrete.equivFun (altSimplex (n + 2)) (i.castSucc.succ.succAbove i.castSucc) =
    Codiscrete.equivFun (altSimplex (n + 2)) (i.castSucc.succ.succAbove i.succ)
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp), Fin.succAbove_of_le_castSucc _ _ (by simp),
    altSimplex_apply, altSimplex_apply]
  change c2Gen ^ i.val = c2Gen ^ (i.val + 1 + 1)
  rw [pow_succ, pow_succ, mul_assoc, c2Gen_mul_self, mul_one]

theorem genSimplex_outerFaces_eq (n : ℕ) :
    classifyingC2.δ 0 (genSimplex (n + 1)) = classifyingC2.δ (Fin.last (n + 1)) (genSimplex (n + 1)) := by
  have h0 : classifyingC2.δ 0 (genSimplex (n + 1)) =
      freeC2Proj.app (op ⦋n⦌) (freeC2Space.δ 0 (altSimplex (n + 1))) :=
    (ConcreteCategory.congr_hom (freeC2Proj.naturality (SimplexCategory.δ 0).op) _).symm
  have hL : classifyingC2.δ (Fin.last (n + 1)) (genSimplex (n + 1)) =
      freeC2Proj.app (op ⦋n⦌) (freeC2Space.δ (Fin.last (n + 1)) (altSimplex (n + 1))) :=
    (ConcreteCategory.congr_hom (freeC2Proj.naturality (SimplexCategory.δ (Fin.last (n + 1))).op) _).symm
  rw [h0, hL]
  apply (freeC2Proj_eq_iff_shift _ _ _).2
  refine ⟨c2Gen, Codiscrete.equivFun.injective (funext fun i ↦ ?_)⟩
  change c2Gen * Codiscrete.equivFun (altSimplex (n + 1)) ((Fin.last (n + 1)).succAbove i) =
    Codiscrete.equivFun (altSimplex (n + 1)) ((0 : Fin (n + 2)).succAbove i)
  rw [Fin.succAbove_last, Fin.succAbove_zero, altSimplex_apply, altSimplex_apply]
  change c2Gen * c2Gen ^ i.val = c2Gen ^ (i.val + 1)
  rw [pow_succ']

/-! #### Mod-2 homology of `B C₂` and its `n`-skeleton -/

/-- The mod-2 coefficient object `AddCommGrpCat.of (ZMod 2)`. -/
abbrev coeffZMod2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

theorem classifyingC2_normalizedChainComplex_d_eq_zero (n : ℕ) :
    (classifyingC2.normalizedChainComplex coeffZMod2).d (n + 1) n = 0 := by
  apply classifyingC2.normalizedChainComplex_hom_ext
  intro x hx
  rw [comp_zero, classifyingC2_nonDegenerate_unique (n + 1) x hx, SSet.ιNormalizedChainComplex_d]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hinner : ∑ i : Fin n, (-1 : ℤ) ^ i.castSucc.succ.val •
      classifyingC2.ιNormalizedChainComplex (R := coeffZMod2)
        (classifyingC2.δ i.castSucc.succ (genSimplex (n + 1))) = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [classifyingC2.ιNormalizedChainComplex_eq_zero _ (genSimplex_innerFace_degenerate m i), smul_zero]
  rw [hinner, zero_add]
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hlast, genSimplex_outerFaces_eq n]
  let φ : coeffZMod2 ⟶ (classifyingC2.normalizedChainComplex coeffZMod2).X n :=
    classifyingC2.ιNormalizedChainComplex (R := coeffZMod2)
      (classifyingC2.δ (Fin.last (n + 1)) (genSimplex (n + 1)))
  change (-1 : ℤ) ^ (0 : ℕ) • φ + (-1 : ℤ) ^ (n + 1) • φ = 0
  ext z
  have h1 : ((-1 : ℤ) ^ (0 : ℕ) • φ) z = φ z := by simp
  have h2 : ((-1 : ℤ) ^ (n + 1) • φ) z = φ z := by
    have h2z : ∀ k : ℕ, (-1 : ℤ) ^ k • z = z := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, neg_one_zsmul, CharTwo.neg_eq, ih]
    change ((-1 : ℤ) ^ (n + 1)) • (φ z) = φ z
    rw [← map_zsmul, h2z (n + 1)]
  change ((-1 : ℤ) ^ (0 : ℕ) • φ) z + ((-1 : ℤ) ^ (n + 1) • φ) z = 0
  rw [h1, h2, ← map_add, CharTwo.add_self_eq_zero, map_zero]

/-- Every mod-2 homology group `H_m(B C₂; ℤ/2ℤ)` is nonzero. -/
theorem not_isZero_homology_classifyingC2_zmod2 (m : ℕ) :
    ¬ IsZero (classifyingC2.homology coeffZMod2 m) := by
  intro hzero
  have hq : IsIso (HomologicalComplex.homologyMap
      (classifyingC2.toNormalizedChainComplex coeffZMod2) m) :=
    (quasiIsoAt_iff_isIso_homologyMap _ m).1 inferInstance
  have hnorm_zero : IsZero ((classifyingC2.normalizedChainComplex coeffZMod2).homology m) :=
    hzero.of_iso (asIso (HomologicalComplex.homologyMap
      (classifyingC2.toNormalizedChainComplex coeffZMod2) m)).symm
  have hd_all : ∀ i j : ℕ, (classifyingC2.normalizedChainComplex coeffZMod2).d i j = 0 := by
    intro i j
    by_cases hrel : (ComplexShape.down ℕ).Rel i j
    · change j + 1 = i at hrel
      subst hrel
      exact classifyingC2_normalizedChainComplex_d_eq_zero j
    · exact (classifyingC2.normalizedChainComplex coeffZMod2).shape i j hrel
  have hex : ((classifyingC2.normalizedChainComplex coeffZMod2).sc m).Exact :=
    (ShortComplex.exact_iff_isZero_homology _).2 hnorm_zero
  have hX_zero : IsZero ((classifyingC2.normalizedChainComplex coeffZMod2).X m) :=
    (ShortComplex.HomologyData.ofZeros _ (hd_all _ m) (hd_all m _)).exact_iff.1 hex
  let hc := classifyingC2.isColimitCofanNormalizedChainComplex coeffZMod2 m
  let p : (classifyingC2.normalizedChainComplex coeffZMod2).X m ⟶ coeffZMod2 :=
    hc.desc (Cofan.mk coeffZMod2 (fun _ ↦ 𝟙 coeffZMod2))
  have hfac : classifyingC2.ιNormalizedChainComplex (R := coeffZMod2) (genSimplex m) ≫ p =
      𝟙 coeffZMod2 :=
    hc.fac (Cofan.mk coeffZMod2 (fun _ ↦ 𝟙 coeffZMod2)) ⟨genSimplex m, genSimplex_nonDegenerate m⟩
  have h0 : (𝟙 coeffZMod2 : coeffZMod2 ⟶ coeffZMod2) = 0 := by
    rw [← hfac, hX_zero.eq_of_tgt (classifyingC2.ιNormalizedChainComplex (genSimplex m)) 0, zero_comp]
  have h10 : (1 : ZMod 2) = 0 :=
    congrArg (fun f : coeffZMod2 ⟶ coeffZMod2 ↦ f (1 : ZMod 2)) h0
  exact one_ne_zero h10

/-- The `n`-skeleton of `freeC2Space` (simplices of dimension `≤ n`, i.e. `skeleton (n + 1)`). -/
abbrev freeC2Skeleton (n : ℕ) : SSet.{0} := (freeC2Space.skeleton (n + 1) : SSet.{0})

/-- The `n`-skeleton of `classifyingC2` (simplices of dimension `≤ n`, i.e. `skeleton (n + 1)`). -/
abbrev classifyingC2Skeleton (n : ℕ) : SSet.{0} := (classifyingC2.skeleton (n + 1) : SSet.{0})

instance hasDimensionLT_skeleton (X : SSet.{0}) (d : ℕ) :
    (X.skeleton d : SSet.{0}).HasDimensionLT d := by
  change HasDimensionLT (⨆ (i : Fin d) (x : X.nonDegenerate i), Subcomplex.ofSimplex x.1 :
    X.Subcomplex) d
  rw [SSet.hasDimensionLT_iSup_iff]
  intro i
  rw [SSet.hasDimensionLT_iSup_iff]
  intro x
  have h : HasDimensionLT (Δ[i.1] : SSet.{0}) d :=
    SSet.hasDimensionLT_of_le (Δ[i.1] : SSet.{0}) (d := i.1 + 1) (n := d) i.2
  have heq : Subcomplex.ofSimplex x.1 = Subcomplex.range (SSet.yonedaEquiv.symm x.1) := by
    apply le_antisymm
    · rw [Subcomplex.ofSimplex_le_iff]
      exact ⟨stdSimplex.objEquiv.symm (𝟙 _), by
        change (SSet.yonedaEquiv.symm x.1).app (op ⦋i.1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) = x.1
        exact Equiv.apply_symm_apply SSet.yonedaEquiv x.1⟩
    · rintro m _ ⟨α, rfl⟩
      have hα : (SSet.yonedaEquiv.symm x.1).app m α = X.map (stdSimplex.objEquiv α).op x.1 := by
        rw [SSet.yonedaEquiv_symm_app]
      rw [hα]
      exact (Subcomplex.ofSimplex x.1).map _ (Subcomplex.mem_ofSimplex_obj x.1)
  rw [heq]
  infer_instance

/-- The `(n + 1)`-th mod-2 homology of the `n`-skeleton of `B C₂` vanishes. -/
theorem isZero_homology_classifyingC2Skeleton_zmod2 (n : ℕ) :
    IsZero ((classifyingC2Skeleton n).homology coeffZMod2 (n + 1)) :=
  SSet.isZero_homology_of_hasDimensionLT (classifyingC2Skeleton n) coeffZMod2 (n + 1) (n + 1) le_rfl

private theorem mem_skeleton_dim_lt {X : SSet.{0}} {d : ℕ} {k : SimplexCategoryᵒᵖ}
    {x : X.obj k} (hx : x ∈ (X.skeleton d).obj k)
    {m : ℕ} {f : k.unop ⟶ ⦋m⦌} [Epi f] {y : X.nonDegenerate m} (hy : x = X.map f.op y.1) :
    m < d := by
  obtain ⟨s, hs⟩ := isSplitEpi_of_epi f
  have hmem : X.map s.op x ∈ (X.skeleton d).obj (op ⦋m⦌) := (X.skeleton d).map s.op hx
  rw [hy, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, hs, op_id, X.map_id] at hmem
  exact (X.mem_skeleton_obj_iff_of_nonDegenerate y d).1 hmem

/-- `freeC2Shift a` preserves `freeC2Space.skeleton (n + 1)`. -/
def freeC2SkeletonShift (n : ℕ) (a : C2) : freeC2Skeleton n ⟶ freeC2Skeleton n :=
  Subcomplex.lift ((freeC2Space.skeleton (n + 1)).ι ≫ freeC2Shift a) <| by
    rintro d _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨m, f, _, y, hy⟩ := freeC2Space.exists_nonDegenerate x
    have hm : m < n + 1 := mem_skeleton_dim_lt hx hy
    have hnat : (freeC2Shift a).app d x = freeC2Space.map f.op ((freeC2Shift a).app (op ⦋m⦌) y.1) := by
      rw [hy]
      exact ConcreteCategory.congr_hom ((freeC2Shift a).naturality f.op) y.1
    change (freeC2Shift a).app d x ∈ (freeC2Space.skeleton (n + 1)).obj d
    rw [hnat]
    exact (freeC2Space.skeleton (n + 1)).map f.op (freeC2Space.mem_skeleton ((freeC2Shift a).app (op ⦋m⦌) y.1) hm)

/-- `freeC2Proj` maps `freeC2Skeleton n` into `classifyingC2Skeleton n`. -/
def freeC2SkeletonProj (n : ℕ) : freeC2Skeleton n ⟶ classifyingC2Skeleton n :=
  Subcomplex.lift ((freeC2Space.skeleton (n + 1)).ι ≫ freeC2Proj) <| by
    rintro d _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨m, f, _, y, hy⟩ := freeC2Space.exists_nonDegenerate x
    have hm : m < n + 1 := mem_skeleton_dim_lt hx hy
    have hnat : freeC2Proj.app d x = classifyingC2.map f.op (freeC2Proj.app (op ⦋m⦌) y.1) := by
      rw [hy]
      exact freeC2Proj_map f.op y.1
    change freeC2Proj.app d x ∈ (classifyingC2.skeleton (n + 1)).obj d
    rw [hnat]
    exact (classifyingC2.skeleton (n + 1)).map f.op
      (classifyingC2.mem_skeleton (freeC2Proj.app (op ⦋m⦌) y.1) hm)

/-- The `SingleObj C2`-diagram of `freeC2Space`. -/
@[expose] def freeC2Diagram : SingleObj C2 ⥤ SSet.{0} where
  obj _ := freeC2Space
  map a := freeC2Shift a
  map_id _ := freeC2Shift_one
  map_comp a b := (freeC2Shift_comp b a).symm

/-- The `SingleObj C2`-diagram of `freeC2Skeleton n`. -/
@[expose] def freeC2SkeletonDiagram (n : ℕ) : SingleObj C2 ⥤ SSet.{0} where
  obj _ := freeC2Skeleton n
  map a := freeC2SkeletonShift n a
  map_id x := by
    apply (cancel_mono (freeC2Space.skeleton (n + 1)).ι).1
    dsimp only [freeC2SkeletonShift]
    rw [Subcomplex.lift_ι, Category.id_comp]
    change (freeC2Space.skeleton (n + 1)).ι ≫ freeC2Shift 1 = (freeC2Space.skeleton (n + 1)).ι
    rw [freeC2Shift_one, Category.comp_id]
  map_comp a b := by
    apply (cancel_mono (freeC2Space.skeleton (n + 1)).ι).1
    dsimp only [freeC2SkeletonShift]
    rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc]
    let a' : C2 := a
    let b' : C2 := b
    change (freeC2Space.skeleton (n + 1)).ι ≫ freeC2Shift (b' * a') =
      (freeC2Space.skeleton (n + 1)).ι ≫ freeC2Shift a' ≫ freeC2Shift b'
    rw [freeC2Shift_comp]

/-- The group element `σ.map (0 → α 0) : C2` associated to `σ : classifyingC2.obj p` and `α : p ⟶ p'`. -/
@[expose] def twistElem {p p' : SimplexCategoryᵒᵖ} (α : p ⟶ p') (σ : classifyingC2.obj p) : C2 :=
  σ.map (HomogeneousBar.fromZero (α.unop.toOrderHom 0))

theorem twistElem_id (p : SimplexCategoryᵒᵖ) (σ : classifyingC2.obj p) :
    twistElem (𝟙 p) σ = 1 := by
  have h0 : HomogeneousBar.fromZero ((𝟙 p).unop.toOrderHom 0) = 𝟙 (0 : Fin (p.unop.len + 1)) :=
    Subsingleton.elim _ _
  dsimp only [twistElem]
  rw [h0]
  exact σ.map_id 0

theorem twistElem_comp {p p' p'' : SimplexCategoryᵒᵖ} (α₁ : p ⟶ p') (α₂ : p' ⟶ p'')
    (σ : classifyingC2.obj p) :
    twistElem (α₁ ≫ α₂) σ = twistElem α₂ (classifyingC2.map α₁ σ) * twistElem α₁ σ := by
  dsimp only [twistElem]
  have hcomp : HomogeneousBar.fromZero (α₁.unop.toOrderHom 0) ≫
      homOfLE (α₁.unop.toOrderHom.monotone (Fin.zero_le (α₂.unop.toOrderHom 0))) =
      HomogeneousBar.fromZero ((α₁ ≫ α₂).unop.toOrderHom 0) := Subsingleton.elim _ _
  rw [← hcomp]
  exact σ.map_comp _ _

theorem liftZero_map_eq {k l : SimplexCategoryᵒᵖ} (α : k ⟶ l) (σ : classifyingC2.obj k)
    (i : Fin (l.unop.len + 1)) :
    HomogeneousBar.liftZero (classifyingC2.map α σ) i =
      twistElem α σ * HomogeneousBar.liftZero σ (α.unop.toOrderHom i) := by
  have hcomp : HomogeneousBar.fromZero (α.unop.toOrderHom 0) ≫
      homOfLE (α.unop.toOrderHom.monotone (Fin.zero_le i)) =
      HomogeneousBar.fromZero (α.unop.toOrderHom i) := Subsingleton.elim _ _
  let g₁ : C2 := twistElem α σ
  let g₂ : C2 := σ.map (homOfLE (α.unop.toOrderHom.monotone (Fin.zero_le i)))
  let g₃ : C2 := σ.map (HomogeneousBar.fromZero (α.unop.toOrderHom i))
  have hmap : g₃ = g₂ * g₁ := by
    change σ.map (HomogeneousBar.fromZero (α.unop.toOrderHom i)) =
      σ.map (HomogeneousBar.fromZero (α.unop.toOrderHom 0)) ≫
        σ.map (homOfLE (α.unop.toOrderHom.monotone (Fin.zero_le i)))
    rw [← hcomp]
    exact σ.map_comp _ _
  change g₂⁻¹ = g₁ * g₃⁻¹
  rw [hmap, mul_inv_rev, mul_inv_cancel_left]

/-- The bisimplicial Borel construction `(p, q) ↦ classifyingC2.obj p × (F.obj *).obj q`. -/
@[expose] def borelBisimplicial (F : SingleObj C2 ⥤ SSet.{0}) : BisimplicialDiagonal.Diagram.{0} where
  obj p :=
    { obj := fun q ↦ classifyingC2.obj p × (F.obj (SingleObj.star C2)).obj q
      map := fun {q q'} β ↦ ↾fun z ↦ (z.1, (F.obj (SingleObj.star C2)).map β z.2)
      map_id := fun q ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
        exact Prod.ext rfl (ConcreteCategory.congr_hom ((F.obj (SingleObj.star C2)).map_id q) y)
      map_comp := fun β₁ β₂ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
        exact Prod.ext rfl (ConcreteCategory.congr_hom ((F.obj (SingleObj.star C2)).map_comp β₁ β₂) y) }
  map {p p'} α :=
    { app := fun q ↦ ↾fun z ↦
        (classifyingC2.map α z.1,
          (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α z.1)).app q z.2)
      naturality := fun {q q'} β ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
        refine Prod.ext rfl ?_
        exact ConcreteCategory.congr_hom
          ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)).naturality β) y }
  map_id p := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext (ConcreteCategory.congr_hom (classifyingC2.map_id p) s) ?_
    change (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem (𝟙 p) s)).app q y = y
    rw [twistElem_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (SingleObj.star C2)) q) y
  map_comp {p p' p''} α₁ α₂ := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext (ConcreteCategory.congr_hom (classifyingC2.map_comp α₁ α₂) s) ?_
    change (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem (α₁ ≫ α₂) s)).app q y =
      (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from
        twistElem α₂ (classifyingC2.map α₁ s))).app q
        ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)).app q y)
    rw [twistElem_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)
        (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₂ (classifyingC2.map α₁ s))) q) y

/-- Naturality of `borelBisimplicial` in a `C2`-equivariant map `η : F ⟶ H`. -/
@[expose] def borelBisimplicialMap {F H : SingleObj C2 ⥤ SSet.{0}} (η : F ⟶ H) :
    borelBisimplicial F ⟶ borelBisimplicial H where
  app p :=
    { app := fun q ↦ ↾fun z ↦ (z.1, (η.app (SingleObj.star C2)).app q z.2)
      naturality := fun {q q'} β ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
        refine Prod.ext rfl ?_
        exact ConcreteCategory.congr_hom ((η.app (SingleObj.star C2)).naturality β) y }
  naturality {p p'} α := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext rfl ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (η.naturality (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)) q) y

/-- The Borel homotopy quotient `F_{h C₂}`, presented directly on diagonal simplices. -/
@[expose] def borelQuotient (F : SingleObj C2 ⥤ SSet.{0}) : SSet.{0} where
  obj k := classifyingC2.obj k × (F.obj (SingleObj.star C2)).obj k
  map {k l} α := ↾fun z ↦
    (classifyingC2.map α z.1,
      (F.obj (SingleObj.star C2)).map α
        ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α z.1)).app k z.2))
  map_id k := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext (ConcreteCategory.congr_hom (classifyingC2.map_id k) s) ?_
    change (F.obj (SingleObj.star C2)).map (𝟙 k)
      ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem (𝟙 k) s)).app k y) = y
    rw [twistElem_id]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (SingleObj.star C2)) k) y
    have h2 := ConcreteCategory.congr_hom ((F.obj (SingleObj.star C2)).map_id k) y
    exact (congrArg ((F.obj (SingleObj.star C2)).map (𝟙 k)) h1).trans h2
  map_comp {k l m} α₁ α₂ := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext (ConcreteCategory.congr_hom (classifyingC2.map_comp α₁ α₂) s) ?_
    change (F.obj (SingleObj.star C2)).map (α₁ ≫ α₂)
        ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem (α₁ ≫ α₂) s)).app k y) =
      (F.obj (SingleObj.star C2)).map α₂
        ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from
          twistElem α₂ (classifyingC2.map α₁ s))).app l
          ((F.obj (SingleObj.star C2)).map α₁
            ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)).app k y)))
    rw [twistElem_comp]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)
        (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₂ (classifyingC2.map α₁ s))) k) y
    have h1' : (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from
          twistElem α₂ (classifyingC2.map α₁ s) * twistElem α₁ s)).app k y =
        (F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from
          twistElem α₂ (classifyingC2.map α₁ s))).app k
          ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)).app k y) := h1
    rw [h1']
    have hnat := ConcreteCategory.congr_hom
      ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₂ (classifyingC2.map α₁ s))).naturality α₁)
      ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α₁ s)).app k y)
    rw [(F.obj (SingleObj.star C2)).map_comp]
    exact congrArg ((F.obj (SingleObj.star C2)).map α₂) hnat.symm

/-- Canonical isomorphism identifying `borelQuotient F` with the bisimplicial diagonal. -/
@[expose] def borelQuotientIsoDiagonal (F : SingleObj C2 ⥤ SSet.{0}) :
    borelQuotient F ≅ BisimplicialDiagonal.diagonal.obj (borelBisimplicial F) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_k _l} _α ↦ by
    apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩; rfl

/-- Functoriality of `borelQuotient` on `C2`-equivariant maps. -/
@[expose] def borelQuotientMap {F H : SingleObj C2 ⥤ SSet.{0}} (η : F ⟶ H) :
    borelQuotient F ⟶ borelQuotient H where
  app k := ↾fun z ↦ (z.1, (η.app (SingleObj.star C2)).app k z.2)
  naturality {k l} α := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
    refine Prod.ext rfl ?_
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (η.naturality (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)) k) y
    have h2 := ConcreteCategory.congr_hom ((η.app (SingleObj.star C2)).naturality α)
      ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)).app k y)
    change (η.app (SingleObj.star C2)).app l
        ((F.obj (SingleObj.star C2)).map α
          ((F.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)).app k y)) =
      (H.obj (SingleObj.star C2)).map α
        ((H.map (show SingleObj.star C2 ⟶ SingleObj.star C2 from twistElem α s)).app k
          ((η.app (SingleObj.star C2)).app k y))
    exact h2.trans (congrArg ((H.obj (SingleObj.star C2)).map α) h1)

theorem borelQuotientIsoDiagonal_natural {F H : SingleObj C2 ⥤ SSet.{0}} (η : F ⟶ H) :
    borelQuotientMap η ≫ (borelQuotientIsoDiagonal H).hom =
      (borelQuotientIsoDiagonal F).hom ≫ BisimplicialDiagonal.diagonal.map (borelBisimplicialMap η) := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩; rfl

/-- The canonical projection `F_{h C₂} ⟶ B C₂`. -/
@[expose] def borelFst (F : SingleObj C2 ⥤ SSet.{0}) : borelQuotient F ⟶ classifyingC2 where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

theorem borelQuotientMap_comp_fst {F H : SingleObj C2 ⥤ SSet.{0}} (η : F ⟶ H) :
    borelQuotientMap η ≫ borelFst H = borelFst F := rfl

/-- For `F = freeC2Diagram`, `borelFst` is a strict simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_borelFst_freeC2 :
    HasSimplicialHomotopyInverse (borelFst freeC2Diagram) := by
  let s : classifyingC2 ⟶ borelQuotient freeC2Diagram :=
    { app := fun k ↦ ↾fun σ ↦ (σ, Codiscrete.equivFun.symm (HomogeneousBar.liftZero σ))
      naturality := fun {k l} α ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        refine Prod.ext rfl (Codiscrete.equivFun.injective (funext fun i ↦ ?_))
        exact liftZero_map_eq α σ i }
  have hs_fst : s ≫ borelFst freeC2Diagram = 𝟙 classifyingC2 := rfl
  let H : borelQuotient freeC2Diagram ⊗ Δ[1] ⟶ borelQuotient freeC2Diagram :=
    { app := fun k ↦ ↾fun z ↦
        (z.1.1, Codiscrete.equivFun.symm fun i ↦
          if (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := k) z.2).toOrderHom i = 0
          then HomogeneousBar.liftZero z.1.1 i
          else Codiscrete.equivFun z.1.2 i)
      naturality := fun {k l} α ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨σ, x⟩, θ⟩
        refine Prod.ext rfl (Codiscrete.equivFun.injective (funext fun i ↦ ?_))
        have hθ : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom i =
            (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom i) := by
          simp [SSet.stdSimplex.map_apply]
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom i = 0
            then HomogeneousBar.liftZero (classifyingC2.map α σ) i
            else twistElem α σ * Codiscrete.equivFun x (α.unop.toOrderHom i)) =
          twistElem α σ *
            (if (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom i) = 0
            then HomogeneousBar.liftZero σ (α.unop.toOrderHom i)
            else Codiscrete.equivFun x (α.unop.toOrderHom i))
        rw [hθ, liftZero_map_eq α σ i]
        split_ifs <;> rfl }
  have hH₀ : SSet.ι₀ ≫ H = borelFst freeC2Diagram ≫ s := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨σ, x⟩
    refine Prod.ext rfl (Codiscrete.equivFun.injective (funext fun i ↦ ?_))
    change (if (0 : Fin 2) = 0 then HomogeneousBar.liftZero σ i else Codiscrete.equivFun x i) =
      HomogeneousBar.liftZero σ i
    rfl
  have hH₁ : SSet.ι₁ ≫ H = 𝟙 (borelQuotient freeC2Diagram) := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨σ, x⟩
    refine Prod.ext rfl (Codiscrete.equivFun.injective (funext fun i ↦ ?_))
    change (if (1 : Fin 2) = 0 then HomogeneousBar.liftZero σ i else Codiscrete.equivFun x i) =
      Codiscrete.equivFun x i
    rfl
  exact ⟨s, ⟨simplicialHomotopyOfCylinder H hH₀ hH₁⟩,
    ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst classifyingC2 Δ[1])
      (by rw [SSet.ι₀_fst, hs_fst]) (by rw [SSet.ι₁_fst])⟩⟩

/-- Projection from `borelQuotient (freeC2SkeletonDiagram n)` to `classifyingC2Skeleton n`. -/
def borelSndSkeleton (n : ℕ) : borelQuotient (freeC2SkeletonDiagram n) ⟶ classifyingC2Skeleton n where
  app k := ↾fun z ↦ (freeC2SkeletonProj n).app k z.2
  naturality {k l} α := by
    apply ConcreteCategory.hom_ext; rintro ⟨σ, ⟨x, hx⟩⟩
    apply Subtype.ext
    change freeC2Proj.app l (freeC2Space.map α ((freeC2Shift (twistElem α σ)).app k x)) =
      classifyingC2.map α (freeC2Proj.app k x)
    have hnat := ConcreteCategory.congr_hom (freeC2Proj.naturality α) ((freeC2Shift (twistElem α σ)).app k x)
    have hsh := ConcreteCategory.congr_hom (NatTrans.congr_app (freeC2Shift_comp_proj (twistElem α σ)) k) x
    exact hnat.trans (congrArg (classifyingC2.map α) hsh)

/-- On `freeC2SkeletonDiagram n`, `borelFst` is simplicially homotopic to
`borelSndSkeleton n ≫ (classifyingC2.skeleton (n + 1)).ι`. -/
def homotopy_borelFst_borelSndSkeleton (n : ℕ) :
    SSet.Homotopy (borelFst (freeC2SkeletonDiagram n))
      (borelSndSkeleton n ≫ (classifyingC2.skeleton (n + 1)).ι) := by
  let H : borelQuotient (freeC2SkeletonDiagram n) ⊗ Δ[1] ⟶ classifyingC2 :=
    { app := fun k ↦ ↾fun z ↦
        freeC2Proj.app k (Codiscrete.equivFun.symm fun i ↦
          if (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := k) z.2).toOrderHom i = 0
          then HomogeneousBar.liftZero z.1.1 i
          else Codiscrete.equivFun z.1.2.1 i)
      naturality := fun {k l} α ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨σ, ⟨x, hx⟩⟩, θ⟩
        let a : C2 := twistElem α σ
        have hθ (i : Fin (l.unop.len + 1)) :
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom i =
              (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom i) := by
          simp [SSet.stdSimplex.map_apply]
        have hvec : ((Codiscrete.equivFun (X := C2)).symm fun i ↦
            if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom i = 0
            then HomogeneousBar.liftZero (classifyingC2.map α σ) i
            else a * Codiscrete.equivFun x (α.unop.toOrderHom i)) =
          (freeC2Shift a).app l (freeC2Space.map α ((Codiscrete.equivFun (X := C2)).symm fun j ↦
            if (SSet.stdSimplex.objEquiv θ).toOrderHom j = 0
            then HomogeneousBar.liftZero σ j
            else Codiscrete.equivFun x j)) := by
          apply Codiscrete.equivFun.injective; funext i
          rw [Equiv.apply_symm_apply, hθ i, liftZero_map_eq α σ i]
          change _ = a * (if (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom i) = 0
            then HomogeneousBar.liftZero σ (α.unop.toOrderHom i)
            else Codiscrete.equivFun x (α.unop.toOrderHom i))
          split_ifs <;> rfl
        let y0 : freeC2Space.obj k := (Codiscrete.equivFun (X := C2)).symm fun j ↦
          if (SSet.stdSimplex.objEquiv θ).toOrderHom j = 0
          then HomogeneousBar.liftZero σ j
          else Codiscrete.equivFun x j
        change freeC2Proj.app l ((Codiscrete.equivFun (X := C2)).symm fun i ↦
            if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom i = 0
            then HomogeneousBar.liftZero (classifyingC2.map α σ) i
            else a * Codiscrete.equivFun x (α.unop.toOrderHom i)) =
          classifyingC2.map α (freeC2Proj.app k y0)
        rw [hvec]
        have hsh : freeC2Proj.app l ((freeC2Shift a).app l (freeC2Space.map α y0)) =
            freeC2Proj.app l (freeC2Space.map α y0) := by
          rw [freeC2Proj_app, freeC2Proj_app]
          exact HomogeneousBar.simplex_translate a (Codiscrete.equivFun (freeC2Space.map α y0))
        exact hsh.trans (freeC2Proj_map α y0) }
  refine simplicialHomotopyOfCylinder H ?_ ?_
  · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨σ, ⟨x, hx⟩⟩
    change freeC2Proj.app k ((Codiscrete.equivFun (X := C2)).symm fun i ↦
      if (0 : Fin 2) = 0 then HomogeneousBar.liftZero σ i else Codiscrete.equivFun x i) = σ
    rw [freeC2Proj_app, Equiv.apply_symm_apply]
    exact HomogeneousBar.liftZero_spec σ
  · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨σ, ⟨x, hx⟩⟩
    change freeC2Proj.app k ((Codiscrete.equivFun (X := C2)).symm fun i ↦
      if (1 : Fin 2) = 0 then HomogeneousBar.liftZero σ i else Codiscrete.equivFun x i) =
      freeC2Proj.app k x
    exact congrArg (freeC2Proj.app k) (Equiv.symm_apply_apply Codiscrete.equivFun x)

/-- Any geometric weak equivalence of `SSet.{0}` induces an isomorphism on simplicial homology
with coefficients in `R : AddCommGrpCat.{0}`. -/
theorem isIso_homologyMap_of_geometric {X Y : SSet.{0}} (f : X ⟶ Y)
    (hf : simplicialGeometricWeakEquivalences f) (R : AddCommGrpCat.{0}) (d : ℕ) :
    IsIso (SSet.homologyMap f R d) := by
  have hq_unit (Z : SSet.{0}) :
      IsIso (SSet.homologyMap (kanReplacementUnit.app Z) R d) := by
    have hq : QuasiIso (SSet.chainComplexMap (kanReplacementUnit.app Z) R) :=
      quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_kanReplacementUnit Z)
    exact (quasiIsoAt_iff_isIso_homologyMap _ d).1 ((quasiIso_iff _).1 hq d)
  have h1 : IsIso (SSet.homologyMap (kanReplacementUnit.app X) R d) := hq_unit X
  have h2 : IsIso (SSet.homologyMap (kanReplacementUnit.app Y) R d) := hq_unit Y
  have hRep : HasSimplicialHomotopyInverse (kanReplacement.map f) := by
    let : (kanReplacement.obj X).KanComplex := kanComplex_kanReplacement X
    let : (kanReplacement.obj Y).KanComplex := kanComplex_kanReplacement Y
    have hIso : IsIso (toKanHomotopyCategory.map f) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
    have hηX : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app X)) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit X)
    have hηY : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app Y)) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit Y)
    have hnatK : toKanHomotopyCategory.map (kanReplacementUnit.app X) ≫
        toKanHomotopyCategory.map (kanReplacement.map f) =
        toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map (kanReplacementUnit.app Y) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg toKanHomotopyCategory.map (kanReplacementUnit.naturality f).symm
    have hcompK : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app X) ≫
        toKanHomotopyCategory.map (kanReplacement.map f)) := by
      rw [hnatK]; infer_instance
    have hIsoK : IsIso (toKanHomotopyCategory.map (kanReplacement.map f)) :=
      IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (kanReplacementUnit.app X))
        (toKanHomotopyCategory.map (kanReplacement.map f))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (kanReplacement.map f)).1 hIsoK
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ := hRep
  have h3 : IsIso (SSet.homologyMap (kanReplacement.map f) R d) := by
    refine ⟨⟨SSet.homologyMap g R d, ?_, ?_⟩⟩
    · rw [← SSet.homologyMap_comp, SSet.Homotopy.congr_homologyMap Hfg R d]
      exact (SSet.homologyFunctor R d).map_id _
    · rw [← SSet.homologyMap_comp, SSet.Homotopy.congr_homologyMap Hgf R d]
      exact (SSet.homologyFunctor R d).map_id _
  have hnat : SSet.homologyMap f R d ≫ SSet.homologyMap (kanReplacementUnit.app Y) R d =
      SSet.homologyMap (kanReplacementUnit.app X) R d ≫
        SSet.homologyMap (kanReplacement.map f) R d := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    exact congrArg (fun h ↦ SSet.homologyMap h R d) (kanReplacementUnit.naturality f)
  have hcomp : IsIso (SSet.homologyMap f R d ≫ SSet.homologyMap (kanReplacementUnit.app Y) R d) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right (SSet.homologyMap f R d)
    (SSet.homologyMap (kanReplacementUnit.app Y) R d)

/-- `borelQuotientMap` carries `kanReplacementUnit` on `freeC2SkeletonDiagram n` to a geometric
weak equivalence (levelwise it is `disc ◁ kanReplacementUnit`, hence an anodyne extension). -/
theorem geometric_borelQuotientMap_kanReplacementUnit (n : ℕ) :
    let F := freeC2SkeletonDiagram n
    let η : F ⟶ F ⋙ kanReplacement :=
      { app := fun c ↦ kanReplacementUnit.app (F.obj c)
        naturality := fun {_ _} f ↦ kanReplacementUnit.naturality (F.map f) }
    simplicialGeometricWeakEquivalences (borelQuotientMap η) := by
  intro F η
  have hdiag : simplicialGeometricWeakEquivalences
      (BisimplicialDiagonal.diagonal.map (borelBisimplicialMap η)) := by
    let := kanQuillenModelCategory.{0}
    refine (weakEquivalence_iff _).1
      (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence
        (borelBisimplicialMap η) fun p ↦ (weakEquivalence_iff _).2 ?_)
    apply simplicialGeometricWeakEquivalences_of_anodyneExtensions
    let disc : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (classifyingC2.obj p)
    have hwhisk : SSet.anodyneExtensions (disc ◁ kanReplacementUnit.app (freeC2Skeleton n)) :=
      (anodyneExtensions_kanReplacementUnit (freeC2Skeleton n)).whiskerLeft disc
    have hEq : (borelBisimplicialMap η).app p = disc ◁ kanReplacementUnit.app (freeC2Skeleton n) := by
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩; rfl
    rw [hEq]
    exact hwhisk
  have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hfac : borelQuotientMap η = (borelQuotientIsoDiagonal F).hom ≫
      BisimplicialDiagonal.diagonal.map (borelBisimplicialMap η) ≫
      (borelQuotientIsoDiagonal (F ⋙ kanReplacement)).inv := by
    rw [← Category.assoc, ← borelQuotientIsoDiagonal_natural η, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hdiag
      (simplicialGeometricWeakEquivalences.of_isIso _))

/-- **Key mod-2 obstruction (Hub #4081 #8028482572)**: there is no `C₂`-equivariant simplicial map
from `E C₂` to `kanReplacement.obj (freeC2Skeleton n)` for any `n : ℕ`. -/
theorem isEmpty_equivariant_map_to_kanReplacement_skeleton (n : ℕ) :
    IsEmpty (freeC2Diagram ⟶ freeC2SkeletonDiagram n ⋙ kanReplacement) := by
  refine ⟨fun g ↦ ?_⟩
  let F := freeC2SkeletonDiagram n
  let η : F ⟶ F ⋙ kanReplacement :=
    { app := fun c ↦ kanReplacementUnit.app (F.obj c)
      naturality := fun {_ _} f ↦ kanReplacementUnit.naturality (F.map f) }
  have hweq_fst : simplicialGeometricWeakEquivalences (borelFst freeC2Diagram) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hasSimplicialHomotopyInverse_borelFst_freeC2
  have hweq_η : simplicialGeometricWeakEquivalences (borelQuotientMap η) :=
    geometric_borelQuotientMap_kanReplacementUnit n
  have hIso1 : IsIso (SSet.homologyMap (borelFst freeC2Diagram) coeffZMod2 (n + 1)) :=
    isIso_homologyMap_of_geometric _ hweq_fst coeffZMod2 (n + 1)
  have hIso2 : IsIso (SSet.homologyMap (borelQuotientMap η) coeffZMod2 (n + 1)) :=
    isIso_homologyMap_of_geometric _ hweq_η coeffZMod2 (n + 1)
  have hH_sk : IsZero ((classifyingC2Skeleton n).homology coeffZMod2 (n + 1)) :=
    isZero_homology_classifyingC2Skeleton_zmod2 n
  have h_zero_sk : SSet.homologyMap (borelFst (freeC2SkeletonDiagram n)) coeffZMod2 (n + 1) = 0 := by
    rw [SSet.Homotopy.congr_homologyMap (homotopy_borelFst_borelSndSkeleton n) coeffZMod2 (n + 1),
      SSet.homologyMap_comp,
      hH_sk.eq_of_src (SSet.homologyMap (classifyingC2.skeleton (n + 1)).ι coeffZMod2 (n + 1)) 0,
      comp_zero]
  have h_zero_kn : SSet.homologyMap (borelFst (freeC2SkeletonDiagram n ⋙ kanReplacement))
      coeffZMod2 (n + 1) = 0 := by
    apply (cancel_epi (SSet.homologyMap (borelQuotientMap η) coeffZMod2 (n + 1))).1
    rw [comp_zero, ← SSet.homologyMap_comp, borelQuotientMap_comp_fst]
    exact h_zero_sk
  have h_zero_fst : SSet.homologyMap (borelFst freeC2Diagram) coeffZMod2 (n + 1) = 0 := by
    rw [← borelQuotientMap_comp_fst g, SSet.homologyMap_comp, h_zero_kn, comp_zero]
  have h_id_zero : (𝟙 (classifyingC2.homology coeffZMod2 (n + 1))) = 0 := by
    apply (cancel_epi (SSet.homologyMap (borelFst freeC2Diagram) coeffZMod2 (n + 1))).1
    rw [Category.comp_id, comp_zero, h_zero_fst]
  exact not_isZero_homology_classifyingC2_zmod2 (n + 1) ((IsZero.iff_id_eq_zero _).2 h_id_zero)

/-! ### Section 4: Coordinate-`i` presheaf/sheaf tower and coherent coordinate restriction `S_i` -/

section TowerAndCoordinateRestriction

private abbrev UL := SSet.uliftFunctor.{1, 0}

/-- The lifted nerve of `ℕ`, used to index the skeletal tower and the stalk colimit. -/
private abbrev TowerIndex : SSet.{1} := UL.obj (nerve ℕ)

private instance : FunctorToTypes.Small.{0} TowerIndex :=
  fun _ ↦ small_of_injective ULift.down_injective

private theorem isFiltered_towerIndex : HigherToposTheory.IsFiltered TowerIndex := by
  have h : HigherToposTheory.IsFiltered (nerve ℕ) := isFiltered_nerve_iff_ordinary.2 inferInstance
  rw [HigherToposTheory.IsFiltered, ← Cardinal.lift_aleph0.{1, 0}]
  exact (isKappaFiltered_lift_iff.{1, 0, 1} _ _).2
    ((isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{0, 1} _ _).2
        ((isKappaFiltered_iff_shared _ _).1 h)))

/-- The lifted classifying space `B C₂` in `SSet.{1}`. -/
private abbrev liftedClassifyingC2 : SSet.{1} := UL.obj classifyingC2

/-- The unique vertex of `liftedClassifyingC2`. -/
private abbrev classifyingC2Star : liftedClassifyingC2 _⦋0⦌ :=
  ULift.up (nerveEquiv.symm (SingleObj.star C2))

private theorem classifyingC2Star_unique (v : liftedClassifyingC2 _⦋0⦌) :
    v = classifyingC2Star := by
  apply ULift.ext
  apply ComposableArrows.ext₀
  exact Subsingleton.elim _ _

/-- A finite `ProfiniteC2`-set `U` is coordinate-`i`-free if every point stabilizer lies in
`ker(coordProj i)`. Equivalently, `U` admits a `ProfiniteC2`-equivariant map to `C2` with action
via `coordProj i`. -/
private def IsCoordFree (i : ℕ) (U : FiniteSite) : Prop :=
  ∀ (u : finitePoints.obj U) (g : ProfiniteC2),
    ((finiteSiteEquiv.functor.obj U).obj.ρ g).asHom u = u → coordProj i g = 1

private theorem IsCoordFree.of_hom {i : ℕ} {U V : FiniteSite} (f : V ⟶ U)
    (hU : IsCoordFree i U) : IsCoordFree i V := by
  intro v g hgv
  apply hU (finitePoints.map f v) g
  have hcomm : ((finiteSiteEquiv.functor.obj U).obj.ρ g).asHom (finitePoints.map f v) =
      finitePoints.map f (((finiteSiteEquiv.functor.obj V).obj.ρ g).asHom v) :=
    (ConcreteCategory.congr_hom ((finiteSiteEquiv.functor.map f).hom.comm g) v).symm
  rw [hcomm, hgv]

private theorem isCoordFree_levelOrbit (i k : ℕ) (hk : i < k) :
    IsCoordFree i (levelOrbit k) := by
  intro u g hgu
  have hcomm : (levelOrbitComparison k).hom.hom.hom
      (((finiteSiteEquiv.functor.obj (levelOrbit k)).obj.ρ g).asHom u) =
      ((levelOrbitAction k).obj.ρ g).asHom ((levelOrbitComparison k).hom.hom.hom u) :=
    ConcreteCategory.congr_hom ((levelOrbitComparison k).hom.hom.comm g) u
  have heq : ((levelOrbitAction k).obj.ρ g).asHom ((levelOrbitComparison k).hom.hom.hom u) =
      (levelOrbitComparison k).hom.hom.hom u := by
    rw [← hcomm, hgu]
  have hi := congrFun heq ⟨i, hk⟩
  change g i * (levelOrbitComparison k).hom.hom.hom u ⟨i, hk⟩ =
    (levelOrbitComparison k).hom.hom.hom u ⟨i, hk⟩ at hi
  exact mul_right_cancel (hi.trans (one_mul _).symm)

private local instance instDecidableIsCoordFree (i : ℕ) : DecidablePred (IsCoordFree i) :=
  Classical.decPred _

/-- The trivial one-point `ProfiniteC2`-set as an object of `FiniteActions`. -/
private def terminalFiniteAction : FiniteActions :=
  ⟨Action.FintypeCat.ofMulAction ProfiniteC2 (FintypeCat.of PUnit),
    Action.trivialOnSet_le_isContinuous (levelSubgroup 0) _ fun _ _ ↦ by
      ext x; exact PUnit.ext _ _⟩

/-- The terminal object `1` of `FiniteSite`. -/
private def terminalFiniteSite : FiniteSite :=
  finiteSiteEquiv.inverse.obj terminalFiniteAction

private def isTerminal_terminalFiniteSite : IsTerminal terminalFiniteSite := by
  refine IsTerminal.ofUniqueHom (fun U ↦ finiteSiteEquiv.functor.preimage
    ((InducedCategory.homMk ⟨FintypeCat.homMk (Y := FintypeCat.of PUnit) fun _ ↦ PUnit.unit,
      fun _ ↦ rfl⟩ :
      finiteSiteEquiv.functor.obj U ⟶ terminalFiniteAction) ≫
      finiteSiteEquiv.counitIso.inv.app terminalFiniteAction)) fun U f ↦ ?_
  apply finiteSiteEquiv.functor.map_injective
  rw [Functor.map_preimage]
  apply (cancel_mono (finiteSiteEquiv.counitIso.hom.app terminalFiniteAction)).1
  apply InducedCategory.hom_ext; apply Action.Hom.ext; ext x
  exact PUnit.ext _ _

/-- The `∞`-sieve on `nerve FiniteSite` of coordinate-`i`-free finite `ProfiniteC2`-sets. -/
private def coordFreeSieve (i : ℕ) : InfinitySieve (nerve FiniteSite) where
  obj c := IsCoordFree i (nerveEquiv (HomotopyCategory.objEquiv c))
  closed := (InfinitySieve.closed_iff_edges _).2 fun f hf ↦ by
    let e : (nerve FiniteSite).Edge (edgeVertex f 0) (edgeVertex f 1) := edgeOfMap f
    have h0 : e.edge.obj 0 = nerveEquiv (edgeVertex f 0) := congrArg nerveEquiv e.src_eq
    have h1 : e.edge.obj 1 = nerveEquiv (edgeVertex f 1) := congrArg nerveEquiv e.tgt_eq
    exact h0 ▸ IsCoordFree.of_hom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (h1.symm ▸ hf)

private theorem coordFreeSieve_obj_mk (i : ℕ) (U : FiniteSite) :
    (coordFreeSieve i).obj (HomotopyCategory.mk (nerveEquiv.symm U)) ↔ IsCoordFree i U :=
  Iff.rfl

/-- The terminal vertex of `nerve FiniteSite`. -/
private abbrev terminalSiteVertex : (nerve FiniteSite) _⦋0⦌ :=
  ComposableArrows.mk₀ terminalFiniteSite

/-- The homotopy-category sieve on `terminalSiteVertex` of coordinate-`i`-free objects. -/
private def coordFreeHomotopySieve (i : ℕ) : Sieve (HomotopyCategory.mk terminalSiteVertex) where
  arrows d _ := IsCoordFree i (nerveEquiv (HomotopyCategory.objEquiv d))
  downward_closed {d d'} {f} hf g := by
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom g
    have h0 : e.edge.obj 0 = nerveEquiv (HomotopyCategory.objEquiv d') := congrArg nerveEquiv e.src_eq
    have h1 : e.edge.obj 1 = nerveEquiv (HomotopyCategory.objEquiv d) := congrArg nerveEquiv e.tgt_eq
    exact h0 ▸ IsCoordFree.of_hom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (h1.symm ▸ hf)

/-- The coordinate-`i`-free `ObjectSieve` on the terminal vertex `terminalSiteVertex`. -/
private def coordFreeTerminalSieve (i : ℕ) : ObjectSieve terminalSiteVertex :=
  sieveEquivObjectSieve terminalSiteVertex (coordFreeHomotopySieve i)

private theorem coordFreeTerminalSieve_obj (i : ℕ)
    (v : (simplicialOvercategory (SSet.const terminalSiteVertex : Δ[0] ⟶ nerve FiniteSite)) _⦋0⦌) :
    (coordFreeTerminalSieve i).obj (HomotopyCategory.mk v) ↔
      IsCoordFree i (nerveEquiv (edgeVertex (overVertexEdge terminalSiteVertex v) 0)) := by
  rw [coordFreeTerminalSieve, sieveEquivObjectSieve_apply_obj, overHomotopyFunctor_obj_mk]
  change IsCoordFree i (nerveEquiv ((simplicialOvercategoryProjection _).app (op ⦋0⦌) v)) ↔ _
  have hsrc : (simplicialOvercategoryProjection
      (SSet.const terminalSiteVertex : Δ[0] ⟶ nerve FiniteSite)).app (op ⦋0⦌) v =
      edgeVertex (overVertexEdge terminalSiteVertex v) 0 := by
    rw [← edge_δ_one, ← (overVertexEdgeStruct terminalSiteVertex v).src_eq]; rfl
  rw [hsrc]

private theorem coordFreeTerminalSieve_mem_infinityTopology (i : ℕ) :
    coordFreeTerminalSieve i ∈ infinityTopology.sieves terminalSiteVertex := by
  let E : (nerve FiniteSite).HomotopyCategory ≌ FiniteSite :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of FiniteSite)))
  have hEc₀ : E.functor.obj (HomotopyCategory.mk terminalSiteVertex) = terminalFiniteSite :=
    SiteSheaves.counit_obj_mk₀ terminalFiniteSite
  change (sieveEquivObjectSieve terminalSiteVertex).symm (coordFreeTerminalSieve i) ∈
    (grothendieckTopologyEquivOfEquivalence E).symm finiteTopology
      (HomotopyCategory.mk terminalSiteVertex)
  unfold coordFreeTerminalSieve
  rw [OrderIso.symm_apply_apply]
  intro u
  let q : levelOrbit (i + 1) ⟶ E.functor.obj (HomotopyCategory.mk terminalSiteVertex) :=
    isTerminal_terminalFiniteSite.from (levelOrbit (i + 1)) ≫ eqToHom hEc₀.symm
  refine ⟨levelOrbit (i + 1), q, ?_,
    (levelOrbitComparison (i + 1)).inv.hom.hom (levelBasepoint (i + 1)), ?_⟩
  · change IsCoordFree i (nerveEquiv (HomotopyCategory.objEquiv (E.inverse.obj (levelOrbit (i + 1)))))
    let X : (nerve FiniteSite) _⦋0⦌ := HomotopyCategory.objEquiv (E.inverse.obj (levelOrbit (i + 1)))
    have hXeq : X = ComposableArrows.mk₀ (nerveEquiv X) := (Equiv.symm_apply_apply nerveEquiv X).symm
    have hXmk : E.inverse.obj (levelOrbit (i + 1)) =
        HomotopyCategory.mk (ComposableArrows.mk₀ (nerveEquiv X)) := by
      rw [← hXeq]
      exact (HomotopyCategory.objEquiv.symm_apply_apply _).symm
    have hEX : E.functor.obj (E.inverse.obj (levelOrbit (i + 1))) = nerveEquiv X := by
      rw [hXmk]; exact SiteSheaves.counit_obj_mk₀ (nerveEquiv X)
    let isoX : nerveEquiv X ≅ levelOrbit (i + 1) :=
      eqToIso hEX.symm ≪≫ E.counitIso.app (levelOrbit (i + 1))
    exact IsCoordFree.of_hom isoX.hom (isCoordFree_levelOrbit i (i + 1) (Nat.lt_succ_self i))
  · have hterm : Subsingleton (finitePoints.obj (E.functor.obj (HomotopyCategory.mk terminalSiteVertex))) := by
      rw [hEc₀]
      refine ⟨fun a b ↦ ?_⟩
      have hEq : finitePoints.obj terminalFiniteSite → PUnit :=
        (finiteSiteEquiv.counitIso.app terminalFiniteAction).hom.hom.hom
      have ha : ((finiteSiteEquiv.counitIso.app terminalFiniteAction).hom ≫
          (finiteSiteEquiv.counitIso.app terminalFiniteAction).inv).hom.hom a = a := by
        rw [Iso.hom_inv_id]; rfl
      have hb : ((finiteSiteEquiv.counitIso.app terminalFiniteAction).hom ≫
          (finiteSiteEquiv.counitIso.app terminalFiniteAction).inv).hom.hom b = b := by
        rw [Iso.hom_inv_id]; rfl
      rw [← ha, ← hb]
      exact congrArg ((finiteSiteEquiv.counitIso.app terminalFiniteAction).inv.hom.hom)
        (PUnit.ext (hEq a) (hEq b))
    exact Subsingleton.elim _ _

/-! #### Raw and Kan-replaced skeletal towers -/

/-- The raw simplicial presheaf `U ↦ EquivMap_G(U, E^{(n)} C₂)` with `G` acting via `coordProj i`. -/
private def rawTowerObj (i n : ℕ) (U : FiniteSite) : SSet.{0} where
  obj k :=
    { f : finitePoints.obj U → (freeC2Skeleton n).obj k //
      ∀ (g : ProfiniteC2) (u : finitePoints.obj U),
        f (((finiteSiteEquiv.functor.obj U).obj.ρ g).asHom u) =
          (freeC2SkeletonShift n (coordProj i g)).app k (f u) }
  map {k l} α := ↾fun f ↦
    ⟨fun u ↦ (freeC2Skeleton n).map α (f.1 u), fun g u ↦ by
      dsimp only
      rw [f.2 g u]
      exact ConcreteCategory.congr_hom ((freeC2SkeletonShift n (coordProj i g)).naturality α) (f.1 u)⟩
  map_id k := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u
    exact ConcreteCategory.congr_hom ((freeC2Skeleton n).map_id k) (f.1 u)
  map_comp {k l m} α₁ α₂ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u
    exact ConcreteCategory.congr_hom ((freeC2Skeleton n).map_comp α₁ α₂) (f.1 u)

/-- Inclusion `rawTowerObj i n U ⟶ rawTowerObj i m U` for `n ≤ m`. -/
private def rawTowerStep (i : ℕ) {n m : ℕ} (h : n ≤ m) (U : FiniteSite) :
    rawTowerObj i n U ⟶ rawTowerObj i m U where
  app k := ↾fun f ↦
    ⟨fun u ↦ ⟨(f.1 u).1, freeC2Space.skeleton.monotone (Nat.add_le_add_right h 1) k (f.1 u).2⟩,
      fun g u ↦ by
        apply Subtype.ext
        have hEq := congrArg Subtype.val (f.2 g u)
        exact hEq⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u; rfl

/-- Contravariant restriction `rawTowerObj i n U ⟶ rawTowerObj i n V` along `φ : V ⟶ U`. -/
private def rawTowerRestrict (i n : ℕ) {U V : FiniteSite} (φ : V ⟶ U) :
    rawTowerObj i n U ⟶ rawTowerObj i n V where
  app k := ↾fun f ↦
    ⟨fun v ↦ f.1 (finitePoints.map φ v), fun g v ↦ by
      dsimp only
      have hcomm : finitePoints.map φ (((finiteSiteEquiv.functor.obj V).obj.ρ g).asHom v) =
          ((finiteSiteEquiv.functor.obj U).obj.ρ g).asHom (finitePoints.map φ v) :=
        ConcreteCategory.congr_hom ((finiteSiteEquiv.functor.map φ).hom.comm g) v
      rw [hcomm]
      exact f.2 g (finitePoints.map φ v)⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext v; rfl

/-- The `ℕ`-diagram `n ↦ rawTowerObj i n U`. -/
private def rawTowerDiagram (i : ℕ) (U : FiniteSite) : ℕ ⥤ SSet.{0} where
  obj n := rawTowerObj i n U
  map h := rawTowerStep i (leOfHom h) U
  map_id _ := by apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u; rfl
  map_comp _ _ := by apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u; rfl

/-- The colimit `EquivMap_G(U, E C₂)` of `rawTowerDiagram i U`. -/
private def rawTowerLimitObj (i : ℕ) (U : FiniteSite) : SSet.{0} where
  obj k :=
    { f : finitePoints.obj U → freeC2Space.obj k //
      ∀ (g : ProfiniteC2) (u : finitePoints.obj U),
        f (((finiteSiteEquiv.functor.obj U).obj.ρ g).asHom u) =
          (freeC2Shift (coordProj i g)).app k (f u) }
  map {k l} α := ↾fun f ↦
    ⟨fun u ↦ freeC2Space.map α (f.1 u), fun g u ↦ by
      dsimp only
      rw [f.2 g u]
      exact ConcreteCategory.congr_hom ((freeC2Shift (coordProj i g)).naturality α) (f.1 u)⟩
  map_id k := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u
    exact ConcreteCategory.congr_hom (freeC2Space.map_id k) (f.1 u)
  map_comp {k l m} α₁ α₂ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u
    exact ConcreteCategory.congr_hom (freeC2Space.map_comp α₁ α₂) (f.1 u)

/-- Cocone `rawTowerDiagram i U ⟶ rawTowerLimitObj i U`. -/
private def rawTowerLimitCocone (i : ℕ) (U : FiniteSite) : Cocone (rawTowerDiagram i U) where
  pt := rawTowerLimitObj i U
  ι :=
    { app := fun n ↦
        { app := fun k ↦ ↾fun f ↦ ⟨fun u ↦ (f.1 u).1, fun g u ↦ congrArg Subtype.val (f.2 g u)⟩
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u; rfl }
      naturality := fun _ _ _ ↦ by
        apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; funext u; rfl }

/-- `colim_n (rawTowerObj i n U) ⟶ rawTowerLimitObj i U` is an isomorphism of simplicial sets
(at degree `k`, every simplex lies in `freeC2Skeleton k.unop.len`). -/
private theorem isIso_colimDesc_rawTower (i : ℕ) (U : FiniteSite) :
    IsIso (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y hxy
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj k
    let hc := isColimitOfPreserves ev (colimit.isColimit (rawTowerDiagram i U))
    obtain ⟨n₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    obtain ⟨n₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
    let n := max n₁ n₂
    have h1 : (colimit.ι (rawTowerDiagram i U) n₁).app k a₁ =
        (colimit.ι (rawTowerDiagram i U) n).app k
          ((rawTowerStep i (le_max_left n₁ n₂) U).app k a₁) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (rawTowerDiagram i U) (homOfLE (le_max_left n₁ n₂))) k) a₁).symm
    have h2 : (colimit.ι (rawTowerDiagram i U) n₂).app k a₂ =
        (colimit.ι (rawTowerDiagram i U) n).app k
          ((rawTowerStep i (le_max_right n₁ n₂) U).app k a₂) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (rawTowerDiagram i U) (homOfLE (le_max_right n₁ n₂))) k) a₂).symm
    change (colimit.ι (rawTowerDiagram i U) n₁).app k a₁ =
      (colimit.ι (rawTowerDiagram i U) n₂).app k a₂
    change (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)).app k
        ((colimit.ι (rawTowerDiagram i U) n₁).app k a₁) =
      (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)).app k
        ((colimit.ι (rawTowerDiagram i U) n₂).app k a₂) at hxy
    rw [h1, h2] at hxy ⊢
    congr 1
    have hL : (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)).app k
        ((colimit.ι (rawTowerDiagram i U) n).app k ((rawTowerStep i (le_max_left n₁ n₂) U).app k a₁)) =
        ((rawTowerLimitCocone i U).ι.app n).app k ((rawTowerStep i (le_max_left n₁ n₂) U).app k a₁) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.ι_desc (rawTowerLimitCocone i U) n) k) _
    have hR : (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)).app k
        ((colimit.ι (rawTowerDiagram i U) n).app k ((rawTowerStep i (le_max_right n₁ n₂) U).app k a₂)) =
        ((rawTowerLimitCocone i U).ι.app n).app k ((rawTowerStep i (le_max_right n₁ n₂) U).app k a₂) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.ι_desc (rawTowerLimitCocone i U) n) k) _
    rw [hL, hR] at hxy
    apply Subtype.ext; funext u; apply Subtype.ext
    exact congrFun (congrArg Subtype.val hxy) u
  · intro f
    let n := k.unop.len
    let a : (rawTowerObj i n U).obj k :=
      ⟨fun u ↦ ⟨f.1 u, freeC2Space.mem_skeleton (f.1 u) (Nat.lt_succ_self n)⟩,
        fun g u ↦ Subtype.ext (f.2 g u)⟩
    refine ⟨(colimit.ι (rawTowerDiagram i U) n).app k a, ?_⟩
    have hdesc : (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)).app k
        ((colimit.ι (rawTowerDiagram i U) n).app k a) =
        ((rawTowerLimitCocone i U).ι.app n).app k a :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.ι_desc (rawTowerLimitCocone i U) n) k) a
    exact hdesc

/-- When `IsCoordFree i U`, `rawTowerLimitObj i U` is simplicially contractible. -/
private theorem geometric_rawTowerLimit_to_onePoint (i : ℕ) (U : FiniteSite)
    (hU : IsCoordFree i U) :
    simplicialGeometricWeakEquivalences
      ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (rawTowerLimitObj i U) :
        rawTowerLimitObj i U ⟶ onePointSpace.{0}.obj) := by
  let : MulAction ProfiniteC2 (finitePoints.obj U) :=
    finiteActionMulAction (finiteSiteEquiv.functor.obj U)
  have horb (u : finitePoints.obj U) :
      ∃ g : ProfiniteC2, g • Quotient.out (Quotient.mk (MulAction.orbitRel ProfiniteC2 (finitePoints.obj U)) u) = u := by
    have hrel : (MulAction.orbitRel ProfiniteC2 (finitePoints.obj U))
        u (Quotient.out (Quotient.mk (MulAction.orbitRel ProfiniteC2 (finitePoints.obj U)) u)) :=
      Quotient.exact (Quotient.out_eq _).symm
    obtain ⟨g, hg⟩ := hrel
    exact ⟨g, hg⟩
  let v₀ : finitePoints.obj U → C2 := fun u ↦ coordProj i (horb u).choose
  have hv₀_eq (g : ProfiniteC2) (u : finitePoints.obj U) : v₀ (g • u) = coordProj i g * v₀ u := by
    let q := Quotient.mk (MulAction.orbitRel ProfiniteC2 (finitePoints.obj U)) u
    have hq : Quotient.mk (MulAction.orbitRel ProfiniteC2 (finitePoints.obj U)) (g • u) = q :=
      Quotient.sound ⟨g, rfl⟩
    let r := Quotient.out q
    let g₁ := (horb (g • u)).choose
    have hg₁ : g₁ • r = g • u := by
      change g₁ • q.out = g • u
      rw [← hq]
      exact (horb (g • u)).choose_spec
    let g₂ := (horb u).choose
    have hg₂ : g₂ • r = u := (horb u).choose_spec
    have hfix : ((g * g₂)⁻¹ * g₁) • r = r := by
      rw [mul_smul, hg₁, inv_smul_eq_iff, mul_smul, hg₂]
    have hproj : coordProj i ((g * g₂)⁻¹ * g₁) = 1 := hU r _ hfix
    rw [map_mul, map_inv, map_mul] at hproj
    change coordProj i g₁ = coordProj i g * coordProj i g₂
    exact (inv_mul_eq_one.1 hproj).symm
  let p : rawTowerLimitObj i U ⟶ onePointSpace.{0}.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).from _
  let s : onePointSpace.{0}.obj ⟶ rawTowerLimitObj i U :=
    { app := fun k ↦ ↾fun _ ↦
        ⟨fun u ↦ (Codiscrete.equivFun (X := C2)).symm (fun _ ↦ v₀ u), fun g u ↦ by
          apply Codiscrete.equivFun.injective; funext j
          change v₀ (g • u) = coordProj i g * v₀ u
          exact hv₀_eq g u⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; funext u
        apply Codiscrete.equivFun.injective; funext j; rfl }
  have hsp : s ≫ p = 𝟙 onePointSpace.{0}.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
  let H : rawTowerLimitObj i U ⊗ Δ[1] ⟶ rawTowerLimitObj i U :=
    { app := fun k ↦ ↾fun z ↦
        ⟨fun u ↦ (Codiscrete.equivFun (X := C2)).symm fun j ↦
            if (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := k) z.2).toOrderHom j = 0
            then v₀ u
            else Codiscrete.equivFun (z.1.1 u) j,
          fun g u ↦ by
            apply Codiscrete.equivFun.injective; funext j
            change (if (SSet.stdSimplex.objEquiv z.2).toOrderHom j = 0
                then v₀ (g • u) else Codiscrete.equivFun (z.1.1 (g • u)) j) =
              coordProj i g * (if (SSet.stdSimplex.objEquiv z.2).toOrderHom j = 0
                then v₀ u else Codiscrete.equivFun (z.1.1 u) j)
            have h1 : Codiscrete.equivFun (z.1.1 (g • u)) j =
                coordProj i g * Codiscrete.equivFun (z.1.1 u) j :=
              congrFun (congrArg Codiscrete.equivFun (z.1.2 g u)) j
            rw [h1, hv₀_eq g u]
            split_ifs <;> rfl⟩
      naturality := fun {k l} α ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨f, θ⟩; apply Subtype.ext; funext u
        apply Codiscrete.equivFun.injective; funext j
        have hθ : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom j =
            (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom j) := by
          simp [SSet.stdSimplex.map_apply]
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom j = 0
            then v₀ u else Codiscrete.equivFun (f.1 u) (α.unop.toOrderHom j)) =
          (if (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom j) = 0
            then v₀ u else Codiscrete.equivFun (f.1 u) (α.unop.toOrderHom j))
        rw [hθ] }
  have hH₀ : SSet.ι₀ ≫ H = p ≫ s := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
    apply Subtype.ext; funext u; apply Codiscrete.equivFun.injective; funext j
    change (if (0 : Fin 2) = 0 then v₀ u else Codiscrete.equivFun (f.1 u) j) = v₀ u
    rfl
  have hH₁ : SSet.ι₁ ≫ H = 𝟙 (rawTowerLimitObj i U) := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
    apply Subtype.ext; funext u; apply Codiscrete.equivFun.injective; funext j
    change (if (1 : Fin 2) = 0 then v₀ u else Codiscrete.equivFun (f.1 u) j) =
      Codiscrete.equivFun (f.1 u) j
    rfl
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨s, ⟨simplicialHomotopyOfCylinder H hH₀ hH₁⟩,
    ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst onePointSpace.{0}.obj Δ[1])
      (by rw [SSet.ι₀_fst, hsp]) (by rw [SSet.ι₁_fst])⟩⟩

private def kanTowerConeObjFree (i : ℕ) (x1 : OrdinaryRightCone ℕ) (U : FiniteSite) : SSet.{0} :=
  match x1 with
  | .left n => kanReplacement.obj (rawTowerObj i n U)
  | .right _ => onePointSpace.{0}.obj

private def kanTowerConeObj (i : ℕ) (x : OrdinaryRightCone ℕ × FiniteSiteᵒᵖ) : SSet.{0} :=
  if IsCoordFree i x.2.unop then kanTowerConeObjFree i x.1 x.2.unop
  else presheaves.emptySpace.{0}.obj

private def kanTowerConeMapFree (i : ℕ) (x1 y1 : OrdinaryRightCone ℕ) (U V : FiniteSite)
    (f : x1 ⟶ y1) (φ : V ⟶ U) : kanTowerConeObjFree i x1 U ⟶ kanTowerConeObjFree i y1 V :=
  match x1, y1, f with
  | .left _, .left m, f =>
      kanReplacement.map (rawTowerStep i (leOfHom f.down) U ≫ rawTowerRestrict i m φ)
  | .left _, .right _, _ =>
      (Functor.isTerminalConst _ Types.isTerminalPUnit).from _
  | .right _, .left _, f => PEmpty.elim f
  | .right _, .right _, _ => 𝟙 onePointSpace.{0}.obj

private def kanTowerConeEmptyTo (X : SSet.{0}) : presheaves.emptySpace.{0}.obj ⟶ X where
  app _ := ↾fun e ↦ PEmpty.elim e
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro e; exact PEmpty.elim e

private def kanTowerConeMap (i : ℕ) {x y : OrdinaryRightCone ℕ × FiniteSiteᵒᵖ} (f : x ⟶ y) :
    kanTowerConeObj i x ⟶ kanTowerConeObj i y :=
  if hx : IsCoordFree i x.2.unop then
    have hy : IsCoordFree i y.2.unop := IsCoordFree.of_hom f.2.unop hx
    eqToHom (by unfold kanTowerConeObj; exact ite_eq_left hx) ≫
      kanTowerConeMapFree i x.1 y.1 x.2.unop y.2.unop f.1 f.2.unop ≫
      eqToHom (by unfold kanTowerConeObj; exact (ite_eq_left hy).symm)
  else
    eqToHom (by unfold kanTowerConeObj; exact ite_eq_right hx) ≫
      kanTowerConeEmptyTo (kanTowerConeObj i y)

/-- Strict Kan-valued diagram on `OrdinaryRightCone ℕ × FiniteSiteᵒᵖ` presenting the `ℕ`-tower
`kanTower i n` together with its colimit cocone `apexPresheaf i`. -/
private def kanTowerConeDiagram (i : ℕ) : OrdinaryRightCone ℕ × FiniteSiteᵒᵖ ⥤ SSet.{0} where
  obj := kanTowerConeObj i
  map := kanTowerConeMap i
  map_id x := by
    rcases x with ⟨x1, x2⟩
    unfold kanTowerConeMap
    dsimp only
    by_cases hx : IsCoordFree i x2.unop
    · rw [dite_eq_left hx]
      have hfree : kanTowerConeMapFree i x1 x1 x2.unop x2.unop (𝟙 x1) (𝟙 x2.unop) =
          𝟙 (kanTowerConeObjFree i x1 x2.unop) := by
        cases x1 with
        | left n =>
          dsimp only [kanTowerConeMapFree]
          have hstep : rawTowerStep i (le_refl n) x2.unop ≫ rawTowerRestrict i n (𝟙 x2.unop) =
              𝟙 (rawTowerObj i n x2.unop) := by
            apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
            apply Subtype.ext; funext u; apply Subtype.ext
            change (f.1 (finitePoints.map (𝟙 x2.unop) u)).1 = (f.1 u).1
            rw [finitePoints.map_id]; rfl
          rw [hstep, kanReplacement.map_id]; rfl
        | right _ => rfl
      change eqToHom _ ≫ kanTowerConeMapFree i x1 x1 x2.unop x2.unop (𝟙 x1) (𝟙 x2.unop) ≫ eqToHom _ = _
      rw [hfree, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rw [dite_eq_right hx]
      apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro e
      have : kanTowerConeObj i (x1, x2) = presheaves.emptySpace.{0}.obj := by
        unfold kanTowerConeObj; exact ite_eq_right hx
      exact PEmpty.elim (cast (congrArg (fun S : SSet.{0} ↦ S.obj k) this) e)
  map_comp {x y z} f g := by
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    rcases z with ⟨z1, z2⟩
    unfold kanTowerConeMap
    dsimp only
    by_cases hx : IsCoordFree i x2.unop
    · have hy : IsCoordFree i y2.unop := IsCoordFree.of_hom f.2.unop hx
      have hz : IsCoordFree i z2.unop := IsCoordFree.of_hom g.2.unop hy
      simp only [dite_eq_left hx, dite_eq_left hy]
      change eqToHom _ ≫ kanTowerConeMapFree i x1 z1 x2.unop z2.unop (f.1 ≫ g.1) (g.2.unop ≫ f.2.unop) ≫ eqToHom _ =
        (eqToHom _ ≫ kanTowerConeMapFree i x1 y1 x2.unop y2.unop f.1 f.2.unop ≫ eqToHom _) ≫
          (eqToHom _ ≫ kanTowerConeMapFree i y1 z1 y2.unop z2.unop g.1 g.2.unop ≫ eqToHom _)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hfree : kanTowerConeMapFree i x1 z1 x2.unop z2.unop (f.1 ≫ g.1) (g.2.unop ≫ f.2.unop) =
          kanTowerConeMapFree i x1 y1 x2.unop y2.unop f.1 f.2.unop ≫
            kanTowerConeMapFree i y1 z1 y2.unop z2.unop g.1 g.2.unop := by
        cases x1 with
        | left n =>
          cases y1 with
          | left m =>
            cases z1 with
            | left r =>
              dsimp only [kanTowerConeMapFree]
              rw [← kanReplacement.map_comp]
              congr 1
              apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro a
              apply Subtype.ext; funext w; apply Subtype.ext
              change (a.1 (finitePoints.map (g.2.unop ≫ f.2.unop) w)).1 =
                (a.1 (finitePoints.map f.2.unop (finitePoints.map g.2.unop w))).1
              rw [finitePoints.map_comp]; rfl
            | right _ =>
              exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
          | right _ =>
            cases z1 with
            | left _ => exact PEmpty.elim g.1
            | right _ => exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
        | right _ =>
          cases y1 with
          | left _ => exact PEmpty.elim f.1
          | right _ =>
            cases z1 with
            | left _ => exact PEmpty.elim g.1
            | right _ => exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
      rw [hfree, Category.assoc]
    · rw [dite_eq_right hx]
      apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro e
      have : kanTowerConeObj i (x1, x2) = presheaves.emptySpace.{0}.obj := by
        unfold kanTowerConeObj; exact ite_eq_right hx
      exact PEmpty.elim (cast (congrArg (fun S : SSet.{0} ↦ S.obj k) this) e)

private theorem kanTowerConeDiagram_kanComplex (i : ℕ)
    (x : OrdinaryRightCone ℕ × FiniteSiteᵒᵖ) :
    ((kanTowerConeDiagram i).obj x).KanComplex := by
  dsimp only [kanTowerConeDiagram, kanTowerConeObj]
  split_ifs
  · cases x.1 with
    | left n => exact kanComplex_kanReplacement _
    | right _ => exact onePointSpace.{0}.property
  · exact presheaves.emptySpace.{0}.property

/-- Helper: `UL.obj (A ⊗ B) ≅ UL.obj A ⊗ UL.obj B`. -/
private def uliftProdIso (A B : SSet.{0}) : UL.obj (A ⊗ B) ≅ UL.obj A ⊗ UL.obj B :=
  NatIso.ofComponents (fun _ ↦
    { hom := ↾fun z ↦ (ULift.up z.down.1, ULift.up z.down.2)
      inv := ↾fun z ↦ ULift.up (z.1.down, z.2.down)
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl

/-- The `ℕ`-indexed cocone `towerCocone i : simplicialRightCone TowerIndex ⟶ presheaves (nerve FiniteSite)`. -/
private def towerCocone (i : ℕ) :
    simplicialRightCone TowerIndex ⟶ presheaves (nerve FiniteSite) :=
  curry ((β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
    ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) ≫
    (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve FiniteSiteᵒᵖ)).inv ≫
    UL.map (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ) ≫
    strictKanDiagramNerve (kanTowerConeDiagram i) (kanTowerConeDiagram_kanComplex i))

/-- The `n`-th stage presheaf `kanTowerPresheaf i n` of the tower. -/
private abbrev kanTowerPresheaf (i n : ℕ) : (presheaves (nerve FiniteSite)) _⦋0⦌ :=
  (towerCocone i).app (op ⦋0⦌)
    ((simplicialRightConeDiagram.app TowerIndex).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)))

/-- The apex presheaf `apexPresheaf i` of `towerCocone i`. -/
private abbrev apexPresheaf (i : ℕ) : (presheaves (nerve FiniteSite)) _⦋0⦌ :=
  colimitConeApex (towerCocone i)

/-- Embedding `OrdinaryRightCone ℕ ⥤ OrdinaryRightCone ℕ × FiniteSiteᵒᵖ` at a fixed site object `U`. -/
private def coneAtObject (U : FiniteSite) :
    OrdinaryRightCone ℕ ⥤ OrdinaryRightCone ℕ × FiniteSiteᵒᵖ where
  obj x := (x, op U)
  map f := (f, 𝟙 (op U))

/-- The `ℕ`-diagram in `SSet.{0}` obtained by evaluating `kanTowerConeDiagram i` at `U`. -/
private abbrev kanTowerAt (i : ℕ) (U : FiniteSite) : ℕ ⥤ SSet.{0} :=
  OrdinaryRightCone.incl ℕ ⋙ coneAtObject U ⋙ kanTowerConeDiagram i

/-- The `ℕ`-cocone in `SSet.{0}` obtained by evaluating `kanTowerConeDiagram i` at `U`. -/
private def kanTowerCoconeAt (i : ℕ) (U : FiniteSite) : Cocone (kanTowerAt i U) where
  pt := (kanTowerConeDiagram i).obj (OrdinaryRightCone.apex ℕ, op U)
  ι :=
    { app := fun n ↦ (kanTowerConeDiagram i).map
        ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
          (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U))
      naturality := fun {n m} h ↦ by
        change (kanTowerConeDiagram i).map
            (((OrdinaryRightCone.incl ℕ).map h, 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (Join.left m, op U)) ≫
          (kanTowerConeDiagram i).map
            ((Join.edge m (ULift.up 0), 𝟙 (op U)) :
              (Join.left m, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) =
          (kanTowerConeDiagram i).map
            ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) ≫ 𝟙 _
        rw [Category.comp_id, ← (kanTowerConeDiagram i).map_comp]
        congr 1
        exact Prod.ext (Subsingleton.elim _ _) (Category.comp_id _) }

private theorem coconeExtendToRightCone_kanTowerCoconeAt (i : ℕ) (U : FiniteSite) :
    coconeExtendToRightCone (kanTowerCoconeAt i U) = coneAtObject U ⋙ kanTowerConeDiagram i := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x with
    | left n => rfl
    | right a =>
      obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
      rfl
  · cases x with
    | left n =>
      cases y with
      | left m =>
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      | right a =>
        obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change (kanTowerConeDiagram i).map
            ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) =
          (kanTowerConeDiagram i).map
            ((f, 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U))
        congr 1
    | right a =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right b =>
        obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
        obtain rfl : b = ULift.up 0 := Subsingleton.elim _ _
        have hf : f = 𝟙 (OrdinaryRightCone.apex ℕ) := by
          rcases f with ⟨f'⟩
          congr 1
        subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change 𝟙 ((kanTowerConeDiagram i).obj (OrdinaryRightCone.apex ℕ, op U)) =
          (kanTowerConeDiagram i).map (𝟙 (OrdinaryRightCone.apex ℕ, op U))
        exact ((kanTowerConeDiagram i).map_id _).symm

/-- Pointwise evaluation of `towerCocone i` at `U : FiniteSite` is literally `strictKanCoconeNerve`
of `kanTowerCoconeAt i U`. -/
private theorem towerCocone_evalAtVertex (i : ℕ) (U : FiniteSite) :
    towerCocone i ≫ evalAtVertex (ULift.up (opObjEquiv.symm (nerveEquiv.symm U))) spaces.{0} =
      strictKanCoconeNerve (kanTowerCoconeAt i U)
        (fun n ↦ kanTowerConeDiagram_kanComplex i ((coneAtObject U).obj ((OrdinaryRightCone.incl ℕ).obj n)))
        (kanTowerConeDiagram_kanComplex i (OrdinaryRightCone.apex ℕ, op U)) := by
  let u : (UL.obj (nerve FiniteSite).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (nerveEquiv.symm U))
  rw [towerCocone, comp_evalAtVertex, uncurry_curry]
  change CartesianMonoidalCategory.lift (SSet.const u) (𝟙 _) ≫
      (β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
      ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) ≫
      (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve FiniteSiteᵒᵖ)).inv ≫
      UL.map (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ) ≫
      strictKanDiagramNerve (kanTowerConeDiagram i) (kanTowerConeDiagram_kanComplex i) =
    (liftedOrdinaryRightConeIso ℕ).inv ≫
      strictKanDiagramNerve (coconeExtendToRightCone (kanTowerCoconeAt i U)) _
  have huInv : (UL.map (nerveOpIso FiniteSite).inv).app (op ⦋0⦌) u =
      ULift.up (ComposableArrows.mk₀ (op U) : (nerve FiniteSiteᵒᵖ) _⦋0⦌) := by
    apply ULift.ext
    change (nerveOpIso FiniteSite).inv.app (op ⦋0⦌) (opObjEquiv.symm (ComposableArrows.mk₀ U)) =
      ComposableArrows.mk₀ (op U)
    rw [nerveOpIso_inv_app]
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j; rfl
    · omega
  have h1 :
      CartesianMonoidalCategory.lift (SSet.const u) (𝟙 (simplicialRightCone TowerIndex)) ≫
        (β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
        ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) =
      (liftedOrdinaryRightConeIso ℕ).inv ≫
        CartesianMonoidalCategory.lift (𝟙 (UL.obj (nerve (OrdinaryRightCone ℕ))))
          (SSet.const (ULift.up (ComposableArrows.mk₀ (op U) : (nerve FiniteSiteᵒᵖ) _⦋0⦌))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [CartesianMonoidalCategory.lift_fst]
    · simp [CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.const_comp, huInv]
  have h2 :
      CartesianMonoidalCategory.lift (𝟙 (UL.obj (nerve (OrdinaryRightCone ℕ))))
          (SSet.const (ULift.up (ComposableArrows.mk₀ (op U) : (nerve FiniteSiteᵒᵖ) _⦋0⦌))) ≫
        (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve FiniteSiteᵒᵖ)).inv ≫
        UL.map (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ) =
      UL.map (nerveMap (coneAtObject U)) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    change (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ).app d _ = _
    rw [nerveProdComparison_app]
    refine ComposableArrows.ext (fun j ↦ rfl) (fun j hj ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Prod.ext <;> rfl
  have hfun :
      CartesianMonoidalCategory.lift (SSet.const u) (𝟙 (simplicialRightCone TowerIndex)) ≫
        (β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
        ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) ≫
        (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve FiniteSiteᵒᵖ)).inv ≫
        UL.map (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ) =
      (liftedOrdinaryRightConeIso ℕ).inv ≫ UL.map (nerveMap (coneAtObject U)) := by
    have h1' := reassoc_of% h1
    rw [h1', h2]
  have hfun' := reassoc_of% hfun
  rw [hfun', strictKanDiagramNerve_restrict]
  have hExt := coconeExtendToRightCone_kanTowerCoconeAt i U
  congr 1
  exact strictKanDiagramNerve_congr hExt.symm _ _
where
  strictKanDiagramNerve_congr {C : Type 0} [SmallCategory C] {F G : C ⥤ SSet.{0}} (h : F = G)
      (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) :
      strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
    subst h; rfl

private theorem liftedOrdinaryRightConeIso_hom_apex (C : Type 0) [SmallCategory C] :
    (liftedOrdinaryRightConeIso C).hom.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) =
      simplicialRightConeVertex ((SSet.uliftFunctor.{1, 0}).obj (nerve C)) := by
  let e := liftedOrdinaryRightConeIso C
  rcases simplicialJoin_vertex_mem_range _ _
    (e.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)))) with
    ⟨x, hx⟩ | ⟨y, hy⟩
  · exfalso
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftedOrdinaryRightConeIso_base C) (op ⦋0⦌)) x
    have h₂ := congrArg (e.inv.app (op ⦋0⦌)) (h₁.trans hx)
    have h₃ := (e.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
      (h₂.trans (e.hom_inv_id_app_apply (op ⦋0⦌) _))
    have h₄ := congrArg (fun z : ULift.{1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h₃
    cases h₄
  · rw [← hy]
    refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem colimitConeApex_strictKanCoconeNerve_local {C : Type 0} [SmallCategory C]
    {F : C ⥤ SSet.{0}} (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    colimitConeApex (strictKanCoconeNerve c hF hc) =
      spaces.ofKan (⟨c.pt, hc⟩ : KanCat.{0}) := by
  let e := liftedOrdinaryRightConeIso C
  have hApex : e.inv.app (op ⦋0⦌) (simplicialRightConeVertex _) =
      ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)) := by
    rw [← liftedOrdinaryRightConeIso_hom_apex C]
    exact e.hom_inv_id_app_apply (op ⦋0⦌) _
  rw [colimitConeApex_eq_app_coneApex]
  unfold strictKanCoconeNerve
  simp only [NatTrans.comp_app, types_comp_apply]
  have hvc : FunctorFilteredColimits.coneApex ((SSet.uliftFunctor.{1, 0}).obj (nerve C)) =
      simplicialRightConeVertex ((SSet.uliftFunctor.{1, 0}).obj (nerve C)) :=
    congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [hvc, hApex]
  exact strictKanDiagramNerve_vertex (coconeExtendToRightCone c)
    (coconeExtendToRightCone_kanComplex c hF hc) (OrdinaryRightCone.apex C)

/-- At every `U : FiniteSite`, `colim_n kanTowerAt i U ⟶ apex` is a geometric weak equivalence. -/
private theorem geometric_colimitDesc_kanTowerCoconeAt (i : ℕ) (U : FiniteSite) :
    simplicialGeometricWeakEquivalences
      (colimit.desc (kanTowerAt i U) (kanTowerCoconeAt i U)) := by
  by_cases hU : IsCoordFree i U
  · have hEq : kanTowerAt i U = rawTowerDiagram i U ⋙ kanReplacement := by
      have hobj (k : ℕ) : (kanTowerAt i U).obj k = kanReplacement.obj (rawTowerObj i k U) := by
        change (if IsCoordFree i U then kanReplacement.obj (rawTowerObj i k U)
          else presheaves.emptySpace.{0}.obj) = kanReplacement.obj (rawTowerObj i k U)
        rw [ite_eq_left hU]
      refine CategoryTheory.Functor.ext hobj (fun n m h ↦ ?_)
      change kanTowerConeMap i
          (((OrdinaryRightCone.incl ℕ).map h, 𝟙 (op U)) :
            (Join.left n, op U) ⟶ (Join.left m, op U)) =
        eqToHom (hobj n) ≫ kanReplacement.map ((rawTowerDiagram i U).map h) ≫ eqToHom (hobj m).symm
      unfold kanTowerConeMap
      simp only [dite_eq_left hU, kanTowerConeMapFree]
      congr 1; congr 1; congr 1
      apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
      apply Subtype.ext; funext u; apply Subtype.ext
      change (f.1 (finitePoints.map (𝟙 U) u)).1 = (f.1 u).1
      rw [finitePoints.map_id]; rfl
    let η : rawTowerDiagram i U ⟶ rawTowerDiagram i U ⋙ kanReplacement :=
      { app := fun n ↦ kanReplacementUnit.app (rawTowerObj i n U)
        naturality := fun {_ _} h ↦ kanReplacementUnit.naturality ((rawTowerDiagram i U).map h) }
    have hη_colim : simplicialGeometricWeakEquivalences (colimMap η) :=
      simplicialGeometricWeakEquivalences_colimMap_of_isFiltered η fun n ↦
        simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit _)
    have hIsoRaw : IsIso (colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U)) :=
      isIso_colimDesc_rawTower i U
    have hLimOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (rawTowerLimitObj i U) :
          rawTowerLimitObj i U ⟶ onePointSpace.{0}.obj) :=
      geometric_rawTowerLimit_to_onePoint i U hU
    have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    have : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    have hRawToOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (rawTowerDiagram i U)) :
          colimit (rawTowerDiagram i U) ⟶ onePointSpace.{0}.obj) := by
      have hfac : ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (rawTowerDiagram i U)) :
            colimit (rawTowerDiagram i U) ⟶ onePointSpace.{0}.obj) =
          colimit.desc (rawTowerDiagram i U) (rawTowerLimitCocone i U) ≫
            (Functor.isTerminalConst _ Types.isTerminalPUnit).from (rawTowerLimitObj i U) :=
        (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
      rw [hfac]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hLimOne
    have hKanToOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
            (colimit (rawTowerDiagram i U ⋙ kanReplacement)) :
          colimit (rawTowerDiagram i U ⋙ kanReplacement) ⟶ onePointSpace.{0}.obj) := by
      apply simplicialGeometricWeakEquivalences.of_precomp (colimMap η) _ hη_colim
      have hfac : colimMap η ≫
          ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
            (colimit (rawTowerDiagram i U ⋙ kanReplacement)) :
              colimit (rawTowerDiagram i U ⋙ kanReplacement) ⟶ onePointSpace.{0}.obj) =
          (Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (rawTowerDiagram i U)) :=
        (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
      rw [hfac]
      exact hRawToOne
    let eIso : colimit (kanTowerAt i U) ≅ colimit (rawTowerDiagram i U ⋙ kanReplacement) :=
      HasColimit.isoOfNatIso (eqToIso hEq)
    let ePt : (kanTowerCoconeAt i U).pt ≅ onePointSpace.{0}.obj :=
      eqToIso (by change (if IsCoordFree i U then onePointSpace.{0}.obj else _) = _; rw [ite_eq_left hU])
    have hsq : colimit.desc (kanTowerAt i U) (kanTowerCoconeAt i U) ≫ ePt.hom =
        eIso.hom ≫ (Functor.isTerminalConst _ Types.isTerminalPUnit).from _ :=
      (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
    have hcomp : simplicialGeometricWeakEquivalences
        (colimit.desc (kanTowerAt i U) (kanTowerCoconeAt i U) ≫ ePt.hom) := by
      rw [hsq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hKanToOne
    exact simplicialGeometricWeakEquivalences.of_postcomp _ ePt.hom
      (simplicialGeometricWeakEquivalences.of_isIso _) hcomp
  · have hEmpty : ∀ k : SimplexCategoryᵒᵖ, IsEmpty ((kanTowerCoconeAt i U).pt.obj k) := fun k ↦ by
      have heq : (kanTowerCoconeAt i U).pt = presheaves.emptySpace.{0}.obj := by
        change (if IsCoordFree i U then _ else presheaves.emptySpace.{0}.obj) = _
        rw [ite_eq_right hU]
      rw [heq]; exact inferInstanceAs (IsEmpty PEmpty)
    have hEmptyCol : ∀ k : SimplexCategoryᵒᵖ, IsEmpty ((colimit (kanTowerAt i U)).obj k) := fun k ↦
      ⟨fun x ↦ (hEmpty k).false ((colimit.desc (kanTowerAt i U) (kanTowerCoconeAt i U)).app k x)⟩
    have : IsIso (colimit.desc (kanTowerAt i U) (kanTowerCoconeAt i U)) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun k ↦ (isIso_iff_bijective _).2
        ⟨fun x ↦ ((hEmptyCol k).false x).elim, fun y ↦ ((hEmpty k).false y).elim⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- `towerCocone i` is a colimit cone in `presheaves (nerve FiniteSite)`. -/
private theorem isColimitDiagram_towerCocone (i : ℕ) :
    IsColimitDiagram (towerCocone i) := by
  refine (isColimitDiagram_functorSpaces_iff (towerCocone i)).2 fun v ↦ ?_
  let U : FiniteSite := nerveEquiv (opObjEquiv v.down)
  have hv : v = ULift.up (opObjEquiv.symm (nerveEquiv.symm U)) := by
    apply ULift.ext
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hv, towerCocone_evalAtVertex i U]
  exact isColimitDiagram_strictKanCoconeNerve_of_geometric (kanTowerCoconeAt i U) _ _
    (geometric_colimitDesc_kanTowerCoconeAt i U)

/-! #### Sheafification and finality of `L(apexPresheaf i)` -/

/-- A chosen sheafification left adjoint `L : presheaves (nerve FiniteSite) ⟶ profiniteSheaves`. -/
private def sheafificationFunctor : presheaves (nerve FiniteSite) ⟶ profiniteSheaves :=
  (isGeometricPushforward_sheavesOnSite_ι infinityTopology).choose

private theorem isQuasicategoryLeftAdjoint_sheafification :
    IsQuasicategoryLeftAdjoint sheafificationFunctor (SiteSheaves.sheavesOnSite infinityTopology).ι :=
  (isGeometricPushforward_sheavesOnSite_ι infinityTopology).choose_spec.1

private theorem isLeftExact_sheafification : IsLeftExact sheafificationFunctor :=
  (isGeometricPushforward_sheavesOnSite_ι infinityTopology).choose_spec.2

private instance : (profiniteSheaves : SSet.{1}).Quasicategory :=
  isInfinityTopos_profiniteSheaves.connectivityAmbient.quasicategory

private theorem kanValue_apexPresheaf (i : ℕ) (U : FiniteSite) :
    (presheaves.kanValue (apexPresheaf i) (nerveEquiv.symm U)).obj =
      (kanTowerCoconeAt i U).pt := by
  let u : (UL.obj (nerve FiniteSite).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (nerveEquiv.symm U))
  have hev : (presheaves.vertexEquiv _ (apexPresheaf i)).app (op ⦋0⦌) u =
      colimitConeApex (towerCocone i ≫ evalAtVertex u spaces.{0}) := by
    have h1 : (presheaves.vertexEquiv _ (apexPresheaf i)).app (op ⦋0⦌) u =
        (evalAtVertex u spaces.{0}).app (op ⦋0⦌) (apexPresheaf i) := by
      have hu := (evalAtVertex_app_functionSpaceVertexEquiv
        (presheaves.vertexEquiv (nerve FiniteSite) (apexPresheaf i)) u).symm
      rw [show (SSet.functionSpaceVertexEquiv (UL.obj (nerve FiniteSite).op) spaces.{0}
          (presheaves.vertexEquiv (nerve FiniteSite) (apexPresheaf i))) = apexPresheaf i from
        Equiv.apply_symm_apply _ _] at hu
      exact hu
    rw [h1]
    change (evalAtVertex u spaces.{0}).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInr TowerIndex (Δ[0] : SSet.{1}) ≫ towerCocone i)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    rfl
  change (spaces.vertexEquiv ((presheaves.vertexEquiv _ (apexPresheaf i)).app (op ⦋0⦌) u)).obj = _
  rw [hev, towerCocone_evalAtVertex i U, colimitConeApex_strictKanCoconeNerve_local]
  exact congrArg (fun K : KanCat.{0} ↦ K.obj) (spaces.vertexEquiv_ofKan _)

/-- The apex presheaf `apexPresheaf i` is `(-1)`-truncated with support sieve `coordFreeSieve i`. -/
private theorem isTruncatedObject_apexPresheaf (i : ℕ) :
    IsTruncatedObject (-1) (apexPresheaf i) := by
  apply presheaves.isTruncatedObject_of_subterminalValues
  intro c
  let U : FiniteSite := nerveEquiv c
  have hc : c = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv c).symm
  rw [hc, kanValue_apexPresheaf i U]
  by_cases hU : IsCoordFree i U
  · have hpt : (kanTowerCoconeAt i U).pt = onePointSpace.{0}.obj := by
      change (if IsCoordFree i U then onePointSpace.{0}.obj else _) = _; rw [ite_eq_left hU]
    rw [hpt]
    exact (isTruncatedObject_spaces_iff (-1) _).1
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{0}).mono (by decide))
  · have hpt : (kanTowerCoconeAt i U).pt = presheaves.emptySpace.{0}.obj := by
      change (if IsCoordFree i U then _ else presheaves.emptySpace.{0}.obj) = _; rw [ite_eq_right hU]
    rw [hpt]
    let : IsEmpty (presheaves.emptySpace.{0}.obj _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
    exact isHomotopyTruncated_of_isEmpty (by decide)

private theorem supportSieve_apexPresheaf (i : ℕ) :
    presheaves.supportSieve (apexPresheaf i) = coordFreeSieve i := by
  apply InfinitySieve.ext; intro c
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  let U : FiniteSite := nerveEquiv x
  have hx : x = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv x).symm
  rw [hx]
  change Nonempty ((presheaves.kanValue (apexPresheaf i) (nerveEquiv.symm U)).obj _⦋0⦌) ↔
    IsCoordFree i U
  rw [kanValue_apexPresheaf i U]
  by_cases hU : IsCoordFree i U
  · have hpt : (kanTowerCoconeAt i U).pt = onePointSpace.{0}.obj := by
      change (if IsCoordFree i U then onePointSpace.{0}.obj else _) = _; rw [ite_eq_left hU]
    rw [hpt]
    exact ⟨fun _ ↦ hU, fun _ ↦ ⟨PUnit.unit⟩⟩
  · have hpt : (kanTowerCoconeAt i U).pt = presheaves.emptySpace.{0}.obj := by
      change (if IsCoordFree i U then _ else presheaves.emptySpace.{0}.obj) = _; rw [ite_eq_right hU]
    rw [hpt]
    exact ⟨fun ⟨e⟩ ↦ PEmpty.elim e, fun h ↦ (hU h).elim⟩

/-- The constant one-point presheaf is final in `presheaves (nerve FiniteSite)`. -/
private abbrev terminalPresheaf : (presheaves (nerve FiniteSite)) _⦋0⦌ :=
  presheaves.ofSieve (⊤ : InfinitySieve (nerve FiniteSite))

private theorem isFinal_terminalPresheaf :
    IsFinal (presheaves (nerve FiniteSite)) terminalPresheaf := by
  have hpoint : ∀ v : (UL.obj (nerve FiniteSite).op) _⦋0⦌,
      IsFinal spaces.{0} ((evalAtVertex v spaces.{0}).app (op ⦋0⦌) terminalPresheaf) := by
    intro v
    let x : (nerve FiniteSite) _⦋0⦌ := opObjEquiv v.down
    have hv : v = ULift.up (opObjEquiv.symm x) := ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hv]
    have hev : (evalAtVertex (ULift.up (opObjEquiv.symm x)) spaces.{0}).app (op ⦋0⦌) terminalPresheaf =
        spaces.ofKan (presheaves.kanValue terminalPresheaf x) :=
      (spaces.ofKan_vertexEquiv _).symm
    rw [hev, presheaves.kanValue_ofSieve]
    have htop : (⊤ : InfinitySieve (nerve FiniteSite)).obj (HomotopyCategory.mk x) := trivial
    rw [ite_eq_left htop]
    exact isFinal_onePointSpace.{0}
  exact SliceClassification.isFinal_functor_of_pointwise hpoint

/-- `terminalPresheaf` is a sheaf (every final presheaf is local for all maps). -/
private theorem mem_profiniteSheaves_terminalPresheaf :
    terminalPresheaf ∈ (SiteSheaves.sheavesOnSite infinityTopology).obj (op ⦋0⦌) :=
  (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf infinityTopology terminalPresheaf).2
    (GrothendieckSiteSheaves.isSheaf_ofSieve_top infinityTopology)

/-- The terminal sheaf in `profiniteSheaves`. -/
private abbrev terminalSheaf : profiniteSheaves _⦋0⦌ :=
  ⟨terminalPresheaf, mem_profiniteSheaves_terminalPresheaf⟩

private theorem isFinal_terminalSheaf : IsFinal profiniteSheaves terminalSheaf :=
  isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) isFinal_terminalPresheaf

/-- The Yoneda vertex of `terminalFiniteSite` is final in `presheaves (nerve FiniteSite)`. -/
private theorem isFinal_printedYonedaVertex_terminal :
    IsFinal (presheaves (nerve FiniteSite)) (printedYonedaVertex terminalSiteVertex) :=
  isFinal_printedYonedaVertex
    ((isFinal_nerve_iff_nonempty_isTerminal terminalFiniteSite).2 ⟨isTerminal_terminalFiniteSite⟩)

/-- Any sheaf `S` satisfies `L(ι(S)) ≅ S` in `profiniteSheaves.HomotopyCategory`. -/
private theorem nonempty_iso_sheafification_val (S : profiniteSheaves _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (sheafificationFunctor.app (op ⦋0⦌) S.val) ≅
      HomotopyCategory.mk S) := by
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction isQuasicategoryLeftAdjoint_sheafification
  have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite infinityTopology).ι).Full :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some.full
  have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite infinityTopology).ι).Faithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some.faithful
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  exact ⟨asIso (adj.counit.app (HomotopyCategory.mk S))⟩

/-- The sheafification of any final presheaf is final in `profiniteSheaves`. -/
private theorem isFinal_sheafification_of_isFinal {x : (presheaves (nerve FiniteSite)) _⦋0⦌}
    (hx : IsFinal (presheaves (nerve FiniteSite)) x) :
    IsFinal profiniteSheaves (sheafificationFunctor.app (op ⦋0⦌) x) := by
  obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨h2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_terminalPresheaf).isTerminal_homotopyCategory
  have hIsoX : HomotopyCategory.mk x ≅ HomotopyCategory.mk terminalPresheaf :=
    h1.uniqueUpToIso h2
  have hIsoLX : HomotopyCategory.mk (sheafificationFunctor.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (sheafificationFunctor.app (op ⦋0⦌) terminalPresheaf) :=
    (mapHomotopyCategory sheafificationFunctor).mapIso hIsoX
  obtain ⟨hIsoT⟩ := nonempty_iso_sheafification_val terminalSheaf
  exact isFinal_of_nonempty_iso isFinal_terminalSheaf ⟨(hIsoLX ≪≫ hIsoT).symm⟩

private theorem isMonomorphism_iff_of_edge_eq_local {X : SSet.{1}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (f : X.Edge a b) (g : X.Edge a' b') (h : f.edge = g.edge) :
    IsMonomorphism f ↔ IsMonomorphism g := by
  obtain rfl : a = a' := by rw [← f.src_eq, h, g.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, h, g.tgt_eq]
  rw [Edge.ext h]

private theorem isIso_homMk_edgeOfMap_of_mem_invertedArrows {C D : SSet.{1}} [D.Quasicategory]
    {L : C ⟶ D} {w : (Δ[1] : SSet.{1}) ⟶ C} (hw : w ∈ invertedArrows L) :
    IsIso (HomotopyCategory.homMk (edgeOfMap (w ≫ L))) :=
  isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (w ≫ L))) (edgeOfMap (w ≫ L)) rfl
    ((isIso_homMk_iff_nonempty_invStruct _).2 hw)

set_option maxHeartbeats 400000 in
/-- The sheafification of `apexPresheaf i` is final in `profiniteSheaves`. -/
private theorem isFinal_sheafification_apex (i : ℕ) :
    IsFinal profiniteSheaves (sheafificationFunctor.app (op ⦋0⦌) (apexPresheaf i)) := by
  let c₀ : (nerve FiniteSite) _⦋0⦌ := terminalSiteVertex
  let w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite) :=
    monoOfSieve (coordFreeTerminalSieve i)
  have hmW : IsMonomorphism (edgeOfMap w) :=
    (isMonomorphism_iff_of_edge_eq_local (Edge.mk' (SSet.yonedaEquiv w)) (edgeOfMap w) rfl).1
      (isMonomorphism_monoOfSieve (coordFreeTerminalSieve i))
  have hEqSite : siteSheaves infinityTopology = SiteSheaves.sheavesOnSite infinityTopology :=
    siteSheaves_eq_sheavesOnSite infinityTopology
  have hLw : IsIso (HomotopyCategory.homMk (edgeOfMap (w ≫ sheafificationFunctor))) := by
    let L' : presheaves (nerve FiniteSite) ⟶ (siteSheaves infinityTopology : SSet.{1}) :=
      sheafificationFunctor ≫
        eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) hEqSite.symm)
    have hL' : IsQuasicategoryLeftAdjoint L' (siteSheaves infinityTopology).ι := by
      have : ∀ (S₁ S₂ : (presheaves (nerve FiniteSite)).Subcomplex) (h : S₁ = S₂)
          (L : presheaves (nerve FiniteSite) ⟶ (S₂ : SSet.{1})) (hL : IsQuasicategoryLeftAdjoint L S₂.ι),
          IsQuasicategoryLeftAdjoint
            (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) h.symm))
            S₁.ι := by
        rintro S _ rfl L hL; simpa using hL
      exact this _ _ hEqSite sheafificationFunctor isQuasicategoryLeftAdjoint_sheafification
    have hmem : w ∈ invertedArrows L' :=
      (mem_invertedArrows_iff_mem_sieves infinityTopology hL' hmW
        (correspondsToSieve_monoOfSieve (coordFreeTerminalSieve i))).2
        (coordFreeTerminalSieve_mem_infinityTopology i)
    have hEqW : ∀ (S₁ S₂ : (presheaves (nerve FiniteSite)).Subcomplex) (h : S₁ = S₂)
        (L : presheaves (nerve FiniteSite) ⟶ (S₂ : SSet.{1})),
        w ∈ invertedArrows
            (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) h.symm)) →
          w ∈ invertedArrows L := by
      rintro S _ rfl L h; simpa using h
    exact isIso_homMk_edgeOfMap_of_mem_invertedArrows (hEqW _ _ hEqSite sheafificationFunctor hmem)
  -- `edgeVertex w 0` is `(-1)`-truncated with support sieve `coordFreeSieve i`.
  have hcorr := correspondsToSieve_monoOfSieve (coordFreeTerminalSieve i)
  have hyFinal : IsFinal (presheaves (nerve FiniteSite)) (printedYonedaVertex c₀) :=
    isFinal_printedYonedaVertex_terminal
  have hSubW : IsTruncatedObject (-1) (edgeVertex w 0) := by
    have hyT : IsTruncatedObject (-1) (edgeVertex w 1) := by
      rw [hcorr.1]
      exact ((isTruncatedObject_neg_two_iff_isFinal _).2 hyFinal).mono (by decide)
    exact (isTruncatedObject_source_iff_isTruncatedMorphism hyT (edgeOfMap w)).2 hmW
  have hSuppW : presheaves.supportSieve (edgeVertex w 0) = coordFreeSieve i := by
    apply InfinitySieve.ext; intro c
    obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change Nonempty ((presheaves.kanValue (edgeVertex w 0) d).obj _⦋0⦌) ↔
      IsCoordFree i (nerveEquiv d)
    constructor
    · intro hd
      obtain ⟨v, hv0, hvR⟩ := hcorr.exists_of_nonempty_kanValue d hd
      rw [coordFreeTerminalSieve_obj] at hvR
      rwa [← hv0]
    · intro hfree
      let U : FiniteSite := nerveEquiv d
      have hd : d = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv d).symm
      let φ : U ⟶ terminalFiniteSite := isTerminal_terminalFiniteSite.from U
      let fEdge : (Δ[1] : SSet.{0}) ⟶ nerve FiniteSite :=
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ)
      have hf1 : edgeVertex fEdge 1 = c₀ := rfl
      have hf0 : edgeVertex fEdge 0 = d := hd.symm
      obtain ⟨v, hv⟩ := exists_overVertexEdge_eq_terminal c₀ fEdge hf1
      have hvR : (coordFreeTerminalSieve i).obj (HomotopyCategory.mk v) := by
        rw [coordFreeTerminalSieve_obj, hv, hf0]
        exact hfree
      have hne := hcorr.nonempty_kanValue hvR
      rwa [hv, hf0] at hne
  have hSrcIso : Nonempty (HomotopyCategory.mk (apexPresheaf i) ≅ HomotopyCategory.mk (edgeVertex w 0)) := by
    have hq : presheaves.subterminalPresheafClass (apexPresheaf i) (isTruncatedObject_apexPresheaf i) =
        presheaves.subterminalPresheafClass (edgeVertex w 0) hSubW := by
      apply (presheaves.subterminalPresheafClassesEquivSieve (nerve FiniteSite)).injective
      rw [presheaves.subterminalPresheafClassesEquivSieve_apply,
        presheaves.subterminalPresheafClassesEquivSieve_apply,
        supportSieve_apexPresheaf i, hSuppW]
    exact Quotient.exact hq
  obtain ⟨eSrc⟩ := hSrcIso
  have hIsoLw : IsIso (HomotopyCategory.homMk (edgeOfMap (w ≫ sheafificationFunctor))) := hLw
  have hTgtEq : edgeVertex (w ≫ sheafificationFunctor) 1 =
      sheafificationFunctor.app (op ⦋0⦌) (printedYonedaVertex c₀) := by
    rw [← hcorr.1]; rfl
  have hSrcEq : edgeVertex (w ≫ sheafificationFunctor) 0 =
      sheafificationFunctor.app (op ⦋0⦌) (edgeVertex w 0) := rfl
  have hIsoChain : HomotopyCategory.mk (sheafificationFunctor.app (op ⦋0⦌) (apexPresheaf i)) ≅
      HomotopyCategory.mk (sheafificationFunctor.app (op ⦋0⦌) (printedYonedaVertex c₀)) :=
    (mapHomotopyCategory sheafificationFunctor).mapIso eSrc ≪≫
      eqToIso (congrArg HomotopyCategory.mk hSrcEq.symm) ≪≫
      asIso (HomotopyCategory.homMk (edgeOfMap (w ≫ sheafificationFunctor))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgtEq)
  exact isFinal_of_nonempty_iso (isFinal_sheafification_of_isFinal hyFinal) ⟨hIsoChain.symm⟩
where
  exists_overVertexEdge_eq_terminal (c : (nerve FiniteSite) _⦋0⦌)
      (f : (Δ[1] : SSet.{0}) ⟶ nerve FiniteSite) (hf : edgeVertex f 1 = c) :
      ∃ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{0}) ⟶ nerve FiniteSite)) _⦋0⦌,
        overVertexEdge c v = f := by
    refine ⟨(simplicialOvercategoryVertexEquiv (SSet.const c)).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ f, ?_⟩, ?_⟩
    · have h : simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (0 : Fin 2) := by
        rw [simplicialJoinStdIso_inr 0 0]
        change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        congr 1; ext j; fin_cases j; rfl
      rw [← Category.assoc, h, edgeVertex_δ_zero, hf]
    · rw [overVertexEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

/-! #### Coherent coordinate restriction `S_i : P(C_G) ⟶ Fun(BC₂, 𝒮)` -/

/-- The functor `Φ_i : SingleObj C2 × ℕ ⥤ FiniteSiteᵒᵖ` sending `(*, k)` to `op (levelOrbit (k + i + 1))`,
with `q : C2` acting by `levelTranslate (k + i + 1) (coordIncl i q)` and `k ≤ l` by `levelProj`. -/
private def coordIndexFunctor (i : ℕ) : SingleObj C2 × ℕ ⥤ FiniteSiteᵒᵖ where
  obj p := op (levelOrbit (p.2 + (i + 1)))
  map {p₁ p₂} f :=
    (levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
      levelTranslate (p₁.2 + (i + 1)) (coordIncl i f.1)).op
  map_id p := by
    change (levelProj (le_refl _) ≫ levelTranslate _ (coordIncl i 1)).op = 𝟙 _
    have h1 : levelProj (le_refl (p.2 + (i + 1))) = 𝟙 (levelOrbit (p.2 + (i + 1))) := by
      have h : levelProjAction (le_refl (p.2 + (i + 1))) = 𝟙 _ := by
        apply InducedCategory.hom_ext; apply Action.Hom.ext; ext x; rfl
      dsimp only [levelProj, levelOrbit]; rw [h, finiteSiteEquiv.inverse.map_id]
    rw [h1, Category.id_comp, map_one, levelTranslate_one, op_id]
  map_comp {p₁ p₂ p₃} f g := by
    let a : C2 := f.1
    let b : C2 := g.1
    change (levelProj _ ≫ levelTranslate (p₁.2 + (i + 1)) (coordIncl i (b * a))).op =
      (levelProj _ ≫ levelTranslate (p₁.2 + (i + 1)) (coordIncl i a)).op ≫
        (levelProj _ ≫ levelTranslate (p₂.2 + (i + 1)) (coordIncl i b)).op
    rw [← op_comp, map_mul, levelTranslate_mul]
    congr 1
    have hproj : levelProj (Nat.add_le_add_right (leOfHom (f.2 ≫ g.2)) (i + 1)) =
        levelProj (Nat.add_le_add_right (leOfHom g.2) (i + 1)) ≫
          levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) := by
      have h : levelProjAction (Nat.add_le_add_right (leOfHom (f.2 ≫ g.2)) (i + 1)) =
          levelProjAction (Nat.add_le_add_right (leOfHom g.2) (i + 1)) ≫
            levelProjAction (Nat.add_le_add_right (leOfHom f.2) (i + 1)) := by
        apply InducedCategory.hom_ext; apply Action.Hom.ext; ext x; rfl
      dsimp only [levelProj, levelOrbit]; rw [h, finiteSiteEquiv.inverse.map_comp]
    have hswap : levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
          levelTranslate (p₁.2 + (i + 1)) (coordIncl i b) =
        levelTranslate (p₂.2 + (i + 1)) (coordIncl i b) ≫
          levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) :=
      (levelTranslate_comp_proj _ _).symm
    rw [hproj, Category.assoc,
      show levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
          (levelTranslate (p₁.2 + (i + 1)) (coordIncl i b) ≫
            levelTranslate (p₁.2 + (i + 1)) (coordIncl i a)) =
        levelTranslate (p₂.2 + (i + 1)) (coordIncl i b) ≫
          levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
            levelTranslate (p₁.2 + (i + 1)) (coordIncl i a) by
        rw [← Category.assoc, hswap, Category.assoc], Category.assoc]

/-- The lifted simplicial index map `B C₂ × N(ℕ) ⟶ N(FiniteSite)ᵒᵖ`. -/
private def coordIndexMap (i : ℕ) :
    liftedClassifyingC2 ⊗ TowerIndex ⟶ UL.obj (nerve FiniteSite).op :=
  (uliftProdIso classifyingC2 (nerve ℕ)).inv ≫
    UL.map (nerveProdComparison (SingleObj C2) ℕ ≫
      nerveMap (coordIndexFunctor i) ≫ (nerveOpIso FiniteSite).hom)

/-- The stalk tower `N(ℕ) ⟶ N(FiniteSite)ᵒᵖ` obtained by restricting `coordIndexMap i` to `* ∈ B C₂`. -/
private def stalkTower (i : ℕ) : TowerIndex ⟶ UL.obj (nerve FiniteSite).op :=
  CartesianMonoidalCategory.lift (SSet.const classifyingC2Star) (𝟙 TowerIndex) ≫ coordIndexMap i

/-- The space-valued stalk functor `presheaves (nerve FiniteSite) ⟶ spaces.{0}` at stage `k + i + 1`. -/
private def stalkFunctor (i : ℕ) : presheaves (nerve FiniteSite) ⟶ spaces.{0} :=
  (pre (stalkTower i)).app spaces.{0} ≫ spaceColimitFunctor TowerIndex

/-- The coherent coordinate restriction functor
`S_i : presheaves (nerve FiniteSite) ⟶ Fun(B C₂, 𝒮)` (Hub #4081 comment 8037809476). -/
private def coordRestriction (i : ℕ) :
    presheaves (nerve FiniteSite) ⟶ (ihom liftedClassifyingC2).obj spaces.{0} :=
  (pre (coordIndexMap i)).app spaces.{0} ≫
    curry (curry ((α_ TowerIndex liftedClassifyingC2 _).inv ≫
      ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) ≫
      (ihom.ev (liftedClassifyingC2 ⊗ TowerIndex)).app spaces.{0})) ≫
    (ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)

/-- Evaluating `coordRestriction i` at the unique vertex `*` of `B C₂` recovers `stalkFunctor i`. -/
private theorem coordRestriction_eval_star (i : ℕ) :
    coordRestriction i ≫ evalAtVertex classifyingC2Star spaces.{0} = stalkFunctor i := by
  unfold coordRestriction stalkFunctor stalkTower
  rw [Category.assoc, Category.assoc]
  have h1 : (ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex) ≫
      evalAtVertex classifyingC2Star spaces.{0} =
      evalAtVertex classifyingC2Star (functorSimplicialSet TowerIndex spaces.{0}) ≫
        spaceColimitFunctor TowerIndex := by
    rw [← Category.id_comp ((ihom liftedClassifyingC2).map _), comp_evalAtVertex,
      uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]
  rw [h1, ← Category.assoc, ← Category.assoc]
  congr 1

/-- `spaceColimitFunctor TowerIndex` preserves all `0`-small colimits. -/
private theorem preservesSmallColimits_spaceColimitFunctor_tower :
    PresheafAmbient.PreservesSmallColimits.{0} (spaceColimitFunctor TowerIndex) := by
  intro K _ c hc
  have hbase : ∀ i : TowerIndex _⦋0⦌,
      (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}).symm
        ((simplicialRightConeDiagram.app TowerIndex ≫ spaceColimitCone TowerIndex).app (op ⦋0⦌) i) =
      evalAtVertex i spaces.{0} := by
    intro i
    rw [spaceColimitCone_base]
    apply (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hu : uncurry (SSet.yonedaEquiv.symm
        (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}
          (evalAtVertex i spaces.{0}))) =
        CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
          evalAtVertex i spaces.{0} := by
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [h0, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
          (evalAtVertex i spaces.{0}) (Δ[0] : SSet.{1})
    change (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.yonedaEquiv.symm i) ≫
      (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom ≫ (ihom.ev TowerIndex).app spaces.{0} =
      uncurry (SSet.yonedaEquiv.symm
        (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}
          (evalAtVertex i spaces.{0})))
    rw [hu, comp_evalAtVertex, ← Category.assoc]
    have hcomp :
        (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.yonedaEquiv.symm i) ≫
          (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom =
        CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
          CartesianMonoidalCategory.lift (SSet.const i) (𝟙 ((ihom TowerIndex).obj spaces.{0})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp
    rw [hcomp, Category.assoc]
    rfl
  exact isColimitDiagram_comp_of_pointwise c (spaceColimitCone TowerIndex)
    (fun x ↦ (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone TowerIndex) _)
    (fun i ↦ by
      change IsColimitDiagram (c ≫
        (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}).symm
          ((simplicialRightConeDiagram.app TowerIndex ≫ spaceColimitCone TowerIndex).app (op ⦋0⦌) i))
      rw [hbase i]
      exact (isColimitDiagram_functorSpaces_iff c).1 hc i)

/-- `stalkFunctor i` preserves all `0`-small colimits. -/
private theorem preservesSmallColimits_stalkFunctor (i : ℕ) :
    PresheafAmbient.PreservesSmallColimits.{0} (stalkFunctor i) := by
  intro K _ c hc
  have hc' : IsColimitDiagram (c ≫ (pre (stalkTower i)).app spaces.{0}) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun k ↦ ?_
    rw [Category.assoc, evalAtVertex_pre]
    exact (isColimitDiagram_functorSpaces_iff c).1 hc ((stalkTower i).app (op ⦋0⦌) k)
  have h := preservesSmallColimits_spaceColimitFunctor_tower _ hc'
  rwa [Category.assoc] at h

/-- `coordRestriction i` preserves all `0`-small colimits. -/
private theorem preservesSmallColimits_coordRestriction (i : ℕ) :
    PresheafAmbient.PreservesSmallColimits.{0} (coordRestriction i) := by
  intro K _ c hc
  refine (isColimitDiagram_functorSpaces_iff _).2 fun v ↦ ?_
  rw [classifyingC2Star_unique v, Category.assoc, coordRestriction_eval_star i]
  exact preservesSmallColimits_stalkFunctor i _ hc

/-- `stalkFunctor i` is left exact. -/
private theorem isLeftExact_stalkFunctor (i : ℕ) : IsLeftExact (stalkFunctor i) := by
  have hcol : IsLeftExact (spaceColimitFunctor TowerIndex) := by
    rw [← FunctorFilteredColimits.colimitFunctorFromSection_spacesLeftExactColimit
      TowerIndex isFiltered_towerIndex]
    exact (FunctorFilteredColimits.spacesLeftExactColimit
      TowerIndex isFiltered_towerIndex).leftExact
  exact (isLeftExact_pre_spaces (stalkTower i)).comp hcol

private instance : TowerIndex.Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance

private instance : ((𝟭 SSet.{1}).obj TowerIndex).Quasicategory :=
  inferInstanceAs TowerIndex.Quasicategory

private theorem exists_hom_printedYonedaHomotopyFunctor {C : SSet.{0}} {x y : C _⦋0⦌}
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex x) ⟶
      HomotopyCategory.mk (printedYonedaVertex y)) :
    ∃ f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y,
      (printedYonedaHomotopyFunctor C).map f = η :=
  (printedYonedaHomotopyFunctor_fullyFaithful C).some.map_surjective
    (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) η

private theorem simplicialJoinInl_comp_rightConeMap {K : SSet.{1}} (f : (Δ[0] : SSet.{1}) ⟶ K) :
    simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ simplicialRightConeFunctor.map f =
      f ≫ simplicialRightConeDiagram.app K :=
  (simplicialRightConeDiagram.naturality f).symm

private theorem simplicialJoinInr_comp_rightConeMap {K : SSet.{1}} (f : (Δ[0] : SSet.{1}) ⟶ K) :
    simplicialRightConePoint.app (Δ[0] : SSet.{1}) ≫ simplicialRightConeFunctor.map f =
      simplicialRightConePoint.app K := by
  simpa using (simplicialRightConePoint.naturality f).symm

private theorem edgeVertex_yonedaEquiv_symm_zero {X : SSet.{1}} {a b : X _⦋0⦌} (e : X.Edge a b) :
    edgeVertex (SSet.yonedaEquiv.symm e.edge) 0 = a := by
  rw [← edge_δ_one (SSet.yonedaEquiv.symm e.edge), Equiv.apply_symm_apply, e.src_eq]

private theorem edgeVertex_yonedaEquiv_symm_one {X : SSet.{1}} {a b : X _⦋0⦌} (e : X.Edge a b) :
    edgeVertex (SSet.yonedaEquiv.symm e.edge) 1 = b := by
  rw [← edge_δ_zero (SSet.yonedaEquiv.symm e.edge), Equiv.apply_symm_apply, e.tgt_eq]

private theorem counit_map_mk₁ {A : Type 0} [SmallCategory A] {d c : A} (g : d ⟶ c)
    (e : (nerve A).Edge (ComposableArrows.mk₀ d) (ComposableArrows.mk₀ c))
    (he : e.edge = ComposableArrows.mk₁ g) :
    eqToHom (SiteSheaves.counit_obj_mk₀ d).symm ≫
      (OrdinarySiteSheaves.nerveOrdinaryEquivalence A).functor.map (HomotopyCategory.homMk e) ≫
      eqToHom (SiteSheaves.counit_obj_mk₀ c) = g := by
  let E := (nerveAdjunction.counit.app (Cat.of A)).toFunctor
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of A)) (op ⦋1⦌))
    (ComposableArrows.mk₁ g : (nerve A) _⦋1⦌)
  change (nerveMap E).app (op ⦋1⦌)
      (((nerveAdjunction.unit.app (nerve A)).app (op ⦋1⦌)) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ g at h2
  have hunit : ((nerveAdjunction.unit.app (nerve A)).app (op ⦋1⦌)) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk e) := by
    refine (nerveAdjunction_unit_edge (S := nerve A) (ComposableArrows.mk₁ g)).trans ?_
    have hedge : ∀ {x y x' y' : (nerve A) _⦋0⦌} (e₁ : (nerve A).Edge x y)
        (e₂ : (nerve A).Edge x' y'), e₁.edge = e₂.edge →
        (ComposableArrows.mk₁ (HomotopyCategory.homMk e₁) : ComposableArrows (nerve A).HomotopyCategory 1) =
          ComposableArrows.mk₁ (HomotopyCategory.homMk e₂) := by
      intro x y x' y' e₁ e₂ h
      have hx : x = x' := by rw [← e₁.src_eq, h, e₂.src_eq]
      have hy : y = y' := by rw [← e₁.tgt_eq, h, e₂.tgt_eq]
      subst hx hy; congr 2; exact Edge.ext h
    exact hedge _ e he.symm
  rw [hunit, nerveMap_app_mk₁] at h2
  have he := CategoryTheory.Functor.congr_hom h2 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change E.map (HomotopyCategory.homMk e) =
    eqToHom (SiteSheaves.counit_obj_mk₀ d) ≫ g ≫ eqToHom (SiteSheaves.counit_obj_mk₀ c).symm at he
  change eqToHom (SiteSheaves.counit_obj_mk₀ d).symm ≫
    E.map (HomotopyCategory.homMk e) ≫
    eqToHom (SiteSheaves.counit_obj_mk₀ c) = g
  rw [he]
  simp

/-- The nerve edge corresponding to the orbit projection `levelOrbit (m + i + 1) ⟶ levelOrbit (k + i + 1)`. -/
private def levelProjEdge (i : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    (nerve FiniteSite).Edge (nerveEquiv.symm (levelOrbit (m + (i + 1))))
      (nerveEquiv.symm (levelOrbit (k + (i + 1)))) :=
  Edge.mk (ComposableArrows.mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1))))
    (by apply nerveEquiv.injective; rfl) (by apply nerveEquiv.injective; rfl)

/-- Covering-sieve lifting at orbit level `k + i + 1`: any homotopy class `η : j(O_k) ⟶ j(c)`
factors through a covering subobject `w : U₀ ⟶ j(c)` after pulling back along some orbit
projection `O_m ⟶ O_k` (`k ≤ m`). -/
private theorem exists_proj_factorization_of_covering (i : ℕ)
    {c : (nerve FiniteSite) _⦋0⦌} {R : ObjectSieve c}
    (hR : R ∈ infinityTopology.sieves c)
    {w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite)}
    (hcorr : SiteSheaves.CorrespondsToSieve R w) (k : ℕ)
    (η : HomotopyCategory.mk (X := presheaves (nerve FiniteSite))
        (printedYonedaVertex (nerveEquiv.symm (levelOrbit (k + (i + 1))))) ⟶
      HomotopyCategory.mk (printedYonedaVertex c)) :
    ∃ (m : ℕ) (hkm : k ≤ m)
      (a : HomotopyCategory.mk (X := presheaves (nerve FiniteSite))
        (printedYonedaVertex (nerveEquiv.symm (levelOrbit (m + (i + 1))))) ⟶
        HomotopyCategory.mk (edgeVertex w 0)),
      a ≫ HomotopyCategory.homMk (edgeOfMap w) =
        HomotopyCategory.homMk (SiteSheaves.yonedaEdge (levelProjEdge i hkm)) ≫
          η ≫ eqToHom (congrArg HomotopyCategory.mk hcorr.1.symm) := by
  let Ok : FiniteSite := levelOrbit (k + (i + 1))
  let cSite : FiniteSite := nerveEquiv c
  have hV₀ : edgeVertex w 1 = printedYonedaVertex c := hcorr.1
  obtain ⟨fHom, hfHom⟩ := exists_hom_printedYonedaHomotopyFunctor η
  let E := OrdinarySiteSheaves.nerveOrdinaryEquivalence FiniteSite
  have hcSiteEq : c = nerveEquiv.symm cSite := (Equiv.symm_apply_apply nerveEquiv c).symm
  have hEOk : E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Ok)) = Ok :=
    SiteSheaves.counit_obj_mk₀ Ok
  have hEc : E.functor.obj (HomotopyCategory.mk c) = cSite := by
    rw [hcSiteEq]; exact SiteSheaves.counit_obj_mk₀ cSite
  let f : Ok ⟶ cSite := eqToHom hEOk.symm ≫ E.functor.map fHom ≫ eqToHom hEc
  have hRfin : Sieve.functorPullback E.inverse
        (((sieveEquivObjectSieve c).symm R).pullback (E.unitInv.app (HomotopyCategory.mk c))) ∈
      finiteTopology (E.functor.obj (HomotopyCategory.mk c)) := hR
  have hbaseCov := hRfin (finitePoints.map (f ≫ eqToHom hEc.symm)
    ((levelOrbitComparison (k + (i + 1))).inv.hom.hom (levelBasepoint (k + (i + 1)))))
  obtain ⟨D, g, hgR, d₀, hd₀⟩ := hbaseCov
  let g' : D ⟶ cSite := g ≫ eqToHom hEc
  have hd₀' : finitePoints.map g' d₀ =
      finitePoints.map f ((levelOrbitComparison (k + (i + 1))).inv.hom.hom
        (levelBasepoint (k + (i + 1)))) := by
    dsimp only [g']
    rw [finitePoints.map_comp]
    change finitePoints.map (eqToHom hEc) (finitePoints.map g d₀) = _
    rw [hd₀]
    change (finitePoints.map (f ≫ eqToHom hEc.symm) ≫ finitePoints.map (eqToHom hEc)) _ = _
    rw [← finitePoints.map_comp]; simp
  obtain ⟨r, hr⟩ := exists_level_trivial (finiteSiteEquiv.functor.obj D)
  let m := max k r
  have hkm : k ≤ m := le_max_left k r
  let Om : FiniteSite := levelOrbit (m + (i + 1))
  have hrm : r ≤ m + (i + 1) := le_trans (le_max_right k r) (Nat.le_add_right m (i + 1))
  have hr' : ∀ a ∈ levelSubgroup (m + (i + 1)), (finiteSiteEquiv.functor.obj D).obj.ρ a = 1 :=
    fun a ha ↦ hr a (levelSubgroup_antitone hrm ha)
  let h : Om ⟶ D := finiteSiteEquiv.functor.preimage
    ((levelOrbitComparison (m + (i + 1))).hom ≫
      fromLevelOrbitAction (m + (i + 1)) (finiteSiteEquiv.functor.obj D) hr' d₀)
  have hproj_eq : levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f = h ≫ g' := by
    apply finiteSiteEquiv.functor.map_injective
    rw [Functor.map_comp (f := levelProj (Nat.add_le_add_right hkm (i + 1))) (g := f),
      Functor.map_comp (f := h) (g := g')]
    apply (cancel_epi (levelOrbitComparison (m + (i + 1))).inv).1
    apply levelOrbitAction_hom_ext
    have hL : ((levelOrbitComparison (m + (i + 1))).inv ≫
        finiteSiteEquiv.functor.map (levelProj (Nat.add_le_add_right hkm (i + 1))) ≫
        finiteSiteEquiv.functor.map f).hom.hom (levelBasepoint (m + (i + 1))) =
        finitePoints.map f ((levelOrbitComparison (k + (i + 1))).inv.hom.hom
          (levelBasepoint (k + (i + 1)))) := by
      have hnat := (finiteSiteEquiv.counitIso.inv.naturality
        (levelProjAction (Nat.add_le_add_right hkm (i + 1)))).symm
      have h1 : finitePoints.map (levelProj (Nat.add_le_add_right hkm (i + 1)))
          ((levelOrbitComparison (m + (i + 1))).inv.hom.hom (levelBasepoint (m + (i + 1)))) =
          (levelOrbitComparison (k + (i + 1))).inv.hom.hom (levelBasepoint (k + (i + 1))) :=
        ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat)
          (levelBasepoint (m + (i + 1)))
      exact congrArg (finitePoints.map f) h1
    have hR' : ((levelOrbitComparison (m + (i + 1))).inv ≫
        finiteSiteEquiv.functor.map h ≫ finiteSiteEquiv.functor.map g').hom.hom
        (levelBasepoint (m + (i + 1))) = finitePoints.map g' d₀ := by
      dsimp only [h]
      rw [Functor.map_preimage]
      change finitePoints.map g' (((levelOrbitComparison (m + (i + 1))).inv ≫
        (levelOrbitComparison (m + (i + 1))).hom ≫
        fromLevelOrbitAction (m + (i + 1)) _ hr' d₀).hom.hom (levelBasepoint (m + (i + 1)))) = _
      rw [Iso.inv_hom_id_assoc, fromLevelOrbitAction_basepoint]
    exact hL.trans (hd₀'.symm.trans hR'.symm)
  let projEdge := levelProjEdge i hkm
  let gfEdge : (nerve FiniteSite).Edge (nerveEquiv.symm Om) c :=
    Edge.mk (ComposableArrows.mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f))
      (by apply nerveEquiv.injective; rfl) (by apply nerveEquiv.injective; rfl)
  have hcompE : HomotopyCategory.homMk gfEdge = HomotopyCategory.homMk projEdge ≫ fHom := by
    apply E.functor.map_injective
    rw [Functor.map_comp]
    have hEOm : E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Om)) = Om :=
      SiteSheaves.counit_obj_mk₀ Om
    have hProjMap : E.functor.map (HomotopyCategory.homMk projEdge) =
        eqToHom hEOm ≫ levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ eqToHom hEOk.symm := by
      have h1 := counit_map_mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1))) projEdge rfl
      have h2 := congrArg (fun φ ↦ eqToHom hEOm ≫ φ ≫ eqToHom hEOk.symm) h1
      simpa [E] using h2
    have hGfMap : E.functor.map (HomotopyCategory.homMk gfEdge) =
        eqToHom hEOm ≫ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm := by
      let gfEdge₀ : (nerve FiniteSite).Edge (ComposableArrows.mk₀ Om) (ComposableArrows.mk₀ cSite) :=
        Edge.mk (ComposableArrows.mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f))
          (by apply nerveEquiv.injective; rfl) (by apply nerveEquiv.injective; rfl)
      have h1 := counit_map_mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) gfEdge₀ rfl
      have hHomEq : HomotopyCategory.homMk gfEdge =
          HomotopyCategory.homMk gfEdge₀ ≫
            eqToHom (congrArg HomotopyCategory.mk hcSiteEq.symm) := by
        have h : ∀ (c' : (nerve FiniteSite) _⦋0⦌) (hc' : c' = ComposableArrows.mk₀ cSite)
            (e' : (nerve FiniteSite).Edge (ComposableArrows.mk₀ Om) c'),
            e'.edge = gfEdge₀.edge →
            HomotopyCategory.homMk e' =
              HomotopyCategory.homMk gfEdge₀ ≫
                eqToHom (congrArg HomotopyCategory.mk hc'.symm) := by
          rintro _ rfl e' he'
          rw [Edge.ext he']; simp
        exact h c hcSiteEq gfEdge rfl
      rw [hHomEq, Functor.map_comp]
      have h2 := congrArg (fun φ ↦ eqToHom hEOm ≫ φ ≫ eqToHom (SiteSheaves.counit_obj_mk₀ cSite).symm) h1
      have h3 : E.functor.map (HomotopyCategory.homMk gfEdge₀) =
          eqToHom hEOm ≫ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫
            eqToHom (SiteSheaves.counit_obj_mk₀ cSite).symm := by
        simpa [E] using h2
      rw [h3]
      simp [eqToHom_map]
    rw [hGfMap, hProjMap]
    dsimp only [f]
    simp
  have hInR : (sieveEquivObjectSieve c).symm R (HomotopyCategory.homMk gfEdge) := by
    have hhg : (Sieve.functorPullback E.inverse
        (((sieveEquivObjectSieve c).symm R).pullback (E.unitInv.app (HomotopyCategory.mk c))))
        (h ≫ g) := Sieve.downward_closed _ hgR h
    have hhgEq : h ≫ g = (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm := by
      calc h ≫ g = (h ≫ g') ≫ eqToHom hEc.symm := by dsimp only [g']; simp
        _ = (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm := by
          rw [hproj_eq]
    rw [hhgEq] at hhg
    have hEOm : E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Om)) = Om :=
      SiteSheaves.counit_obj_mk₀ Om
    have hfac : HomotopyCategory.homMk gfEdge =
        (E.unit.app (HomotopyCategory.mk (nerveEquiv.symm Om)) ≫ E.inverse.map (eqToHom hEOm)) ≫
          (E.inverse.map ((levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm) ≫
            E.unitInv.app (HomotopyCategory.mk c)) := by
      apply E.functor.map_injective
      simp only [Functor.map_comp, Category.assoc]
      have hGfMap : E.functor.map (HomotopyCategory.homMk gfEdge) =
          eqToHom hEOm ≫ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm := by
        rw [hcompE, Functor.map_comp]
        have h1 := counit_map_mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1))) projEdge rfl
        have h2 := congrArg (fun φ ↦ eqToHom hEOm ≫ φ ≫ eqToHom hEOk.symm) h1
        have hProjMap : E.functor.map (HomotopyCategory.homMk projEdge) =
            eqToHom hEOm ≫ levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ eqToHom hEOk.symm := by
          simpa [E] using h2
        rw [hProjMap]; dsimp only [f]; simp
      rw [hGfMap]
      have huc' : E.functor.map (E.unitInv.app (HomotopyCategory.mk c)) =
          E.counitIso.hom.app (E.functor.obj (HomotopyCategory.mk c)) := by
        rw [← cancel_epi (E.counitIso.inv.app (E.functor.obj (HomotopyCategory.mk c))),
          Iso.inv_hom_id_app]
        have htri := E.functor_unitIso_comp (HomotopyCategory.mk c)
        have hinv : E.functor.map (E.unit.app (HomotopyCategory.mk c)) =
            E.counitIso.inv.app (E.functor.obj (HomotopyCategory.mk c)) := by
          rw [← cancel_mono (E.counitIso.hom.app _), Iso.inv_hom_id_app]; exact htri
        rw [← hinv, ← Functor.map_comp]; simp
      have hinvOm : E.functor.map (E.unit.app (HomotopyCategory.mk (nerveEquiv.symm Om))) =
          E.counitIso.inv.app (E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Om))) := by
        rw [← cancel_mono (E.counitIso.hom.app _), Iso.inv_hom_id_app]
        exact E.functor_unitIso_comp _
      let φ₀ : E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Om)) ⟶
          E.functor.obj (HomotopyCategory.mk c) :=
        eqToHom hEOm ≫ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫ f) ≫ eqToHom hEc.symm
      have hnat := E.counitIso.inv.naturality φ₀
      have hmain : φ₀ = E.counitIso.inv.app (E.functor.obj (HomotopyCategory.mk (nerveEquiv.symm Om))) ≫
          E.functor.map (E.inverse.map φ₀) ≫
          E.counitIso.hom.app (E.functor.obj (HomotopyCategory.mk c)) := by
        have h := congrArg (· ≫ E.counitIso.hom.app (E.functor.obj (HomotopyCategory.mk c))) hnat
        simpa only [Functor.id_map, Functor.comp_map, Category.assoc, Iso.inv_hom_id_app,
          Category.comp_id] using h
      rw [huc', hinvOm]
      exact hmain.trans (by simp only [φ₀, Functor.map_comp, Category.assoc])
    rw [hfac]
    exact ((sieveEquivObjectSieve c).symm R).downward_closed hhg _
  have hcor2 := (correspondsToSieve_iff_sieveOfArrow_eq w hV₀).1 hcorr
  have hmemH : homotopySieveOfArrow w hV₀ (HomotopyCategory.homMk gfEdge) := by
    rw [← hcor2, sieveOfArrow] at hInR
    exact (congrArg (fun S : Sieve _ ↦ S.arrows (HomotopyCategory.homMk gfEdge))
      ((sieveEquivObjectSieve c).symm_apply_apply _)).mp hInR
  obtain ⟨a, ha⟩ := hmemH
  refine ⟨m, hkm, a, ?_⟩
  have hcompY : (printedYonedaHomotopyFunctor (nerve FiniteSite)).map (HomotopyCategory.homMk gfEdge) =
      HomotopyCategory.homMk (SiteSheaves.yonedaEdge projEdge) ≫ η := by
    rw [hcompE, Functor.map_comp, hfHom]; rfl
  rw [hcompY] at ha
  have ha' := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hV₀.symm)) ha
  simpa [Category.assoc] using ha'

/-- Helper combining `yonedaClass_comp` and `yonedaClass_yonedaEdge_comp` along a target
equality `edgeVertex w 1 = printedYonedaVertex c`. -/
private theorem mapπ₀_kanValueMap_eq_kanRestriction
    {C : SSet.{0}} [C.Quasicategory] {c d d' : C _⦋0⦌}
    (p : C.Edge d' d) (w : (Δ[1] : SSet.{1}) ⟶ presheaves C)
    (hV : edgeVertex w 1 = printedYonedaVertex c)
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ⟶
      HomotopyCategory.mk (printedYonedaVertex c))
    (a : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d') ⟶
      HomotopyCategory.mk (edgeVertex w 0))
    (ha : a ≫ HomotopyCategory.homMk (edgeOfMap w) =
      HomotopyCategory.homMk (SiteSheaves.yonedaEdge p) ≫
        η ≫ eqToHom (congrArg HomotopyCategory.mk hV.symm)) :
    SSet.mapπ₀ (presheaves.kanValueMap (edgeOfMap w) d').hom (presheaves.yonedaClass a) =
      SSet.mapπ₀ (presheaves.kanRestriction (edgeVertex w 1) p).hom
        ((congrArg (fun z : (presheaves C) _⦋0⦌ ↦ SSet.π₀ (presheaves.kanValue (C := C) z d).obj)
          hV.symm).mp (presheaves.yonedaClass η)) := by
  rw [← presheaves.yonedaClass_comp, ha]
  have hcast : ∀ (W : (presheaves C) _⦋0⦌) (hW : W = printedYonedaVertex c),
      presheaves.yonedaClass (HomotopyCategory.homMk (SiteSheaves.yonedaEdge p) ≫
        η ≫ eqToHom (congrArg HomotopyCategory.mk hW.symm)) =
      SSet.mapπ₀ (presheaves.kanRestriction W p).hom
        ((congrArg (fun z : (presheaves C) _⦋0⦌ ↦ SSet.π₀ (presheaves.kanValue (C := C) z d).obj)
          hW.symm).mp (presheaves.yonedaClass η)) := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id]
    exact presheaves.yonedaClass_yonedaEdge_comp p η
  exact hcast (edgeVertex w 1) hV

set_option maxHeartbeats 1000000 in
/-- `stalkFunctor i` inverts every covering subobject map `w ∈ coveringSubobjectMaps infinityTopology`. -/
private theorem isEquivalenceEdge_stalkFunctor_of_covering (i : ℕ)
    {w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite)}
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps infinityTopology) :
    IsEquivalenceEdge (w ≫ stalkFunctor i) := by
  obtain ⟨hmono, c, R, hR, hcorr⟩ := hw
  let e := edgeOfMap (w ≫ stalkFunctor i)
  have hMonoStalk : IsMonomorphism e := by
    have hAdm : AdmitsFiniteColimits (presheaves (nerve FiniteSite)).op :=
      admitsFiniteColimits_op_printedPresheaves (nerve FiniteSite)
    have hCart : IsCartesianFibration (arrowEndpoint (presheaves (nerve FiniteSite)) 1) :=
      presheaves_arrowTarget_isCartesianFibration (nerve FiniteSite)
    have hPres : ∀ q : simplicialLeftCone (Λ[2, 2] : SSet.{1}) ⟶ presheaves (nerve FiniteSite),
        IsLimitDiagram q → IsLimitDiagram (q ≫ stalkFunctor i) := fun q hq ↦ by
      have : (Λ[2, 2] : SSet.{1}).Finite := inferInstance
      exact (isLeftExact_iff_preservesFiniteLimitDiagrams hAdm (stalkFunctor i)).1
        (isLeftExact_stalkFunctor i) (Λ[2, 2] : SSet.{1}) q hq
    have hm := isMonomorphism_map_of_preserves hCart (stalkFunctor i) hPres hmono
    exact (isMonomorphism_iff_of_edge_eq_local ((edgeOfMap w).map (stalkFunctor i)) e rfl).1 hm
  have hSurj : Function.Surjective (SSet.mapπ₀ (spacesHom e).hom) := by
    let U₀ : (presheaves (nerve FiniteSite)) _⦋0⦌ := edgeVertex w 0
    let V₀ : (presheaves (nerve FiniteSite)) _⦋0⦌ := edgeVertex w 1
    let dU : TowerIndex ⟶ spaces.{0} := stalkTower i ≫ presheaves.vertexEquiv _ U₀
    let dV : TowerIndex ⟶ spaces.{0} := stalkTower i ≫ presheaves.vertexEquiv _ V₀
    let qU := spaceColimitCone TowerIndex ≫
      evalAtVertex (SSet.functionSpaceVertexEquiv _ _ dU) spaces.{0}
    let qV := spaceColimitCone TowerIndex ≫
      evalAtVertex (SSet.functionSpaceVertexEquiv _ _ dV) spaces.{0}
    have hqU := spaceColimitFunctor_vertex dU
    have hqV := spaceColimitFunctor_vertex dV
    have hColV := isColimit_spaceComponentsCocone hqV.2.1
    intro y
    have hVApex : (stalkFunctor i).app (op ⦋0⦌) V₀ = colimitConeApex qV := by
      change (spaceColimitFunctor TowerIndex).app (op ⦋0⦌)
        (((pre (stalkTower i)).app spaces.{0}).app (op ⦋0⦌) V₀) = _
      have hpre : ((pre (stalkTower i)).app spaces.{0}).app (op ⦋0⦌) V₀ =
          SSet.functionSpaceVertexEquiv _ _ dV := by
        dsimp only [dV]
        rw [← functionSpaceVertexEquiv_pre]
        congr 1
        exact (Equiv.apply_symm_apply _ V₀).symm
      rw [hpre]
      exact hqV.2.2
    have hUApex : (stalkFunctor i).app (op ⦋0⦌) U₀ = colimitConeApex qU := by
      change (spaceColimitFunctor TowerIndex).app (op ⦋0⦌)
        (((pre (stalkTower i)).app spaces.{0}).app (op ⦋0⦌) U₀) = _
      have hpre : ((pre (stalkTower i)).app spaces.{0}).app (op ⦋0⦌) U₀ =
          SSet.functionSpaceVertexEquiv _ _ dU := by
        dsimp only [dU]
        rw [← functionSpaceVertexEquiv_pre]
        congr 1
        exact (Equiv.apply_symm_apply _ U₀).symm
      rw [hpre]
      exact hqU.2.2
    -- Lift `y` to a component at some stage `k : TowerIndex _⦋0⦌`.
    let y' : (spaceComponentsCocone qV).pt :=
      (congrArg (fun z ↦ spacesπ₀.obj (.mk z)) hVApex).mp ((spacesπ₀_obj _).symm ▸ y)
    obtain ⟨kObj, z₀, hz₀⟩ := Types.jointly_surjective_of_isColimit hColV y'
    let k : ℕ := nerveEquiv (HomotopyCategory.objEquiv kObj).down
    let Ok : FiniteSite := levelOrbit (k + (i + 1))
    let kVert : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm k)
    have hkObj : HomotopyCategory.objEquiv kObj = kVert := by
      apply ULift.ext; exact (Equiv.symm_apply_apply nerveEquiv _).symm
    have hkObj' : kObj = HomotopyCategory.mk kVert :=
      (HomotopyCategory.objEquiv.symm_apply_apply kObj).symm.trans (congrArg HomotopyCategory.mk hkObj)
    have hStalkApp (n : ℕ) :
        (stalkTower i).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
          ULift.up (opObjEquiv.symm (nerveEquiv.symm (levelOrbit (n + (i + 1))))) := by
      apply ULift.ext
      apply opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (nerveOpIso FiniteSite).hom.app (op ⦋0⦌)
          ((nerveMap (coordIndexFunctor i)).app (op ⦋0⦌)
            ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (SingleObj.star C2), ComposableArrows.mk₀ n)))
        |> fun z ↦ nerveEquiv (opObjEquiv z) = levelOrbit (n + (i + 1))
      have hprod := congrArg (fun f : ComposableArrows (SingleObj C2 × ℕ) 0 ↦ f.obj 0)
        (nerveProdComparison_app (SingleObj C2) ℕ (op ⦋0⦌)
          (ComposableArrows.mk₀ (SingleObj.star C2), ComposableArrows.mk₀ n))
      change (opObjEquiv ((nerveOpIso FiniteSite).hom.app (op ⦋0⦌)
        ((nerveMap (coordIndexFunctor i)).app (op ⦋0⦌)
          ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (SingleObj.star C2), ComposableArrows.mk₀ n))))).obj 0 =
        levelOrbit (n + (i + 1))
      rw [nerveOpIso_hom_app_obj]
      change ((coordIndexFunctor i).obj _).unop = _
      rw [show Fin.rev (0 : Fin 1) = 0 from rfl, hprod]; rfl
    have hbaseV (n : ℕ) :
        (colimitConeDiagram qV).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
          spaces.ofKan (presheaves.kanValue V₀ (nerveEquiv.symm (levelOrbit (n + (i + 1))))) := by
      have h1 : (colimitConeDiagram qV).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
          dV.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) :=
        congrArg (fun φ : TowerIndex ⟶ spaces.{0} ↦ φ.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) hqV.1
      rw [h1]
      change (presheaves.vertexEquiv _ V₀).app (op ⦋0⦌)
          ((stalkTower i).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) = _
      rw [hStalkApp n]
      exact (spaces.ofKan_vertexEquiv _).symm
    have hbaseU (n : ℕ) :
        (colimitConeDiagram qU).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
          spaces.ofKan (presheaves.kanValue U₀ (nerveEquiv.symm (levelOrbit (n + (i + 1))))) := by
      have h1 : (colimitConeDiagram qU).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) =
          dU.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)) :=
        congrArg (fun φ : TowerIndex ⟶ spaces.{0} ↦ φ.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) hqU.1
      rw [h1]
      change (presheaves.vertexEquiv _ U₀).app (op ⦋0⦌)
          ((stalkTower i).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) = _
      rw [hStalkApp n]
      exact (spaces.ofKan_vertexEquiv _).symm
    -- Identify `z₀` with a component `zKan ∈ π₀ (kanValue (printedYonedaVertex c) Ok)`.
    have hV₀ : V₀ = printedYonedaVertex c := hcorr.1
    have hz₀_type : (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).obj kObj =
        SSet.π₀ (presheaves.kanValue (printedYonedaVertex c) (nerveEquiv.symm Ok)).obj := by
      rw [hkObj']
      change spacesπ₀.obj (HomotopyCategory.mk ((colimitConeDiagram qV).app (op ⦋0⦌) kVert)) = _
      rw [spacesπ₀_obj, hbaseV k, spaces.vertexEquiv_ofKan, hV₀]
    let zKan : SSet.π₀ (presheaves.kanValue (printedYonedaVertex c) (nerveEquiv.symm Ok)).obj :=
      hz₀_type ▸ z₀
    obtain ⟨η, hη⟩ := (presheaves.bijective_yonedaClass (nerveEquiv.symm Ok) (printedYonedaVertex c)).2 zKan
    obtain ⟨m, hkm, a, ha⟩ := exists_proj_factorization_of_covering i hR hcorr k η
    let Om : FiniteSite := levelOrbit (m + (i + 1))
    let projEdge := levelProjEdge i hkm
    -- Apply `presheaves.yonedaClass` to `a` and map into the colimit apex `colimitConeApex qU`.
    have hbaseU' (n : ℕ) :
        spaces.vertexEquiv ((colimitConeDiagram qU).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) =
          presheaves.kanValue U₀ (nerveEquiv.symm (levelOrbit (n + (i + 1)))) := by
      rw [hbaseU n, spaces.vertexEquiv_ofKan]
    have hbaseV' (n : ℕ) :
        spaces.vertexEquiv ((colimitConeDiagram qV).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) =
          presheaves.kanValue V₀ (nerveEquiv.symm (levelOrbit (n + (i + 1)))) := by
      rw [hbaseV n, spaces.vertexEquiv_ofKan]
    let xKan : SSet.π₀ (presheaves.kanValue U₀ (nerveEquiv.symm Om)).obj :=
      presheaves.yonedaClass a
    let xStage : (mapHomotopyCategory (colimitConeDiagram qU) ⋙ spacesπ₀).obj
        (HomotopyCategory.mk (ULift.up (nerveEquiv.symm m))) :=
      (congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) (hbaseU' m)).mpr xKan
    let xApex : SSet.π₀ (spaces.vertexEquiv ((stalkFunctor i).app (op ⦋0⦌) U₀)).obj :=
      (congrArg (fun z ↦ SSet.π₀ (spaces.vertexEquiv z).obj) hUApex).mpr
        ((spaceComponentsCocone qU).ι.app
          (HomotopyCategory.mk (ULift.up (nerveEquiv.symm m))) xStage)
    refine ⟨xApex, ?_⟩
    -- Compare via `spaceComponentsCocone` naturality along the tower edge `k ≤ m` and `w`.
    have hClassEq : SSet.mapπ₀ (presheaves.kanValueMap (edgeOfMap w) (nerveEquiv.symm Om)).hom xKan =
        SSet.mapπ₀ (presheaves.kanRestriction V₀ projEdge).hom
          ((congrArg (fun z : (presheaves (nerve FiniteSite)) _⦋0⦌ ↦
            SSet.π₀ (presheaves.kanValue (C := nerve FiniteSite) z (nerveEquiv.symm Ok)).obj)
            hV₀.symm).mp zKan) := by
      rw [← hη]
      exact mapπ₀_kanValueMap_eq_kanRestriction projEdge w hV₀ η a ha
    -- Both sides map to `y` in `π₀(stalkFunctor i V₀)`.
    have hWcomm : spacesπ₀.map (HomotopyCategory.homMk e) xApex = y := by
      let mVert : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm m)
      let kmEdge : TowerIndex.Edge kVert mVert :=
        Edge.mk (ULift.up (ComposableArrows.mk₁ (homOfLE hkm)))
          (by apply ULift.ext; apply nerveEquiv.injective; rfl)
          (by apply ULift.ext; apply nerveEquiv.injective; rfl)
      have hkm_w : (spaceComponentsCocone qV).ι.app (HomotopyCategory.mk mVert)
          ((mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).map (HomotopyCategory.homMk kmEdge)
            (hkObj' ▸ z₀)) = y' := by
        have hnat := ConcreteCategory.congr_hom
          ((spaceComponentsCocone qV).w (HomotopyCategory.homMk kmEdge)) (hkObj' ▸ z₀)
        have hhz : ∀ (X : TowerIndex.HomotopyCategory) (hX : X = HomotopyCategory.mk kVert)
            (z : (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).obj X),
            (spaceComponentsCocone qV).ι.app X z = y' →
            (spaceComponentsCocone qV).ι.app (HomotopyCategory.mk kVert) (hX ▸ z) = y' := by
          rintro _ rfl z hz; exact hz
        exact hnat.trans (hhz kObj hkObj' z₀ hz₀)
      have hSq : spacesπ₀.map (HomotopyCategory.homMk (e.ofEq hUApex hVApex))
          ((spaceComponentsCocone qU).ι.app (HomotopyCategory.mk mVert) xStage) =
          (spaceComponentsCocone qV).ι.app (HomotopyCategory.mk mVert)
            ((mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).map (HomotopyCategory.homMk kmEdge)
              (hkObj' ▸ z₀)) := by
        let φ : ((ihom TowerIndex).obj spaces.{0}).Edge
            (SSet.functionSpaceVertexEquiv _ _ dU) (SSet.functionSpaceVertexEquiv _ _ dV) :=
          ((edgeOfMap w).map ((pre (stalkTower i)).app spaces.{0})).ofEq
            (by dsimp only [dU]; rw [← functionSpaceVertexEquiv_pre]; congr 1; exact (Equiv.apply_symm_apply _ U₀).symm)
            (by dsimp only [dV]; rw [← functionSpaceVertexEquiv_pre]; congr 1; exact (Equiv.apply_symm_apply _ V₀).symm)
        let Cmap : (ihom TowerIndex).obj spaces.{0} ⟶
            (ihom (simplicialRightCone TowerIndex)).obj spaces.{0} :=
          curry ((β_ (simplicialRightCone TowerIndex) ((ihom TowerIndex).obj spaces.{0})).hom ≫
            uncurry (spaceColimitCone TowerIndex))
        have hCmap_app : ∀ v : ((ihom TowerIndex).obj spaces.{0}) _⦋0⦌,
            Cmap.app (op ⦋0⦌) v =
              SSet.functionSpaceVertexEquiv _ _ (spaceColimitCone TowerIndex ≫ evalAtVertex v spaces.{0}) := by
          intro v
          apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
          rw [Equiv.symm_apply_apply]
          let rC : simplicialRightCone TowerIndex ⟶ simplicialRightCone TowerIndex ⊗ (Δ[0] : SSet.{1}) :=
            CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          have h1 : (SSet.functionSpaceVertexEquiv _ _).symm (Cmap.app (op ⦋0⦌) v) =
              rC ≫ (simplicialRightCone TowerIndex ◁ SSet.const (X := (Δ[0] : SSet.{1})) v) ≫ uncurry Cmap := by
            have hu : (simplicialRightCone TowerIndex ◁ SSet.const (X := (Δ[0] : SSet.{1})) v) ≫ uncurry Cmap =
                CartesianMonoidalCategory.fst (simplicialRightCone TowerIndex) (Δ[0] : SSet.{1}) ≫
                  (SSet.functionSpaceVertexEquiv _ _).symm (Cmap.app (op ⦋0⦌) v) := by
              rw [← uncurry_natural_left, SSet.const_comp]
              have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              have hpt := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
                ((SSet.functionSpaceVertexEquiv _ _).symm (Cmap.app (op ⦋0⦌) v)) (Δ[0] : SSet.{1})
              rw [h0, Category.id_comp] at hpt
              have hfp : LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
                  ((SSet.functionSpaceVertexEquiv _ _).symm (Cmap.app (op ⦋0⦌) v)) =
                  SSet.const (X := (Δ[0] : SSet.{1})) (Cmap.app (op ⦋0⦌) v) := by
                change SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _
                  ((SSet.functionSpaceVertexEquiv _ _).symm (Cmap.app (op ⦋0⦌) v))) = _
                rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
              rw [hfp] at hpt
              exact hpt
            rw [hu, ← Category.assoc]
            simp only [rC, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          rw [h1]
          dsimp only [Cmap]
          rw [uncurry_curry, comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
          congr 1
        have hCmap_eval : ∀ x : (simplicialRightCone TowerIndex) _⦋0⦌,
            Cmap ≫ evalAtVertex x spaces.{0} =
              (SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x) := by
          intro x
          let rD : (ihom TowerIndex).obj spaces.{0} ⟶ (ihom TowerIndex).obj spaces.{0} ⊗ (Δ[0] : SSet.{1}) :=
            CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          have h1 : (SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x) =
              rD ≫ ((ihom TowerIndex).obj spaces.{0} ◁ SSet.const (X := (Δ[0] : SSet.{1})) x) ≫
                uncurry (spaceColimitCone TowerIndex) := by
            have hu : ((ihom TowerIndex).obj spaces.{0} ◁ SSet.const (X := (Δ[0] : SSet.{1})) x) ≫
                  uncurry (spaceColimitCone TowerIndex) =
                CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
                  (SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x) := by
              rw [← uncurry_natural_left, SSet.const_comp]
              have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              have hpt := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
                ((SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x))
                (Δ[0] : SSet.{1})
              rw [h0, Category.id_comp] at hpt
              have hfp : LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
                  ((SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x)) =
                  SSet.const (X := (Δ[0] : SSet.{1})) ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x) := by
                change SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _
                  ((SSet.functionSpaceVertexEquiv _ _).symm ((spaceColimitCone TowerIndex).app (op ⦋0⦌) x))) = _
                rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
              rw [hfp] at hpt
              exact hpt
            rw [hu, ← Category.assoc]
            simp only [rD, CartesianMonoidalCategory.lift_fst, Category.id_comp]; rfl
          rw [h1, comp_evalAtVertex]
          dsimp only [Cmap]
          rw [uncurry_curry, ← Category.assoc, ← Category.assoc rD]
          congr 1
        let ψ : ((ihom (simplicialRightCone TowerIndex)).obj spaces.{0}).Edge
            (SSet.functionSpaceVertexEquiv _ _ qU) (SSet.functionSpaceVertexEquiv _ _ qV) :=
          (φ.map Cmap).ofEq (hCmap_app _) (hCmap_app _)
        let mInl : (simplicialRightCone TowerIndex) _⦋0⦌ :=
          (simplicialJoinInl TowerIndex (Δ[0] : SSet.{1})).app (op ⦋0⦌) mVert
        let jApex : (simplicialRightCone TowerIndex) _⦋0⦌ :=
          SSet.yonedaEquiv (simplicialJoinInr TowerIndex (Δ[0] : SSet.{1}))
        have hCmap_apex : Cmap ≫ evalAtVertex jApex spaces.{0} = spaceColimitFunctor TowerIndex := by
          rw [hCmap_eval jApex]
          congr 1
        have hCmap_base : Cmap ≫ evalAtVertex mInl spaces.{0} = evalAtVertex mVert spaces.{0} := by
          rw [hCmap_eval mInl]
          change (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}).symm
            ((simplicialRightConeDiagram.app TowerIndex ≫ spaceColimitCone TowerIndex).app (op ⦋0⦌) mVert) = _
          rw [spaceColimitCone_base]
          apply (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}).injective
          rw [Equiv.apply_symm_apply]
          apply SSet.yonedaEquiv.symm.injective
          rw [← SSet.yonedaEquiv_symm_comp]
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry]
          have hu : uncurry (SSet.yonedaEquiv.symm
              (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}
                (evalAtVertex mVert spaces.{0}))) =
              CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
                evalAtVertex mVert spaces.{0} := by
            have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            simpa only [h0, Category.id_comp] using
              LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
                (evalAtVertex mVert spaces.{0}) (Δ[0] : SSet.{1})
          change (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.yonedaEquiv.symm mVert) ≫
            (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom ≫ (ihom.ev TowerIndex).app spaces.{0} =
            uncurry (SSet.yonedaEquiv.symm
              (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}
                (evalAtVertex mVert spaces.{0})))
          rw [hu, comp_evalAtVertex, ← Category.assoc]
          have hcomp :
              (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.yonedaEquiv.symm mVert) ≫
                (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom =
              CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
                CartesianMonoidalCategory.lift (SSet.const mVert) (𝟙 ((ihom TowerIndex).obj spaces.{0})) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
            · simp
          rw [hcomp, Category.assoc]
          rfl
        have hLegSq : HomotopyCategory.homMk (colimitConeLeg qU mVert) ≫
              HomotopyCategory.homMk (e.ofEq hUApex hVApex) =
            HomotopyCategory.homMk (functionSpaceEdgeValue ψ mInl) ≫
              HomotopyCategory.homMk (colimitConeLeg qV mVert) := by
          let castU : HomotopyCategory.mk (colimitConeApex qU) ⟶ .mk (qU.app (op ⦋0⦌) jApex) :=
            eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _))
          let castV : HomotopyCategory.mk (colimitConeApex qV) ⟶ .mk (qV.app (op ⦋0⦌) jApex) :=
            eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _))
          have hNat := functionSpaceEdgeValue_naturality ψ (rightConeEdge mVert)
          have hReindex : ∀ {a b a' b' : spaces.{0} _⦋0⦌} (e₁ : spaces.{0}.Edge a b)
              (e₂ : spaces.{0}.Edge a' b') (ha : a = a') (hb : b = b') (he : e₁.edge = e₂.edge),
              HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
                eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk e₂ := by
            rintro a b _ _ e₁ e₂ rfl rfl he
            rw [Edge.ext he]; simp
          have hApexEq : HomotopyCategory.homMk (e.ofEq hUApex hVApex) ≫ castV =
              castU ≫ HomotopyCategory.homMk (functionSpaceEdgeValue ψ jApex) := by
            refine hReindex (e.ofEq hUApex hVApex) (functionSpaceEdgeValue ψ jApex)
              (SSet.yonedaEquiv_comp _ _) (SSet.yonedaEquiv_comp _ _) ?_
            rw [functionSpaceEdgeValue_edge]
            exact (congrArg (fun f ↦ f.app (op ⦋1⦌) φ.edge) hCmap_apex).symm
          apply (cancel_mono castV).1
          rw [Category.assoc, hApexEq, ← Category.assoc]
          have hLU : HomotopyCategory.homMk (colimitConeLeg qU mVert) ≫ castU =
              HomotopyCategory.homMk ((rightConeEdge mVert).map qU) := by
            have h := LeanFormalizations.Quasicategories.homMk_ofEq ((rightConeEdge mVert).map qU) rfl
              (SSet.yonedaEquiv_comp _ _).symm
            change _ ≫ HomotopyCategory.homMk (colimitConeLeg qU mVert) = _ at h
            rw [eqToHom_refl, Category.id_comp] at h
            rw [h, Category.assoc]
            change _ ≫ (eqToHom _ ≫ eqToHom _) = _
            rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
          have hLV : HomotopyCategory.homMk (colimitConeLeg qV mVert) ≫ castV =
              HomotopyCategory.homMk ((rightConeEdge mVert).map qV) := by
            have h := LeanFormalizations.Quasicategories.homMk_ofEq ((rightConeEdge mVert).map qV) rfl
              (SSet.yonedaEquiv_comp _ _).symm
            change _ ≫ HomotopyCategory.homMk (colimitConeLeg qV mVert) = _ at h
            rw [eqToHom_refl, Category.id_comp] at h
            rw [h, Category.assoc]
            change _ ≫ (eqToHom _ ≫ eqToHom _) = _
            rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [hLU, Category.assoc, hLV]
          exact hNat
        have h1 := ConcreteCategory.congr_hom (congrArg spacesπ₀.map hLegSq) xStage
        simp only [Functor.map_comp, ConcreteCategory.comp_apply] at h1
        have hπ₀_edge_hom : ∀ {a b : spaces.{0} _⦋0⦌} (e₁ : spaces.{0}.Edge a b)
            {X Y : KanCat.{0}} (m₀ : X ⟶ Y) (he : e₁.edge = (spacesEdgeOfHom m₀).edge)
            (ha : spaces.vertexEquiv a = X) (hb : spaces.vertexEquiv b = Y) (s : SSet.π₀ X.obj),
            spacesπ₀.map (HomotopyCategory.homMk e₁)
              ((congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) ha).mpr s) =
              (congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) hb).mpr (SSet.mapπ₀ m₀.hom s) := by
          intro a b e₁ X Y m₀ he ha hb s
          have ha' : a = spaces.ofKan X := by rw [← ha, spaces.ofKan_vertexEquiv]
          have hb' : b = spaces.ofKan Y := by rw [← hb, spaces.ofKan_vertexEquiv]
          have h1 : ∀ {a' b' : spaces.{0} _⦋0⦌} (e' : spaces.{0}.Edge a' b')
              (he' : e'.edge = (spacesEdgeOfHom m₀).edge)
              (ha1 : a' = spaces.ofKan X) (hb1 : b' = spaces.ofKan Y)
              (ha0 : spaces.vertexEquiv a' = X) (hb0 : spaces.vertexEquiv b' = Y),
              spacesπ₀.map (HomotopyCategory.homMk e')
                ((congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) ha0).mpr s) =
                (congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) hb0).mpr (SSet.mapπ₀ m₀.hom s) := by
            rintro _ _ e' he' rfl rfl ha0 hb0
            rw [Edge.ext he', spacesπ₀_map_homMk]
            exact congrArg (fun g : X ⟶ Y ↦ SSet.mapπ₀ g.hom s) (spacesHom_spacesEdgeOfHom m₀)
          exact h1 e₁ he ha' hb' ha hb
        have hValEdge : (functionSpaceEdgeValue ψ mInl).edge =
            (spacesEdgeOfHom (presheaves.kanValueMap (edgeOfMap w) (nerveEquiv.symm Om))).edge := by
          rw [functionSpaceEdgeValue_edge, presheaves.spacesEdgeOfHom_kanValueMap]
          have hA : (evalAtVertex mInl spaces.{0}).app (op ⦋1⦌) ψ.edge =
              (evalAtVertex mVert spaces.{0}).app (op ⦋1⦌) φ.edge :=
            congrArg (fun f ↦ f.app (op ⦋1⦌) φ.edge) hCmap_base
          rw [hA]
          have hB := congrArg (fun f ↦ f.app (op ⦋1⦌) (edgeOfMap w).edge)
            (evalAtVertex_pre (stalkTower i) mVert)
          exact hB.trans (congrArg (fun v ↦ (evalAtVertex v spaces.{0}).app (op ⦋1⦌) (edgeOfMap w).edge)
            (hStalkApp m))
        have hRestrEdge : (kmEdge.map (colimitConeDiagram qV)).edge =
            (spacesEdgeOfHom (presheaves.kanRestriction V₀ projEdge)).edge := by
          rw [presheaves.spacesEdgeOfHom_kanRestriction]
          change (colimitConeDiagram qV).app (op ⦋1⦌) kmEdge.edge = _
          have hdiag : colimitConeDiagram qV = dV := hqV.1
          rw [hdiag]
          change (presheaves.vertexEquiv (nerve FiniteSite) V₀).app (op ⦋1⦌)
            ((stalkTower i).app (op ⦋1⦌) kmEdge.edge) = _
          congr 1
          apply ULift.ext
          apply opObjEquiv.injective
          rw [opEdge_edge, Equiv.apply_symm_apply]
          let mor : ((SingleObj.star C2, k) : SingleObj C2 × ℕ) ⟶ (SingleObj.star C2, m) :=
            ((1 : C2), homOfLE hkm)
          have hzProdEq : ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋1⦌)
              (((SSet.const classifyingC2Star).app (op ⦋1⦌) kmEdge.edge).down,
                ComposableArrows.mk₁ (homOfLE hkm))) =
              ComposableArrows.mk₁ mor := by
            rw [nerveProdComparison_app]
            refine ComposableArrows.ext (fun j ↦ by fin_cases j <;> rfl) (fun j hj ↦ ?_)
            have hj' : j < 1 := hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl
          change opObjEquiv ((nerveOpIso FiniteSite).hom.app (op ⦋1⦌)
            ((nerveMap (coordIndexFunctor i)).app (op ⦋1⦌)
              ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋1⦌)
                (((SSet.const classifyingC2Star).app (op ⦋1⦌) kmEdge.edge).down,
                  ComposableArrows.mk₁ (homOfLE hkm))))) =
            ComposableArrows.mk₁ (levelProj (Nat.add_le_add_right hkm (i + 1)))
          rw [hzProdEq, nerveMap_app_mk₁]
          refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
          · rw [nerveOpIso_hom_app_obj]; fin_cases j <;> rfl
          · have hj' : j < 1 := hj
            have hj0 : j = 0 := by omega
            subst hj0
            change (opObjEquiv ((nerveOpIso FiniteSite).hom.app (op ⦋1⦌)
              (ComposableArrows.mk₁ _))).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = _
            rw [nerveOpIso_hom_app_map]
            change eqToHom _ ≫ (levelProj (Nat.add_le_add_right hkm (i + 1)) ≫
              levelTranslate _ (coordIncl i 1)) ≫ eqToHom _ = _
            rw [map_one, levelTranslate_one, Category.comp_id]
            rfl
        have hz₀_eq : (hkObj' ▸ z₀ :
              (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).obj (HomotopyCategory.mk kVert)) =
            (congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) (hbaseV' k)).mpr
              ((congrArg (fun z : (presheaves (nerve FiniteSite)) _⦋0⦌ ↦
                SSet.π₀ (presheaves.kanValue (C := nerve FiniteSite) z (nerveEquiv.symm Ok)).obj)
                hV₀.symm).mp zKan) := by
          apply eq_of_heq
          have hA : HEq (hkObj' ▸ z₀ : (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).obj
              (HomotopyCategory.mk kVert)) z₀ := eqRec_heq hkObj' z₀
          have hB : HEq zKan z₀ := cast_heq hz₀_type z₀
          have hC : HEq ((congrArg (fun K : KanCat.{0} ↦ SSet.π₀ K.obj) (hbaseV' k)).mpr
              ((congrArg (fun z : (presheaves (nerve FiniteSite)) _⦋0⦌ ↦
                SSet.π₀ (presheaves.kanValue (C := nerve FiniteSite) z (nerveEquiv.symm Ok)).obj)
                hV₀.symm).mp zKan))
              zKan := (cast_heq _ _).trans (cast_heq _ _)
          exact hA.trans (hB.symm.trans hC.symm)
        have hStageEq : spacesπ₀.map (HomotopyCategory.homMk (functionSpaceEdgeValue ψ mInl)) xStage =
            (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).map (HomotopyCategory.homMk kmEdge)
              (hkObj' ▸ z₀) := by
          have hLHS := hπ₀_edge_hom (functionSpaceEdgeValue ψ mInl)
            (presheaves.kanValueMap (edgeOfMap w) (nerveEquiv.symm Om)) hValEdge (hbaseU' m) (hbaseV' m) xKan
          have hRHS := hπ₀_edge_hom (kmEdge.map (colimitConeDiagram qV))
            (presheaves.kanRestriction V₀ projEdge) hRestrEdge (hbaseV' k) (hbaseV' m)
            ((congrArg (fun z : (presheaves (nerve FiniteSite)) _⦋0⦌ ↦
              SSet.π₀ (presheaves.kanValue (C := nerve FiniteSite) z (nerveEquiv.symm Ok)).obj)
              hV₀.symm).mp zKan)
          change spacesπ₀.map (HomotopyCategory.homMk (functionSpaceEdgeValue ψ mInl)) xStage =
            spacesπ₀.map (HomotopyCategory.homMk (kmEdge.map (colimitConeDiagram qV)))
              (hkObj' ▸ z₀ : (mapHomotopyCategory (colimitConeDiagram qV) ⋙ spacesπ₀).obj
                (HomotopyCategory.mk kVert))
          rw [hz₀_eq, hLHS, hRHS, hClassEq]
        exact h1.trans (congrArg ((spaceComponentsCocone qV).ι.app (HomotopyCategory.mk mVert)) hStageEq)
      have hcast_e : ∀ {a b a' b' : spaces.{0} _⦋0⦌} (e₁ : spaces.{0}.Edge a b)
          (ha : a = a') (hb : b = b') (u : spacesπ₀.obj (.mk a')) (v : spacesπ₀.obj (.mk b)),
          spacesπ₀.map (HomotopyCategory.homMk (e₁.ofEq ha hb)) u =
            (congrArg (fun z ↦ spacesπ₀.obj (.mk z)) hb).mp v →
          spacesπ₀.map (HomotopyCategory.homMk e₁)
            ((congrArg (fun z ↦ spacesπ₀.obj (.mk z)) ha).mpr u) = v := by
        rintro a b _ _ e₁ rfl rfl u v h; exact h
      exact hcast_e e hUApex hVApex
        ((spaceComponentsCocone qU).ι.app (HomotopyCategory.mk mVert) xStage) y (hSq.trans hkm_w)
    simpa [spacesπ₀_map_homMk] using hWcomm
  have hEff : IsEffectiveEpimorphism e :=
    (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ e).2 hSurj
  have hIsoE : IsIso (HomotopyCategory.homMk e) :=
    hEff.isIso_of_isMonomorphism
      (isInfinityTopos_spaces.{0}).connectivityAmbient.exists_isInfinityColimit hMonoStalk
  exact isIso_homMk_of_edge_eq e (Edge.mk' (SSet.yonedaEquiv (w ≫ stalkFunctor i))) rfl hIsoE

/-- `coordRestriction i` inverts every covering subobject map of `infinityTopology`. -/
private theorem isEquivalenceEdge_coordRestriction_of_covering (i : ℕ)
    {w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite)}
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps infinityTopology) :
    IsEquivalenceEdge (w ≫ coordRestriction i) := by
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  rw [classifyingC2Star_unique v]
  have heq : CartesianMonoidalCategory.lift (SSet.const classifyingC2Star) (𝟙 (Δ[1] : SSet.{1})) ≫
      uncurry (w ≫ coordRestriction i) = w ≫ stalkFunctor i := by
    rw [← coordRestriction_eval_star i, ← Category.assoc, comp_evalAtVertex]
  rw [heq]
  exact isEquivalenceEdge_stalkFunctor_of_covering i hw

/-- `coordRestriction i` inverts every arrow inverted by `sheafificationFunctor`
(in particular every sheafification unit `P ⟶ ι(L(P))`). -/
private theorem isEquivalenceEdge_coordRestriction_of_invertedBy_sheafification (i : ℕ)
    {f : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite)}
    (hf : IsEquivalenceEdge (f ≫ sheafificationFunctor)) :
    IsEquivalenceEdge (f ≫ coordRestriction i) := by
  let W : Set ((Δ[1] : SSet.{1}) ⟶ presheaves (nerve FiniteSite)) :=
    Set.ofPred fun g ↦ IsEquivalenceEdge (g ≫ coordRestriction i)
  have hSat : LocalEquivalences.IsStronglySaturated.{1, 0} W :=
    isStronglySaturated_equivalenceKernel (coordRestriction i)
      (fun {K} _ p ↦ exists_colimitDiagram_functorSimplicialSet p fun _ ↦ exists_colimitDiagram_spaces _)
      (fun {K} _ p ↦ exists_colimitDiagram_functorSimplicialSet p fun _ ↦ exists_colimitDiagram_spaces _)
      (preservesSmallColimits_coordRestriction i)
  have hSub : coveringMonos infinityTopology ⊆ W := by
    rintro g ⟨c, R, hR, rfl⟩
    exact isEquivalenceEdge_coordRestriction_of_covering i
      ⟨(isMonomorphism_iff_of_edge_eq_local (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R)))
        (edgeOfMap (monoOfSieve R)) rfl).1 (isMonomorphism_monoOfSieve R),
        c, R, hR, correspondsToSieve_monoOfSieve R⟩
  have hClose : stronglySaturatedClosure.{1, 0} (coveringMonos infinityTopology) ⊆ W :=
    (stronglySaturatedClosure_subset_iff hSat).2 hSub
  have hEqSite : siteSheaves infinityTopology = SiteSheaves.sheavesOnSite infinityTopology :=
    siteSheaves_eq_sheavesOnSite infinityTopology
  let L' : presheaves (nerve FiniteSite) ⟶ (siteSheaves infinityTopology : SSet.{1}) :=
    sheafificationFunctor ≫
      eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) hEqSite.symm)
  have hL' : IsQuasicategoryLeftAdjoint L' (siteSheaves infinityTopology).ι := by
    have : ∀ (S₁ S₂ : (presheaves (nerve FiniteSite)).Subcomplex) (h : S₁ = S₂)
        (L : presheaves (nerve FiniteSite) ⟶ (S₂ : SSet.{1})) (hL : IsQuasicategoryLeftAdjoint L S₂.ι),
        IsQuasicategoryLeftAdjoint
          (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) h.symm))
          S₁.ι := by
      rintro S _ rfl L hL; simpa using hL
    exact this _ _ hEqSite sheafificationFunctor isQuasicategoryLeftAdjoint_sheafification
  have hfL' : f ∈ invertedArrows L' := by
    have hfInv : f ∈ invertedArrows sheafificationFunctor :=
      (isIso_homMk_iff_nonempty_invStruct _).1 hf
    have : ∀ (S₁ S₂ : (presheaves (nerve FiniteSite)).Subcomplex) (h : S₁ = S₂)
        (L : presheaves (nerve FiniteSite) ⟶ (S₂ : SSet.{1})),
        f ∈ invertedArrows L →
          f ∈ invertedArrows
            (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve FiniteSite)).Subcomplex ↦ (S : SSet.{1})) h.symm)) := by
      rintro S _ rfl L h; simpa using h
    exact this _ _ hEqSite sheafificationFunctor hfInv
  rw [invertedArrows_sheafification_eq_stronglySaturatedClosure infinityTopology hL'] at hfL'
  exact hClose hfL'

/-- The sheafification unit `η_P : P ⟶ ι(L(P))` is inverted by `coordRestriction i`. -/
private theorem nonempty_iso_coordRestriction_sheafificationUnit (i : ℕ)
    (P : (presheaves (nerve FiniteSite)) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((coordRestriction i).app (op ⦋0⦌) P) ≅
      HomotopyCategory.mk ((coordRestriction i).app (op ⦋0⦌)
        ((sheafificationFunctor.app (op ⦋0⦌) P).val))) := by
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction isQuasicategoryLeftAdjoint_sheafification
  obtain ⟨η, hη⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk P))
  have hLη : IsEquivalenceEdge (SSet.yonedaEquiv.symm η.edge ≫ sheafificationFunctor) := by
    have htri := adj.left_triangle_components (HomotopyCategory.mk P)
    have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite infinityTopology).ι).Full :=
      (isFullyFaithful_fullSubcategory_ι _).ordinary.some.full
    have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite infinityTopology).ι).Faithful :=
      (isFullyFaithful_fullSubcategory_ι _).ordinary.some.faithful
    have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
    have : IsIso ((mapHomotopyCategory sheafificationFunctor).map
        (adj.unit.app (HomotopyCategory.mk P)) ≫
        adj.counit.app ((mapHomotopyCategory sheafificationFunctor).obj (HomotopyCategory.mk P))) := by
      rw [htri]; exact inferInstanceAs (IsIso (𝟙 _))
    have hIsoUnit : IsIso ((mapHomotopyCategory sheafificationFunctor).map
        (adj.unit.app (HomotopyCategory.mk P))) :=
      IsIso.of_isIso_comp_right _
        (adj.counit.app ((mapHomotopyCategory sheafificationFunctor).obj (HomotopyCategory.mk P)))
    rw [← hη, mapHomotopyCategory_map_homMk] at hIsoUnit
    have hEdgeL : (η.map sheafificationFunctor).edge =
        (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm η.edge ≫ sheafificationFunctor))).edge := by
      change sheafificationFunctor.app (op ⦋1⦌) η.edge = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    exact isIso_homMk_of_edge_eq (η.map sheafificationFunctor)
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm η.edge ≫ sheafificationFunctor)))
      hEdgeL hIsoUnit
  have hSη := isEquivalenceEdge_coordRestriction_of_invertedBy_sheafification i hLη
  have hEdgeS : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm η.edge ≫ coordRestriction i))).edge =
      (η.map (coordRestriction i)).edge := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm η.edge ≫ coordRestriction i) =
      (coordRestriction i).app (op ⦋1⦌) η.edge
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hIso : IsIso (HomotopyCategory.homMk (η.map (coordRestriction i))) :=
    isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm η.edge ≫ coordRestriction i)))
      (η.map (coordRestriction i)) hEdgeS hSη
  exact ⟨asIso (HomotopyCategory.homMk (η.map (coordRestriction i)))⟩

/-! #### Evaluating `coordRestriction i` on `kanTowerPresheaf i n` and on noninitial sheaves -/

/-- The `C₂`-equivariant Kan diagram `freeC2SkeletonDiagram n ⋙ kanReplacement` as a vertex of
`Fun(B C₂, 𝒮)`. -/
private abbrev skeletonSpaceDiagramVertex (n : ℕ) :
    ((ihom liftedClassifyingC2).obj spaces.{0}) _⦋0⦌ :=
  SSet.functionSpaceVertexEquiv liftedClassifyingC2 spaces.{0}
    (strictKanDiagramNerve (freeC2SkeletonDiagram n ⋙ kanReplacement)
      (fun _ ↦ kanComplex_kanReplacement _))

/-- Helper: uncurrying `SSet.const v : Δ[0] ⟶ (ihom A).obj B` equals `fst A Δ[0] ≫ (equiv.symm v)`. -/
private theorem uncurry_const_vertex {A B : SSet.{1}} (v : ((ihom A).obj B) _⦋0⦌) :
    uncurry (SSet.const v : (Δ[0] : SSet.{1}) ⟶ (ihom A).obj B) =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{1}) ≫
        (SSet.functionSpaceVertexEquiv A B).symm v := by
  have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hu := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
    ((SSet.functionSpaceVertexEquiv A B).symm v) (Δ[0] : SSet.{1})
  have hpt : LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
      ((SSet.functionSpaceVertexEquiv A B).symm v) =
      (SSet.const v : (Δ[0] : SSet.{1}) ⟶ (ihom A).obj B) := by
    change SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B
      ((SSet.functionSpaceVertexEquiv A B).symm v)) = _
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero]
  rw [h0, Category.id_comp, hpt] at hu
  exact hu

/-- Helper: evaluating a doubly curried morphism `Δ[1] ⟶ (ihom A).obj ((ihom B).obj C)` at
vertex `j : Fin 2` recovers the uncurried slice at `j`. -/
private theorem uncurry_curriedCylinder_vertex {A B C : SSet.{1}}
    (f : (A ⊗ B) ⊗ (Δ[1] : SSet.{1}) ⟶ C) (j : Fin 2) :
    uncurry ((SSet.functionSpaceVertexEquiv A ((ihom B).obj C)).symm
      ((curry (curry ((α_ B A (Δ[1] : SSet.{1})).inv ≫ ((β_ B A).hom ▷ (Δ[1] : SSet.{1})) ≫ f))).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))) =
      CartesianMonoidalCategory.lift (β_ B A).hom (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ f := by
  let g : (Δ[1] : SSet.{1}) ⟶ (ihom A).obj ((ihom B).obj C) :=
    curry (curry ((α_ B A (Δ[1] : SSet.{1})).inv ≫ ((β_ B A).hom ▷ (Δ[1] : SSet.{1})) ≫ f))
  let δj : (Δ[0] : SSet.{1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm j)
  let rA : A ⟶ A ⊗ (Δ[0] : SSet.{1}) :=
    CartesianMonoidalCategory.lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  have hcomp : δj ≫ g = SSet.const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :=
    SSet.const_comp _ g
  have h1 : (A ◁ δj) ≫ uncurry g =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{1}) ≫
        (SSet.functionSpaceVertexEquiv A ((ihom B).obj C)).symm
          (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
    rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]
  have h2 : (SSet.functionSpaceVertexEquiv A ((ihom B).obj C)).symm
        (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
      rA ≫ (A ◁ δj) ≫ uncurry g := by
    rw [h1, ← Category.assoc]
    simp only [rA, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  rw [h2, uncurry_natural_left, uncurry_natural_left]
  dsimp only [g]
  rw [uncurry_curry, uncurry_curry]
  simp only [← Category.assoc]
  congr 1

private theorem isoNerve_hom_app_obj {n k : ℕ}
    (y : (Δ[n] : SSet.{0}) _⦋k⦌) (m : Fin (k + 1)) :
    (((SSet.stdSimplex.isoNerve.{0} n).hom.app (op ⦋k⦌) y).obj m).down = y m := by
  have h1 := SSet.stdSimplex.isoNerve_inv_app_apply (n := n) (d := k)
    ((SSet.stdSimplex.isoNerve.{0} n).hom.app (op ⦋k⦌) y) m
  have h2 := congrArg (fun f : (Δ[n] : SSet.{0}) _⦋k⦌ ↦ f m)
    ((SSet.stdSimplex.isoNerve.{0} n).hom_inv_id_app_apply (op ⦋k⦌) y)
  exact h1.symm.trans h2

private def kanTowerStageFunctor (i n : ℕ) : FiniteSiteᵒᵖ ⥤ SSet.{0} where
  obj U := (kanTowerConeDiagram i).obj (Join.left n, U)
  map f := (kanTowerConeDiagram i).map (𝟙 (Join.left n), f)
  map_id U := (kanTowerConeDiagram i).map_id (Join.left n, U)
  map_comp f g := by rw [← (kanTowerConeDiagram i).map_comp]; congr 1

private def kanTowerConstSkel (n : ℕ) : SingleObj C2 × ℕ ⥤ SSet.{0} :=
  CategoryTheory.Prod.fst (SingleObj C2) ℕ ⋙ freeC2SkeletonDiagram n ⋙ kanReplacement

set_option maxHeartbeats 600000 in
/-- On `levelOrbit (k + i + 1)`, evaluating at `levelBasepoint (k + i + 1)` gives a strict
natural isomorphism `coordIndexFunctor i ⋙ kanTowerStageFunctor i n ≅ kanTowerConstSkel n`. -/
private def kanTowerStageIso (i n : ℕ) :
    coordIndexFunctor i ⋙ kanTowerStageFunctor i n ≅ kanTowerConstSkel n := by
  let stageFunctor := kanTowerStageFunctor i n
  let constSkel := kanTowerConstSkel n
  let evalAtBase (k : ℕ) : rawTowerObj i n (levelOrbit (k + (i + 1))) ⟶ freeC2Skeleton n :=
    { app := fun _ ↦ ↾fun α ↦ α.1 ((levelOrbitComparison (k + (i + 1))).inv.hom.hom
        (levelBasepoint (k + (i + 1))))
      naturality := fun _ _ _ ↦ rfl }
  refine NatIso.ofComponents (fun p ↦ ?_) (fun {p₁ p₂} f ↦ ?_)
  · have hfree : IsCoordFree i (levelOrbit (p.2 + (i + 1))) :=
      isCoordFree_levelOrbit i (p.2 + (i + 1)) (Nat.lt_add_left p.2 (Nat.lt_succ_self i))
    have hStage : (coordIndexFunctor i ⋙ stageFunctor).obj p =
        kanReplacement.obj (rawTowerObj i n (levelOrbit (p.2 + (i + 1)))) := by
      change (if IsCoordFree i (levelOrbit (p.2 + (i + 1))) then
        kanTowerConeObjFree i (Join.left n) (levelOrbit (p.2 + (i + 1))) else _) = _
      rw [ite_eq_left hfree]; rfl
    let evalBase : rawTowerObj i n (levelOrbit (p.2 + (i + 1))) ≅ freeC2Skeleton n :=
      NatIso.ofComponents (fun d ↦
        { hom := (evalAtBase p.2).app d
          inv := ↾fun y ↦
            ⟨fun u ↦ (freeC2SkeletonShift n
                (coordProj i (padTuple ((levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom u)))).app d y,
              fun g u ↦ by
                dsimp only
                have hcomm : (levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom
                    (((finiteSiteEquiv.functor.obj (levelOrbit (p.2 + (i + 1)))).obj.ρ g).asHom u) =
                    ((levelOrbitAction (p.2 + (i + 1))).obj.ρ g).asHom
                      ((levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom u) :=
                  ConcreteCategory.congr_hom
                    ((levelOrbitComparison (p.2 + (i + 1))).hom.hom.comm g) u
                rw [hcomm]
                have hcoord : coordProj i (padTuple (((levelOrbitAction (p.2 + (i + 1))).obj.ρ g).asHom
                    ((levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom u))) =
                    coordProj i g * coordProj i (padTuple ((levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom u)) := by
                  have hi : i < p.2 + (i + 1) := Nat.lt_add_left p.2 (Nat.lt_succ_self i)
                  simp [coordProj, padTuple, hi]; rfl
                rw [hcoord]
                apply Subtype.ext
                change (freeC2Shift (coordProj i g * _)).app d y.1 =
                  (freeC2Shift (coordProj i g)).app d ((freeC2Shift _).app d y.1)
                rw [← freeC2Shift_comp]; rfl⟩
          hom_inv_id := by
            apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext; funext u
            let v : Fin (p.2 + (i + 1)) → C2 :=
              (levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom u
            let g := padTuple v
            have hu : u = ((finiteSiteEquiv.functor.obj (levelOrbit (p.2 + (i + 1)))).obj.ρ g).asHom
                ((levelOrbitComparison (p.2 + (i + 1))).inv.hom.hom (levelBasepoint (p.2 + (i + 1)))) := by
              have hcomm : (levelOrbitComparison (p.2 + (i + 1))).inv.hom.hom
                  (((levelOrbitAction (p.2 + (i + 1))).obj.ρ g).asHom (levelBasepoint (p.2 + (i + 1)))) =
                  ((finiteSiteEquiv.functor.obj (levelOrbit (p.2 + (i + 1)))).obj.ρ g).asHom
                    ((levelOrbitComparison (p.2 + (i + 1))).inv.hom.hom (levelBasepoint (p.2 + (i + 1)))) :=
                ConcreteCategory.congr_hom ((levelOrbitComparison (p.2 + (i + 1))).inv.hom.comm g) _
              have hv : ((levelOrbitAction (p.2 + (i + 1))).obj.ρ g).asHom (levelBasepoint (p.2 + (i + 1))) = v := by
                funext m; change g m.1 * (1 : C2) = v m; simp [g, padTuple, m.2]
              rw [← hcomm, hv]
              change u = ((levelOrbitComparison _).hom ≫ (levelOrbitComparison _).inv).hom.hom u
              rw [Iso.hom_inv_id]; rfl
            change (freeC2SkeletonShift n (coordProj i g)).app d
              (α.1 ((levelOrbitComparison (p.2 + (i + 1))).inv.hom.hom (levelBasepoint (p.2 + (i + 1))))) = α.1 u
            conv_rhs => rw [hu, α.2 g]
          inv_hom_id := by
            apply ConcreteCategory.hom_ext; intro y
            have hinv : (levelOrbitComparison (p.2 + (i + 1))).hom.hom.hom
                ((levelOrbitComparison (p.2 + (i + 1))).inv.hom.hom (levelBasepoint (p.2 + (i + 1)))) =
                levelBasepoint (p.2 + (i + 1)) := by
              change ((levelOrbitComparison _).inv ≫ (levelOrbitComparison _).hom).hom.hom _ = _
              rw [Iso.inv_hom_id]; rfl
            change (freeC2SkeletonShift n (coordProj i (padTuple _))).app d y = y
            rw [hinv]
            have h1 : coordProj i (padTuple (levelBasepoint (p.2 + (i + 1)))) = 1 := by
              have hi : i < p.2 + (i + 1) := Nat.lt_add_left p.2 (Nat.lt_succ_self i)
              simp [coordProj, padTuple, levelBasepoint, hi]
            rw [h1]
            apply Subtype.ext
            change (freeC2Shift 1).app d y.1 = y.1
            rw [freeC2Shift_one]; rfl }) fun _ ↦ rfl
    exact eqToIso hStage ≪≫ kanReplacement.mapIso evalBase
  · have hfree1 : IsCoordFree i (levelOrbit (p₁.2 + (i + 1))) :=
      isCoordFree_levelOrbit i (p₁.2 + (i + 1)) (Nat.lt_add_left p₁.2 (Nat.lt_succ_self i))
    have hfree2 : IsCoordFree i (levelOrbit (p₂.2 + (i + 1))) :=
      isCoordFree_levelOrbit i (p₂.2 + (i + 1)) (Nat.lt_add_left p₂.2 (Nat.lt_succ_self i))
    dsimp only [constSkel, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
    have hraw : rawTowerRestrict i n
        (levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
          levelTranslate (p₁.2 + (i + 1)) (coordIncl i f.1)) ≫ evalAtBase p₂.2 =
        evalAtBase p₁.2 ≫ freeC2SkeletonShift n f.1 := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
      change α.1 (finitePoints.map (levelProj _ ≫ levelTranslate _ (coordIncl i f.1))
        ((levelOrbitComparison (p₂.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₂.2 + (i + 1))))) = _
      have hpt : finitePoints.map (levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)) ≫
            levelTranslate (p₁.2 + (i + 1)) (coordIncl i f.1))
            ((levelOrbitComparison (p₂.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₂.2 + (i + 1)))) =
          ((finiteSiteEquiv.functor.obj (levelOrbit (p₁.2 + (i + 1)))).obj.ρ (coordIncl i f.1)).asHom
            ((levelOrbitComparison (p₁.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₁.2 + (i + 1)))) := by
        rw [finitePoints.map_comp]
        have hnat1 := (finiteSiteEquiv.counitIso.inv.naturality
          (levelProjAction (Nat.add_le_add_right (leOfHom f.2) (i + 1)))).symm
        have h1 : finitePoints.map (levelProj (Nat.add_le_add_right (leOfHom f.2) (i + 1)))
            ((levelOrbitComparison (p₂.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₂.2 + (i + 1)))) =
            (levelOrbitComparison (p₁.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₁.2 + (i + 1))) :=
          ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat1)
            (levelBasepoint (p₂.2 + (i + 1)))
        have hnat2 := (finiteSiteEquiv.counitIso.inv.naturality
          (levelTranslateAction (p₁.2 + (i + 1)) (coordIncl i f.1))).symm
        have h2 : finitePoints.map (levelTranslate (p₁.2 + (i + 1)) (coordIncl i f.1))
            ((levelOrbitComparison (p₁.2 + (i + 1))).inv.hom.hom (levelBasepoint (p₁.2 + (i + 1)))) =
            (levelOrbitComparison (p₁.2 + (i + 1))).inv.hom.hom
              ((levelTranslateAction (p₁.2 + (i + 1)) (coordIncl i f.1)).hom.hom
                (levelBasepoint (p₁.2 + (i + 1)))) :=
          ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.hom) hnat2)
            (levelBasepoint (p₁.2 + (i + 1)))
        change finitePoints.map (levelTranslate _ _) (finitePoints.map (levelProj _) _) = _
        rw [h1, h2]
        have htr : (levelTranslateAction (p₁.2 + (i + 1)) (coordIncl i f.1)).hom.hom
            (levelBasepoint (p₁.2 + (i + 1))) =
            ((levelOrbitAction (p₁.2 + (i + 1))).obj.ρ (coordIncl i f.1)).asHom
              (levelBasepoint (p₁.2 + (i + 1))) := by
          funext m; change 1 * coordIncl i f.1 m.1 = coordIncl i f.1 m.1 * 1; rw [one_mul, mul_one]
        rw [htr]
        exact ConcreteCategory.congr_hom
          ((levelOrbitComparison (p₁.2 + (i + 1))).inv.hom.comm (coordIncl i f.1)) _
      rw [hpt, α.2 (coordIncl i f.1), coordProj_coordIncl]; rfl
    have hkan := congrArg kanReplacement.map hraw
    rw [kanReplacement.map_comp, kanReplacement.map_comp] at hkan
    have hStageMap : stageFunctor.map ((coordIndexFunctor i).map f) =
        kanTowerConeMap i ((𝟙 (Join.left n), (coordIndexFunctor i).map f) :
          (Join.left n, (coordIndexFunctor i).obj p₁) ⟶
            (Join.left n, (coordIndexFunctor i).obj p₂)) := rfl
    have hfree1' : IsCoordFree i (unop ((coordIndexFunctor i).obj p₁)) := hfree1
    rw [hStageMap]
    unfold kanTowerConeMap
    simp only [dite_eq_left hfree1', kanTowerConeMapFree]
    have hstep : rawTowerStep i (le_refl n) (levelOrbit (p₁.2 + (i + 1))) =
        𝟙 (rawTowerObj i n (levelOrbit (p₁.2 + (i + 1)))) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
      apply Subtype.ext; funext u; rfl
    have hStage1 : (coordIndexFunctor i ⋙ stageFunctor).obj p₁ =
        kanReplacement.obj (rawTowerObj i n (levelOrbit (p₁.2 + (i + 1)))) := by
      change (if IsCoordFree i (levelOrbit (p₁.2 + (i + 1))) then
        kanTowerConeObjFree i (Join.left n) (levelOrbit (p₁.2 + (i + 1))) else _) = _
      rw [ite_eq_left hfree1]; rfl
    have hStage2 : (coordIndexFunctor i ⋙ stageFunctor).obj p₂ =
        kanReplacement.obj (rawTowerObj i n (levelOrbit (p₂.2 + (i + 1)))) := by
      change (if IsCoordFree i (levelOrbit (p₂.2 + (i + 1))) then
        kanTowerConeObjFree i (Join.left n) (levelOrbit (p₂.2 + (i + 1))) else _) = _
      rw [ite_eq_left hfree2]; rfl
    change (eqToHom hStage1 ≫ kanReplacement.map
          (rawTowerStep i (le_refl n) (levelOrbit (p₁.2 + (i + 1))) ≫
            rawTowerRestrict i n (levelProj _ ≫ levelTranslate _ (coordIncl i f.1))) ≫
        eqToHom hStage2.symm) ≫ eqToHom hStage2 ≫ kanReplacement.map (evalAtBase p₂.2) =
      (eqToHom hStage1 ≫ kanReplacement.map (evalAtBase p₁.2)) ≫ kanReplacement.map (freeC2SkeletonShift n f.1)
    simp only [hstep, Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
    exact congrArg (eqToHom hStage1 ≫ ·) hkan

private theorem kanTowerPresheaf_vertexEquiv (i n : ℕ) :
    presheaves.vertexEquiv (nerve FiniteSite) (kanTowerPresheaf i n) =
      UL.map (nerveOpIso FiniteSite).inv ≫
        strictKanDiagramNerve (kanTowerStageFunctor i n)
          (fun U ↦ kanTowerConeDiagram_kanComplex i (Join.left n, U)) := by
  let nVert : (simplicialRightCone TowerIndex) _⦋0⦌ :=
    (simplicialRightConeDiagram.app TowerIndex).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))
  have hcomp : SSet.const (X := (Δ[0] : SSet.{1})) nVert ≫ towerCocone i =
      SSet.const (kanTowerPresheaf i n) :=
    SSet.const_comp nVert (towerCocone i)
  let rF : UL.obj (nerve FiniteSite).op ⟶ UL.obj (nerve FiniteSite).op ⊗ (Δ[0] : SSet.{1}) :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  have hunc : (UL.obj (nerve FiniteSite).op ◁ SSet.const nVert) ≫ uncurry (towerCocone i) =
      CartesianMonoidalCategory.fst (UL.obj (nerve FiniteSite).op) (Δ[0] : SSet.{1}) ≫
        presheaves.vertexEquiv (nerve FiniteSite) (kanTowerPresheaf i n) := by
    rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]; rfl
  have h1 : presheaves.vertexEquiv (nerve FiniteSite) (kanTowerPresheaf i n) =
      rF ≫ (UL.obj (nerve FiniteSite).op ◁ SSet.const nVert) ≫ uncurry (towerCocone i) := by
    rw [hunc, ← Category.assoc]
    simp only [rF, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  rw [h1, towerCocone, uncurry_curry]
  let stageIncl : FiniteSiteᵒᵖ ⥤ OrdinaryRightCone ℕ × FiniteSiteᵒᵖ :=
    { obj := fun U ↦ (Join.left n, U), map := fun f ↦ (𝟙 (Join.left n), f) }
  have hN : (liftedOrdinaryRightConeIso ℕ).inv.app (op ⦋0⦌) nVert =
      ULift.up (ComposableArrows.mk₀ (Join.left n) : (nerve (OrdinaryRightCone ℕ)) _⦋0⦌) := by
    let n0 : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm n)
    have hb := ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftedOrdinaryRightConeIso_base ℕ) (op ⦋0⦌)) n0
    have hinv := congrArg ((liftedOrdinaryRightConeIso ℕ).inv.app (op ⦋0⦌)) hb.symm
    exact hinv.trans ((liftedOrdinaryRightConeIso ℕ).hom_inv_id_app_apply (op ⦋0⦌) _)
  have hpre : rF ≫
      (UL.obj (nerve FiniteSite).op ◁ SSet.const nVert) ≫
      (β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
      ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) ≫
      (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve FiniteSiteᵒᵖ)).inv ≫
      UL.map (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ) =
      UL.map (nerveOpIso FiniteSite).inv ≫ UL.map (nerveMap stageIncl) := by
    have hfirst : rF ≫
        (UL.obj (nerve FiniteSite).op ◁ SSet.const nVert) ≫
        (β_ (UL.obj (nerve FiniteSite).op) (simplicialRightCone TowerIndex)).hom ≫
        ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso FiniteSite).inv) =
        UL.map (nerveOpIso FiniteSite).inv ≫
          CartesianMonoidalCategory.lift
            (SSet.const (ULift.up (ComposableArrows.mk₀ (Join.left n) :
              (nerve (OrdinaryRightCone ℕ)) _⦋0⦌)))
            (𝟙 (UL.obj (nerve FiniteSiteᵒᵖ))) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      apply Prod.ext
      · let pt0 : (Δ[0] : SSet.{1}).obj d :=
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app d x
        change ((liftedOrdinaryRightConeIso ℕ).inv.app d)
          ((SSet.const (X := (Δ[0] : SSet.{1})) nVert).app d pt0) =
          (SSet.const (X := (Δ[0] : SSet.{1}))
            (ULift.up (ComposableArrows.mk₀ (Join.left n) :
              (nerve (OrdinaryRightCone ℕ)) _⦋0⦌))).app d pt0
        have hsc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (SSet.const_comp (X := (Δ[0] : SSet.{1})) nVert
            (liftedOrdinaryRightConeIso ℕ).inv) d) pt0
        rw [hN] at hsc
        exact hsc
      · rfl
    have hfirst' := reassoc_of% hfirst
    rw [hfirst']
    congr 1
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    change (nerveProdComparison (OrdinaryRightCone ℕ) FiniteSiteᵒᵖ).app d _ = _
    rw [nerveProdComparison_app]
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Prod.ext <;> rfl)
  have hpre' := reassoc_of% hpre
  rw [hpre', strictKanDiagramNerve_restrict]
  rfl

private def constTowerDiagram (n : ℕ) : liftedClassifyingC2 ⟶ (ihom TowerIndex).obj spaces.{0} :=
  curry (CartesianMonoidalCategory.snd TowerIndex liftedClassifyingC2 ≫
    strictKanDiagramNerve (freeC2SkeletonDiagram n ⋙ kanReplacement)
      (fun _ ↦ kanComplex_kanReplacement _))

private def restrTowerDiagram (i n : ℕ) : liftedClassifyingC2 ⟶ (ihom TowerIndex).obj spaces.{0} :=
  (SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})).symm
    (((pre (coordIndexMap i)).app spaces.{0} ≫
      curry (curry ((α_ TowerIndex liftedClassifyingC2 _).inv ≫
        ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) ≫
        (ihom.ev (liftedClassifyingC2 ⊗ TowerIndex)).app spaces.{0}))).app (op ⦋0⦌)
      (kanTowerPresheaf i n))

private theorem uncurry_restrTowerDiagram (i n : ℕ) :
    uncurry (restrTowerDiagram i n) =
      (β_ TowerIndex liftedClassifyingC2).hom ≫ coordIndexMap i ≫
        presheaves.vertexEquiv (nerve FiniteSite) (kanTowerPresheaf i n) := by
  dsimp only [restrTowerDiagram]
  let F : presheaves (nerve FiniteSite) ⟶
      (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) :=
    (pre (coordIndexMap i)).app spaces.{0} ≫
      curry (curry ((α_ TowerIndex liftedClassifyingC2 _).inv ≫
        ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) ≫
        (ihom.ev (liftedClassifyingC2 ⊗ TowerIndex)).app spaces.{0}))
  let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  have hcomp : SSet.const (X := (Δ[0] : SSet.{1})) (kanTowerPresheaf i n) ≫ F =
      SSet.const (F.app (op ⦋0⦌) (kanTowerPresheaf i n)) :=
    SSet.const_comp _ F
  have h1 : (SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) (kanTowerPresheaf i n)) =
      rB ≫ (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (kanTowerPresheaf i n)) ≫ uncurry F := by
    have hu : (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (kanTowerPresheaf i n)) ≫ uncurry F =
        CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫
          (SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) (kanTowerPresheaf i n)) := by
      rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]
    rw [hu, ← Category.assoc]
    simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  change uncurry ((SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) (kanTowerPresheaf i n))) = _
  rw [h1, uncurry_natural_left, uncurry_natural_left]
  dsimp only [F]
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
  let v₀ := ((pre (coordIndexMap i)).app spaces.{0}).app (op ⦋0⦌) (kanTowerPresheaf i n)
  have hv₀ : (SSet.functionSpaceVertexEquiv (liftedClassifyingC2 ⊗ TowerIndex) spaces.{0}).symm v₀ =
      coordIndexMap i ≫ presheaves.vertexEquiv (nerve FiniteSite) (kanTowerPresheaf i n) := by
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre]
    dsimp only [v₀]; congr 1
    exact (Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv _ _) (kanTowerPresheaf i n)).symm
  have hMove : TowerIndex ◁ rB ≫
      TowerIndex ◁ liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (kanTowerPresheaf i n) ≫
      TowerIndex ◁ liftedClassifyingC2 ◁ (pre (coordIndexMap i)).app spaces.{0} ≫
      (α_ TowerIndex liftedClassifyingC2 _).inv ≫
      ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) =
      ((β_ TowerIndex liftedClassifyingC2).hom ≫
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) ≫
      ((liftedClassifyingC2 ⊗ TowerIndex) ◁ SSet.const (X := (Δ[0] : SSet.{1})) v₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [rB, CartesianMonoidalCategory.lift_fst]
    · simp [rB, v₀, SSet.comp_const, SSet.const_comp]; rfl
  have hMove' := reassoc_of% hMove
  rw [hMove', ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
    uncurry_const_vertex, hv₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private def kanTowerCylObj (i n : ℕ) (x : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2)) : SSet.{0} :=
  if x.2.down = 0 then (kanTowerConstSkel n).obj x.1
  else (coordIndexFunctor i ⋙ kanTowerStageFunctor i n).obj x.1

private def kanTowerCylMapAux (i n : ℕ) {x y : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2)}
    (f : x ⟶ y) : kanTowerCylObj i n x ⟶ kanTowerCylObj i n y :=
  if hx : x.2.down = 0 then
    if hy : y.2.down = 0 then
      eqToHom (ite_eq_left hx) ≫ (kanTowerConstSkel n).map f.1 ≫ eqToHom (ite_eq_left hy).symm
    else
      eqToHom (ite_eq_left hx) ≫ (kanTowerConstSkel n).map f.1 ≫
        (kanTowerStageIso i n).inv.app y.1 ≫ eqToHom (ite_eq_right hy).symm
  else
    if hy : y.2.down = 0 then
      False.elim (by
        have hFin2Ne : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
        have hle : x.2.down ≤ y.2.down := f.2.down.down
        rw [hFin2Ne _ hx, hy] at hle; exact absurd hle (by decide))
    else
      eqToHom (ite_eq_right hx) ≫
        (coordIndexFunctor i ⋙ kanTowerStageFunctor i n).map f.1 ≫ eqToHom (ite_eq_right hy).symm

private def kanTowerCylFunctor (i n : ℕ) : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2) ⥤ SSet.{0} where
  obj := kanTowerCylObj i n
  map := kanTowerCylMapAux i n
  map_id x := by
    dsimp only [kanTowerCylMapAux]
    by_cases hx : x.2.down = 0
    · simp only [dite_eq_left hx]
      change eqToHom _ ≫ (kanTowerConstSkel n).map (𝟙 x.1) ≫ eqToHom _ = 𝟙 _
      rw [(kanTowerConstSkel n).map_id]; simp
    · simp only [dite_eq_right hx]
      change eqToHom _ ≫ (coordIndexFunctor i ⋙ kanTowerStageFunctor i n).map (𝟙 x.1) ≫ eqToHom _ = 𝟙 _
      rw [(coordIndexFunctor i ⋙ kanTowerStageFunctor i n).map_id]; simp
  map_comp {x y z} f g := by
    have hFin2Ne : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    dsimp only [kanTowerCylMapAux]
    by_cases hx : x.2.down = 0
    · by_cases hy : y.2.down = 0
      · by_cases hz : z.2.down = 0
        · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
          change eqToHom _ ≫ (kanTowerConstSkel n).map (f.1 ≫ g.1) ≫ eqToHom _ = _
          rw [(kanTowerConstSkel n).map_comp]; simp
        · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_right hz]
          change eqToHom _ ≫ (kanTowerConstSkel n).map (f.1 ≫ g.1) ≫
            (kanTowerStageIso i n).inv.app z.1 ≫ eqToHom _ = _
          rw [(kanTowerConstSkel n).map_comp]; simp
      · by_cases hz : z.2.down = 0
        · exfalso
          have hle : y.2.down ≤ z.2.down := g.2.down.down
          rw [hFin2Ne _ hy, hz] at hle; exact absurd hle (by decide)
        · simp only [dite_eq_left hx, dite_eq_right hy, dite_eq_right hz]
          change eqToHom _ ≫ (kanTowerConstSkel n).map (f.1 ≫ g.1) ≫
            (kanTowerStageIso i n).inv.app z.1 ≫ eqToHom _ = _
          rw [(kanTowerConstSkel n).map_comp]; simp
    · by_cases hy : y.2.down = 0
      · exfalso
        have hle : x.2.down ≤ y.2.down := f.2.down.down
        rw [hFin2Ne _ hx, hy] at hle; exact absurd hle (by decide)
      · by_cases hz : z.2.down = 0
        · exfalso
          have hle : y.2.down ≤ z.2.down := g.2.down.down
          rw [hFin2Ne _ hy, hz] at hle; exact absurd hle (by decide)
        · simp only [dite_eq_right hx, dite_eq_right hy, dite_eq_right hz]
          change eqToHom _ ≫ (coordIndexFunctor i ⋙ kanTowerStageFunctor i n).map (f.1 ≫ g.1) ≫ eqToHom _ = _
          rw [(coordIndexFunctor i ⋙ kanTowerStageFunctor i n).map_comp]; simp

private theorem kanTowerCylFunctor_kanComplex (i n : ℕ)
    (x : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2)) :
    ((kanTowerCylFunctor i n).obj x).KanComplex := by
  dsimp only [kanTowerCylFunctor, kanTowerCylObj]
  split_ifs
  · exact kanComplex_kanReplacement _
  · exact kanTowerConeDiagram_kanComplex i (Join.left n, (coordIndexFunctor i).obj x.1)

private def kanTowerCylBase (i n : ℕ) :
    (liftedClassifyingC2 ⊗ TowerIndex) ⊗ (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
    (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
      UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
    (uliftProdIso _ _).inv ≫
    UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))) ≫
    strictKanDiagramNerve (kanTowerCylFunctor i n) (kanTowerCylFunctor_kanComplex i n)

private def kanTowerCylMap (i n : ℕ) :
    (Δ[1] : SSet.{1}) ⟶ (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) :=
  curry (curry ((α_ TowerIndex liftedClassifyingC2 (Δ[1] : SSet.{1})).inv ≫
    ((β_ TowerIndex liftedClassifyingC2).hom ▷ (Δ[1] : SSet.{1})) ≫ kanTowerCylBase i n))

private theorem isEquivalenceEdge_of_isIso_edgeOfMap {X : SSet.{1}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{1}) ⟶ X)
    (hf : IsIso (HomotopyCategory.homMk (edgeOfMap f))) :
    IsEquivalenceEdge f :=
  isIso_homMk_of_edge_eq (edgeOfMap f) (Edge.mk' (SSet.yonedaEquiv f)) rfl hf

private theorem nonempty_iso_edgeVertex_of_isEquivalenceEdge {X : SSet.{1}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{1}) ⟶ X)
    (hf : IsEquivalenceEdge f) :
    Nonempty (HomotopyCategory.mk (edgeVertex f 0) ≅ HomotopyCategory.mk (edgeVertex f 1)) := by
  have hIso : IsIso (HomotopyCategory.homMk (edgeOfMap f)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv f)) (edgeOfMap f) rfl hf
  exact ⟨asIso (HomotopyCategory.homMk (edgeOfMap f))⟩

set_option maxHeartbeats 600000 in
private theorem isEquivalenceEdge_kanTowerCylMap (i n : ℕ) :
    IsEquivalenceEdge (kanTowerCylMap i n) := by
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  rw [isEquivalenceEdge_iff_pointwise]
  intro k
  have hEval : CartesianMonoidalCategory.lift (SSet.const k) (𝟙 (Δ[1] : SSet.{1})) ≫
        uncurry (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{1})) ≫
          uncurry (kanTowerCylMap i n)) =
      CartesianMonoidalCategory.lift (SSet.const (v, k)) (𝟙 (Δ[1] : SSet.{1})) ≫
        kanTowerCylBase i n := by
    dsimp only [kanTowerCylMap]
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    congr 1
  let p : SingleObj C2 × ℕ := (SingleObj.star C2, nerveEquiv k.down)
  let : ((kanTowerConstSkel n).obj p).KanComplex := kanComplex_kanReplacement _
  let : ((coordIndexFunctor i ⋙ kanTowerStageFunctor i n).obj p).KanComplex :=
    kanTowerConeDiagram_kanComplex i (Join.left n, (coordIndexFunctor i).obj p)
  have hIsIso : IsIso (HomotopyCategory.homMk (edgeOfMap
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫
        uncurry (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
          uncurry (kanTowerCylMap i n))))) := by
    have hv : v = classifyingC2Star := classifyingC2Star_unique v
    let mor : (p, ULift.up (0 : Fin 2)) ⟶ (p, ULift.up (1 : Fin 2)) :=
      (𝟙 p, ULift.up (PLift.up (by decide : (0 : Fin 2) ≤ 1)))
    have hEdge : (edgeOfMap (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫
        uncurry (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
          uncurry (kanTowerCylMap i n)))).edge =
        (spacesEdge (X := (kanTowerConstSkel n).obj p)
          (Y := (coordIndexFunctor i ⋙ kanTowerStageFunctor i n).obj p)
          ((kanTowerStageIso i n).inv.app p)).edge := by
      change (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫
          uncurry (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
            uncurry (kanTowerCylMap i n))).app (op ⦋1⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
      rw [hEval]
      have hStep : ((CartesianMonoidalCategory.lift (SSet.const (v, k)) (𝟙 (Δ[1] : SSet.{1})) ≫
          ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
          (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
            UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
          (uliftProdIso _ _).inv ≫
          UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2)))).app (op ⦋1⦌))
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          ULift.up (ComposableArrows.mk₁ mor) := by
        subst hv
        apply ULift.ext
        change (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))).app (op ⦋1⦌)
          ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋1⦌) _, _) = _
        rw [nerveProdComparison_app, nerveProdComparison_app]
        refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
        · apply Prod.ext
          · fin_cases j <;> exact Prod.ext rfl rfl
          · apply ULift.ext
            fin_cases j
            · exact isoNerve_hom_app_obj (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0
            · exact isoNerve_hom_app_obj (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 1
        · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hj0
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · exact Subsingleton.elim _ _
          · exact Subsingleton.elim _ _
      have hApply : (CartesianMonoidalCategory.lift (SSet.const (v, k)) (𝟙 (Δ[1] : SSet.{1})) ≫
          kanTowerCylBase i n).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (strictKanDiagramNerve (kanTowerCylFunctor i n) (kanTowerCylFunctor_kanComplex i n)).app
            (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ mor)) := by
        change (strictKanDiagramNerve (kanTowerCylFunctor i n)
          (kanTowerCylFunctor_kanComplex i n)).app (op ⦋1⦌) _ = _
        exact congrArg ((strictKanDiagramNerve (kanTowerCylFunctor i n)
          (kanTowerCylFunctor_kanComplex i n)).app (op ⦋1⦌)) hStep
      rw [hApply, strictKanDiagramNerve_edge_eq_spacesEdge
        (kanTowerCylFunctor i n) (kanTowerCylFunctor_kanComplex i n) mor]
      have hMap : (kanTowerCylFunctor i n).map mor = (kanTowerStageIso i n).inv.app p := by
        change eqToHom _ ≫ (kanTowerConstSkel n).map (𝟙 p) ≫
          (kanTowerStageIso i n).inv.app p ≫ eqToHom _ = (kanTowerStageIso i n).inv.app p
        simp [(kanTowerConstSkel n).map_id]
      rw [hMap]
    have : IsIso (HomotopyCategory.homMk (spacesEdge ((kanTowerStageIso i n).inv.app p))) :=
      isIso_homMk_spacesEdge ((kanTowerStageIso i n).inv.app p)
        (simplicialGeometricWeakEquivalences.of_isIso ((kanTowerStageIso i n).inv.app p))
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm this
  exact isEquivalenceEdge_of_isIso_edgeOfMap _ hIsIso

private def kanTowerCylIncl (j : Fin 2) :
    SingleObj C2 × ℕ ⥤ (SingleObj C2 × ℕ) × ULift.{0} (Fin 2) :=
  Functor.prod' (CategoryTheory.Functor.id (SingleObj C2 × ℕ))
    ((Functor.const (SingleObj C2 × ℕ)).obj (ULift.up j))

private theorem kanTowerCyl_liftIncl (j : Fin 2) :
    CartesianMonoidalCategory.lift (β_ TowerIndex liftedClassifyingC2).hom
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
      (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
        UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
      (uliftProdIso _ _).inv ≫
      UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))) =
    (β_ TowerIndex liftedClassifyingC2).hom ≫
      (uliftProdIso classifyingC2 (nerve ℕ)).inv ≫
      UL.map (nerveProdComparison (SingleObj C2) ℕ ≫ nerveMap (kanTowerCylIncl j)) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  rcases d with ⟨⟨k⟩⟩
  apply ULift.ext
  change (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))).app (op ⦋k⦌) _ = _
  rw [nerveProdComparison_app]
  refine ComposableArrows.ext (fun m ↦ ?_) (fun m hm ↦ ?_)
  · apply Prod.ext
    · rfl
    · apply ULift.ext
      exact isoNerve_hom_app_obj _ m
  · apply Prod.ext
    · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · exact Subsingleton.elim _ _

private theorem edgeVertex_kanTowerCylMap_zero (i n : ℕ) :
    edgeVertex (kanTowerCylMap i n) 0 =
      SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
        (constTowerDiagram n) := by
  apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  have hV := uncurry_curriedCylinder_vertex (kanTowerCylBase i n) (0 : Fin 2)
  change uncurry ((SSet.functionSpaceVertexEquiv _ _).symm
    ((kanTowerCylMap i n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
  dsimp only [kanTowerCylMap]
  rw [hV]
  dsimp only [constTowerDiagram, kanTowerCylBase]
  rw [uncurry_curry]
  have hL0 := reassoc_of% (kanTowerCyl_liftIncl 0)
  rw [hL0, Functor.map_comp, Category.assoc, strictKanDiagramNerve_restrict]
  have hEq0 : kanTowerCylIncl 0 ⋙ kanTowerCylFunctor i n = kanTowerConstSkel n := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      dsimp [kanTowerCylIncl, kanTowerCylFunctor, kanTowerCylMapAux])
  have hRestr0 : strictKanDiagramNerve (kanTowerCylIncl 0 ⋙ kanTowerCylFunctor i n)
        (fun x ↦ kanTowerCylFunctor_kanComplex i n ((kanTowerCylIncl 0).obj x)) =
      UL.map (nerveMap (CategoryTheory.Prod.fst (SingleObj C2) ℕ)) ≫
        strictKanDiagramNerve (freeC2SkeletonDiagram n ⋙ kanReplacement)
          (fun _ ↦ kanComplex_kanReplacement _) :=
    (strictKanDiagramNerve_congr _ _ hEq0).trans (strictKanDiagramNerve_restrict _ _ _).symm
  rw [hRestr0, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  apply ULift.ext
  change (nerveMap (CategoryTheory.Prod.fst (SingleObj C2) ℕ)).app d
      ((nerveProdComparison (SingleObj C2) ℕ).app d _) = _
  rw [nerveProdComparison_app]
  refine ComposableArrows.ext (fun _ ↦ rfl)
    (fun _ _ ↦ by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

private theorem edgeVertex_kanTowerCylMap_one (i n : ℕ) :
    edgeVertex (kanTowerCylMap i n) 1 =
      SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
        (restrTowerDiagram i n) := by
  apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  have hV := uncurry_curriedCylinder_vertex (kanTowerCylBase i n) (1 : Fin 2)
  change uncurry ((SSet.functionSpaceVertexEquiv _ _).symm
    ((kanTowerCylMap i n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
  dsimp only [kanTowerCylMap]
  rw [hV]
  dsimp only [kanTowerCylBase]
  have hL1 := reassoc_of% (kanTowerCyl_liftIncl 1)
  rw [hL1, Functor.map_comp, Category.assoc, strictKanDiagramNerve_restrict]
  have hEq1 : kanTowerCylIncl 1 ⋙ kanTowerCylFunctor i n =
      coordIndexFunctor i ⋙ kanTowerStageFunctor i n := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      dsimp [kanTowerCylIncl, kanTowerCylFunctor, kanTowerCylMapAux])
  have hRestr1 : strictKanDiagramNerve (kanTowerCylIncl 1 ⋙ kanTowerCylFunctor i n)
        (fun x ↦ kanTowerCylFunctor_kanComplex i n ((kanTowerCylIncl 1).obj x)) =
      UL.map (nerveMap (coordIndexFunctor i)) ≫
        strictKanDiagramNerve (kanTowerStageFunctor i n)
          (fun U ↦ kanTowerConeDiagram_kanComplex i (Join.left n, U)) :=
    (strictKanDiagramNerve_congr _ _ hEq1).trans (strictKanDiagramNerve_restrict _ _ _).symm
  rw [hRestr1]
  rw [uncurry_restrTowerDiagram i n, kanTowerPresheaf_vertexEquiv i n, coordIndexMap]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (UL.map (nerveOpIso FiniteSite).hom), ← Functor.map_comp,
    Iso.hom_inv_id, UL.map_id, Category.id_comp]

/-- Natural isomorphism between the constant `ℕ`-tower at `freeC2SkeletonDiagram n ⋙ kanReplacement`
and the coordinate-restricted stage `kanTowerPresheaf i n`. -/
private theorem nonempty_iso_constTower_restrTower (i n : ℕ) :
    Nonempty (HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
          (constTowerDiagram n)) ≅
      HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
          (restrTowerDiagram i n))) := by
  obtain ⟨e⟩ := nonempty_iso_edgeVertex_of_isEquivalenceEdge (kanTowerCylMap i n)
    (isEquivalenceEdge_kanTowerCylMap i n)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (edgeVertex_kanTowerCylMap_zero i n).symm) ≪≫
    e ≪≫
    eqToIso (congrArg HomotopyCategory.mk (edgeVertex_kanTowerCylMap_one i n))⟩

set_option maxHeartbeats 1000000 in
/-- `spaceColimitFunctor TowerIndex` applied to the constant `ℕ`-tower `constTowerDiagram n`
recovers `skeletonSpaceDiagramVertex n` in `Fun(B C₂, 𝒮).HomotopyCategory`. -/
private theorem nonempty_iso_colimit_constTower (n : ℕ) :
    Nonempty (HomotopyCategory.mk (skeletonSpaceDiagramVertex n) ≅
      HomotopyCategory.mk (((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app
        (op ⦋0⦌) (SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
          (constTowerDiagram n)))) := by
  let constFun : liftedClassifyingC2 ⟶ (ihom TowerIndex).obj spaces.{0} := constTowerDiagram n
  let k0 : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm 0)
  let colMap : (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) ⟶
      (ihom liftedClassifyingC2).obj spaces.{0} :=
    (ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)
  -- The `k = 0` leg of `spaceColimitCone TowerIndex` gives a natural edge `evalAtVertex k0 ⟶ spaceColimitFunctor TowerIndex`.
  let coneLegEdge : (Δ[1] : SSet.{1}) ⟶
      (ihom ((ihom TowerIndex).obj spaces.{0})).obj spaces.{0} :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k0) ≫ spaceColimitCone TowerIndex
  let compEdge : (Δ[1] : SSet.{1}) ⟶ (ihom liftedClassifyingC2).obj spaces.{0} :=
    curry ((constFun ▷ (Δ[1] : SSet.{1})) ≫ uncurry coneLegEdge)
  have hCompIso : IsEquivalenceEdge compEdge := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    -- At `v`, `compEdge` is the `k = 0` leg of the colimit cone of the constant `ℕ`-diagram at
    -- `K := kanReplacement.obj (freeC2Skeleton n)`.
    let K : SSet.{0} := kanReplacement.obj (freeC2Skeleton n)
    let : K.KanComplex := kanComplex_kanReplacement _
    let constN : ℕ ⥤ SSet.{0} := (Functor.const ℕ).obj K
    let constCocone : Cocone constN :=
      { pt := K
        ι := { app := fun _ ↦ 𝟙 K, naturality := fun _ _ _ ↦ by simp [constN] } }
    have hDescIso : IsIso (colimit.desc constN constCocone) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
      · intro x y hxy
        let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
        let hc := isColimitOfPreserves ev (colimit.isColimit constN)
        obtain ⟨n₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
        obtain ⟨n₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
        let m := max n₁ n₂
        have h1 := (ConcreteCategory.congr_hom
          (NatTrans.congr_app (colimit.w constN (homOfLE (le_max_left n₁ n₂))) d) a₁).symm
        have h2 := (ConcreteCategory.congr_hom
          (NatTrans.congr_app (colimit.w constN (homOfLE (le_max_right n₁ n₂))) d) a₂).symm
        have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc constCocone n₁) d) a₁
        have hR := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc constCocone n₂) d) a₂
        have hab : a₁ = a₂ := hL.symm.trans (hxy.trans hR)
        subst hab
        exact h1.trans h2.symm
      · intro a
        exact ⟨(colimit.ι constN 0).app d a,
          ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc constCocone 0) d) a⟩
    let rCone : simplicialRightCone TowerIndex ⟶ spaces.{0} :=
      strictKanCoconeNerve constCocone (fun _ ↦ kanComplex_kanReplacement _)
        (kanComplex_kanReplacement _)
    have hConstFunApp : constFun.app (op ⦋0⦌) v =
        SSet.functionSpaceVertexEquiv TowerIndex spaces.{0}
          (strictKanDiagramNerve constN (fun _ ↦ kanComplex_kanReplacement _)) := by
      apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply]
      let rT : TowerIndex ⟶ TowerIndex ⊗ (Δ[0] : SSet.{1}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      have h1 : (TowerIndex ◁ SSet.const v) ≫ uncurry constFun =
          CartesianMonoidalCategory.fst TowerIndex (Δ[0] : SSet.{1}) ≫
            (SSet.functionSpaceVertexEquiv TowerIndex spaces.{0}).symm (constFun.app (op ⦋0⦌) v) := by
        rw [← uncurry_natural_left, SSet.const_comp, uncurry_const_vertex]
      have h2 : (SSet.functionSpaceVertexEquiv TowerIndex spaces.{0}).symm (constFun.app (op ⦋0⦌) v) =
          rT ≫ (TowerIndex ◁ SSet.const v) ≫ uncurry constFun := by
        rw [h1, ← Category.assoc]
        simp only [rT, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      rw [h2]
      dsimp only [constFun, constTowerDiagram]
      rw [uncurry_curry]
      have h3 : rT ≫ (TowerIndex ◁ SSet.const v) ≫
          CartesianMonoidalCategory.snd TowerIndex liftedClassifyingC2 = SSet.const v := by
        rw [CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
        simp [SSet.const_app]
      have h3' := reassoc_of% h3
      rw [h3']
      let cStar : ℕ ⥤ SingleObj C2 := (Functor.const ℕ).obj (SingleObj.star C2)
      have hcStarEq : cStar ⋙ freeC2SkeletonDiagram n ⋙ kanReplacement = constN := by
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
          change kanReplacement.map (freeC2SkeletonShift n 1) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          have h1 : freeC2SkeletonShift n (1 : C2) = 𝟙 _ := by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
            apply Subtype.ext; change (freeC2Shift 1).app d y.1 = y.1; rw [freeC2Shift_one]; rfl
          simp [h1])
      have hConstMap : SSet.const v = UL.map (nerveMap cStar) := by
        rw [classifyingC2Star_unique v]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hConstMap, strictKanDiagramNerve_restrict]
      have hCongr : ∀ (F G : ℕ ⥤ SSet.{0}) (h : F = G)
          (hF : ∀ x, (F.obj x).KanComplex) (hG : ∀ x, (G.obj x).KanComplex),
          strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
        rintro F _ rfl _ _; rfl
      exact hCongr _ _ hcStarEq _ _
    let qCone : simplicialRightCone TowerIndex ⟶ spaces.{0} :=
      spaceColimitCone TowerIndex ≫ evalAtVertex (constFun.app (op ⦋0⦌) v) spaces.{0}
    have hColConst : IsColimitDiagram rCone :=
      isColimitDiagram_strictKanCoconeNerve_of_geometric constCocone _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
    have hBaseEq : simplicialRightConeDiagram.app TowerIndex ≫ qCone =
        simplicialRightConeDiagram.app TowerIndex ≫ rCone := by
      dsimp only [qCone, rCone]
      rw [hConstFunApp, strictKanCoconeNerve_base]
      exact (spaceColimitFunctor_vertex (I := TowerIndex)
        (strictKanDiagramNerve constN (fun _ ↦ kanComplex_kanReplacement _))).1
    have hColOther : IsColimitDiagram qCone := by
      dsimp only [qCone]
      rw [hConstFunApp]
      exact (spaceColimitFunctor_vertex (I := TowerIndex)
        (strictKanDiagramNerve constN (fun _ ↦ kanComplex_kanReplacement _))).2.1
    have hLegId : IsIso (HomotopyCategory.homMk (colimitConeLeg rCone k0)) := by
      have hEdge : (colimitConeLeg rCone k0).edge = (spacesEdge (𝟙 K)).edge := by
        rw [colimitConeLeg_edge]
        change ((simplicialJoinStdIso 0 0).inv ≫
          simplicialRightConeFunctor.map (SSet.const k0) ≫
          (liftedOrdinaryRightConeIso ℕ).inv ≫
          strictKanDiagramNerve (coconeExtendToRightCone constCocone) _).app (op ⦋1⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
        have hMor : ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k0) ≫
            (liftedOrdinaryRightConeIso ℕ).inv).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            ULift.up (ComposableArrows.mk₁ (Join.edge (0 : ℕ) (ULift.up 0))) := by
          let lhsMap : (Δ[1] : SSet.{1}) ⟶ UL.obj (nerve (OrdinaryRightCone ℕ)) :=
            (simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (SSet.const k0) ≫
              (liftedOrdinaryRightConeIso ℕ).inv
          change lhsMap.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
          have h0 : edgeVertex lhsMap 0 =
              ULift.up (ComposableArrows.mk₀ (Join.left (0 : ℕ))) := by
            apply (ConcreteCategory.bijective_of_isIso ((liftedOrdinaryRightConeIso ℕ).hom.app (op ⦋0⦌))).1
            change ((lhsMap ≫ (liftedOrdinaryRightConeIso ℕ).hom).app (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm 0) = _
            have hLhs : lhsMap ≫ (liftedOrdinaryRightConeIso ℕ).hom =
                (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k0) := by
              simp [lhsMap]
            have hRhs : ((liftedOrdinaryRightConeIso ℕ).hom.app (op ⦋0⦌))
                (ULift.up (ComposableArrows.mk₀ (Join.left (0 : ℕ)))) =
                (simplicialRightConeDiagram.app TowerIndex).app (op ⦋0⦌) k0 := by
              have hb := ConcreteCategory.congr_hom
                (NatTrans.congr_app (liftedOrdinaryRightConeIso_base ℕ) (op ⦋0⦌)) k0
              exact hb
            rw [hLhs, hRhs]
            have h0Inl : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
              rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
                Category.comp_id, simplicialJoinStdIso_inl]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
            change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
              (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k0)) = _
            rw [← Category.assoc, h0Inl, simplicialJoinInl_comp_rightConeMap (SSet.const k0),
              SSet.const_comp, SSet.yonedaEquiv_const]
            rfl
          have h1 : edgeVertex lhsMap 1 =
              ULift.up (ComposableArrows.mk₀ (OrdinaryRightCone.apex ℕ)) := by
            apply (ConcreteCategory.bijective_of_isIso ((liftedOrdinaryRightConeIso ℕ).hom.app (op ⦋0⦌))).1
            change ((lhsMap ≫ (liftedOrdinaryRightConeIso ℕ).hom).app (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm 1) = _
            have hLhs : lhsMap ≫ (liftedOrdinaryRightConeIso ℕ).hom =
                (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k0) := by
              simp [lhsMap]
            have h1Inr : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialRightConePoint.app (Δ[0] : SSet.{1}) := by
              rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
                Category.comp_id]
              change SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
                simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom
              rw [simplicialJoinStdIso_inr]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
            have hRhs : ((liftedOrdinaryRightConeIso ℕ).hom.app (op ⦋0⦌))
                (ULift.up (ComposableArrows.mk₀ (OrdinaryRightCone.apex ℕ))) =
                simplicialRightConeVertex TowerIndex :=
              liftedOrdinaryRightConeIso_hom_apex ℕ
            rw [hLhs, hRhs]
            change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
              (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k0)) = _
            rw [← Category.assoc, h1Inr, simplicialJoinInr_comp_rightConeMap (SSet.const k0)]
            rfl
          apply ULift.ext
          let s : ComposableArrows (OrdinaryRightCone ℕ) 1 :=
            (lhsMap.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down
          have hs0 : s.obj 0 = Join.left (0 : ℕ) := by
            have hd := congrArg (fun z : ULift.{1} (ComposableArrows (OrdinaryRightCone ℕ) 0) ↦ z.down.obj 0)
              ((edge_δ_one lhsMap).trans h0)
            exact hd
          have hs1 : s.obj 1 = OrdinaryRightCone.apex ℕ := by
            have hd := congrArg (fun z : ULift.{1} (ComposableArrows (OrdinaryRightCone ℕ) 0) ↦ z.down.obj 0)
              ((edge_δ_zero lhsMap).trans h1)
            exact hd
          refine ComposableArrows.ext₁ hs0 hs1 ?_
          have hsub : ∀ {a b : OrdinaryRightCone ℕ},
              a = Join.left (0 : ℕ) → b = OrdinaryRightCone.apex ℕ → Subsingleton (a ⟶ b) := by
            rintro _ _ rfl rfl; infer_instance
          exact (hsub hs0 hs1).elim _ _
        change (strictKanDiagramNerve (coconeExtendToRightCone constCocone) _).app (op ⦋1⦌)
            (((simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (SSet.const k0) ≫
              (liftedOrdinaryRightConeIso ℕ).inv).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
        rw [hMor, strictKanDiagramNerve_edge_eq_spacesEdge]
        rfl
      have : IsIso (HomotopyCategory.homMk (spacesEdge (𝟙 K))) :=
        isIso_homMk_spacesEdge (𝟙 K) (simplicialGeometricWeakEquivalences.of_isIso (𝟙 K))
      exact isIso_homMk_of_edge_eq _ _ hEdge.symm this
    -- Compare the `k0` legs of `qCone` and `rCone` via an isomorphism in `simplicialUndercategory`.
    have hLegOther : IsIso (HomotopyCategory.homMk (colimitConeLeg qCone k0)) := by
      let b := simplicialRightConeDiagram.app TowerIndex ≫ rCone
      let : (simplicialUndercategory b).Quasicategory := quasicategory_simplicialUndercategory b
      let eU := simplicialUndercategoryVertexEquiv b
      let xU := eU.symm ⟨qCone, hBaseEq⟩
      let yU := eU.symm ⟨rCone, rfl⟩
      have hxU : IsInfinityColimit b xU := (isInfinityColimit_iff_isColimitDiagram b xU).2
        (by simpa [xU, eU] using hColOther)
      have hyU : IsInfinityColimit b yU := hColConst
      obtain ⟨hxI⟩ := ((isInfinityColimit_iff_isHInitial b xU).1 hxU).isInitial_homotopyCategory
      obtain ⟨hyI⟩ := ((isInfinityColimit_iff_isHInitial b yU).1 hyU).isInitial_homotopyCategory
      let isoU : HomotopyCategory.mk xU ≅ HomotopyCategory.mk yU := hxI.uniqueUpToIso hyI
      obtain ⟨uEdge, huEdge⟩ := exists_edge_of_homotopyCategory_hom isoU.hom
      let pU := simplicialUndercategoryProjection b
      have hIsoPU : IsIso (HomotopyCategory.homMk (uEdge.map pU)) := by
        have : IsIso ((mapHomotopyCategory pU).map isoU.hom) := inferInstance
        rwa [← huEdge, mapHomotopyCategory_map_homMk] at this
      let M : simplicialJoin TowerIndex (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
        (simplicialUndercategoryHomEquiv b (Δ[1] : SSet.{1}) (SSet.yonedaEquiv.symm uEdge.edge)).val
      let σ : (Δ[2] : SSet.{1}) ⟶ spaces.{0} :=
        (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[1] : SSet.{1}))) ≫ M
      have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (uEdge.map pU).edge := by
        dsimp only [σ]
        have hnat := simplicialJoinStdIso_inr.{1} 0 1
        have hδ : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
            simplicialJoinInr (Δ[0] : SSet.{1}) Δ[1] := by
          rw [← cancel_mono (simplicialJoinStdIso 0 1).hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, hnat]
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = stdSimplex.map _
          congr 1; ext j; fin_cases j <;> rfl
        have hinr : simplicialJoinInr (Δ[0] : SSet.{1}) Δ[1] ≫
            simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[1] : SSet.{1}))) =
            simplicialJoinInr TowerIndex Δ[1] := by
          simpa using simplicialJoinInr_naturality (SSet.const k0) (𝟙 (Δ[1] : SSet.{1}))
        have hinr' := reassoc_of% hinr
        rw [← Category.assoc, hδ, hinr']
        have hp : simplicialJoinInr TowerIndex (Δ[1] : SSet.{1}) ≫ M =
            SSet.yonedaEquiv.symm uEdge.edge ≫ pU :=
          (simplicialUndercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm uEdge.edge)).symm
        rw [hp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
      have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (colimitConeLeg qCone k0).edge := by
        dsimp only [σ]
        have hnat : simplicialJoinBifunctor.map
              (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (1 : Fin 2))) ≫
              (simplicialJoinStdIso 0 1).hom =
            (simplicialJoinStdIso 0 0).hom ≫
              stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) := by
          have h := simplicialJoinStdIso_naturality.{1} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
          have h0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{1}) :=
            CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
          rw [h0] at h
          exact h
        have hδ : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
            (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (1 : Fin 2))) := by
          rw [← cancel_mono (simplicialJoinStdIso 0 1).hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.assoc, hnat, Iso.inv_hom_id_assoc]
          change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = stdSimplex.map _
          congr 1; ext j; fin_cases j <;> rfl
        have hcomp : CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (1 : Fin 2)) ≫
              CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[1] : SSet.{1})) =
            CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[0] : SSet.{1})) ≫
              CategoryTheory.Prod.mkHom (𝟙 TowerIndex) (stdSimplex.δ (1 : Fin 2)) := by
          ext <;> simp
        have hMq : simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 TowerIndex) (stdSimplex.δ (1 : Fin 2))) ≫ M = qCone := by
          have hx0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm uEdge.edge = SSet.yonedaEquiv.symm xU := by
            rw [stdSimplex.δ_comp_yonedaEquiv_symm, uEdge.src_eq]; rfl
          have hnatM := (simplicialUndercategoryHomEquiv_naturality b (stdSimplex.δ (1 : Fin 2))
            (SSet.yonedaEquiv.symm uEdge.edge)).symm
          rw [hx0, ← simplicialUndercategoryVertexEquiv_apply_val b xU] at hnatM
          exact hnatM.trans (congrArg Subtype.val (eU.apply_symm_apply ⟨qCone, hBaseEq⟩))
        rw [← Category.assoc, hδ, Category.assoc, ← Functor.map_comp_assoc, hcomp,
          Functor.map_comp_assoc, hMq]
        rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (colimitConeLeg rCone k0).edge := by
        dsimp only [σ]
        have hnat : simplicialJoinBifunctor.map
              (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (0 : Fin 2))) ≫
              (simplicialJoinStdIso 0 1).hom =
            (simplicialJoinStdIso 0 0).hom ≫
              stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) := by
          have h := simplicialJoinStdIso_naturality.{1} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
          have h0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{1}) :=
            CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
          rw [h0] at h
          exact h
        have hδ : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
            (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (0 : Fin 2))) := by
          rw [← cancel_mono (simplicialJoinStdIso 0 1).hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.assoc, hnat, Iso.inv_hom_id_assoc]
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = stdSimplex.map _
          congr 1; ext j; fin_cases j <;> rfl
        have hcomp : CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{1})) (stdSimplex.δ (0 : Fin 2)) ≫
              CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[1] : SSet.{1})) =
            CategoryTheory.Prod.mkHom (SSet.const k0) (𝟙 (Δ[0] : SSet.{1})) ≫
              CategoryTheory.Prod.mkHom (𝟙 TowerIndex) (stdSimplex.δ (0 : Fin 2)) := by
          ext <;> simp
        have hMr : simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 TowerIndex) (stdSimplex.δ (0 : Fin 2))) ≫ M = rCone := by
          have hy0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm uEdge.edge = SSet.yonedaEquiv.symm yU := by
            rw [stdSimplex.δ_comp_yonedaEquiv_symm, uEdge.tgt_eq]; rfl
          have hnatM := (simplicialUndercategoryHomEquiv_naturality b (stdSimplex.δ (0 : Fin 2))
            (SSet.yonedaEquiv.symm uEdge.edge)).symm
          rw [hy0, ← simplicialUndercategoryVertexEquiv_apply_val b yU] at hnatM
          exact hnatM.trans (congrArg Subtype.val (eU.apply_symm_apply ⟨rCone, rfl⟩))
        rw [← Category.assoc, hδ, Category.assoc, ← Functor.map_comp_assoc, hcomp,
          Functor.map_comp_assoc, hMr]
        rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      have hBaseK0 : (colimitConeDiagram rCone).app (op ⦋0⦌) k0 =
          (colimitConeDiagram qCone).app (op ⦋0⦌) k0 :=
        congrArg (fun φ : TowerIndex ⟶ spaces.{0} ↦ φ.app (op ⦋0⦌) k0) hBaseEq.symm
      have hApexQ : colimitConeApex qCone = pU.app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk xU)) := by
        have hface : edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 = edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
          refine congrArg (σ.app (op ⦋0⦌)) ?_
          apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl
        rw [hδ2, hδ0] at hface
        exact (edgeVertex_yonedaEquiv_symm_one (colimitConeLeg qCone k0)).symm.trans
          (hface.trans (edgeVertex_yonedaEquiv_symm_zero (uEdge.map pU)))
      have hApexR : colimitConeApex rCone = pU.app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk yU)) := by
        have hface : edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 1 = edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 1 := by
          refine congrArg (σ.app (op ⦋0⦌)) ?_
          apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl
        rw [hδ1, hδ0] at hface
        exact (edgeVertex_yonedaEquiv_symm_one (colimitConeLeg rCone k0)).symm.trans
          (hface.trans (edgeVertex_yonedaEquiv_symm_one (uEdge.map pU)))
      let eQ := (colimitConeLeg qCone k0).ofEq rfl hApexQ
      let eR := (colimitConeLeg rCone k0).ofEq hBaseK0 hApexR
      have hCompStruct : SSet.Edge.CompStruct eQ (uEdge.map pU) eR :=
        { simplex := SSet.yonedaEquiv σ
          d₀ := by
            change spaces.{0}.δ 0 (SSet.yonedaEquiv σ) = (uEdge.map pU).edge
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ0, Equiv.apply_symm_apply]
          d₁ := by
            change spaces.{0}.δ 1 (SSet.yonedaEquiv σ) = (colimitConeLeg rCone k0).edge
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ1, Equiv.apply_symm_apply]
          d₂ := by
            change spaces.{0}.δ 2 (SSet.yonedaEquiv σ) = (colimitConeLeg qCone k0).edge
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ2, Equiv.apply_symm_apply] }
      have hTri := HomotopyCategory.homMk_comp_homMk hCompStruct
      have hIsoR' : IsIso (HomotopyCategory.homMk eR) :=
        isIso_homMk_of_edge_eq (colimitConeLeg rCone k0) eR rfl hLegId
      have : IsIso (HomotopyCategory.homMk eQ ≫ HomotopyCategory.homMk (uEdge.map pU)) := by
        rw [hTri]; exact hIsoR'
      have hIsoQ' : IsIso (HomotopyCategory.homMk eQ) :=
        IsIso.of_isIso_comp_right _ (HomotopyCategory.homMk (uEdge.map pU))
      exact isIso_homMk_of_edge_eq eQ (colimitConeLeg qCone k0) rfl hIsoQ'
    have hCompAtV : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{1})) ≫
          uncurry compEdge =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k0) ≫ qCone := by
      dsimp only [compEdge, qCone, coneLegEdge]
      rw [uncurry_curry, ← Category.assoc,
        show CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{1})) ≫
            (constFun ▷ (Δ[1] : SSet.{1})) =
          CartesianMonoidalCategory.lift (SSet.const (constFun.app (op ⦋0⦌) v)) (𝟙 (Δ[1] : SSet.{1})) by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, SSet.const_comp],
        ← comp_evalAtVertex]
      simp only [Category.assoc]
    have hCompEdgeEq : (Edge.mk' (SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{1})) ≫ uncurry compEdge))).edge =
        (colimitConeLeg qCone k0).edge := by
      rw [hCompAtV, colimitConeLeg_edge]; rfl
    exact isIso_homMk_of_edge_eq _ _ hCompEdgeEq.symm hLegOther
  have hCompSrc : edgeVertex compEdge 0 = skeletonSpaceDiagramVertex n := by
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have hcomp : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ compEdge =
        SSet.const (edgeVertex compEdge 0) := SSet.const_comp _ compEdge
    have h1 : (SSet.functionSpaceVertexEquiv liftedClassifyingC2 spaces.{0}).symm (edgeVertex compEdge 0) =
        rB ≫ (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          uncurry compEdge := by
      have hu : (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            uncurry compEdge =
          CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫
            (SSet.functionSpaceVertexEquiv _ _).symm (edgeVertex compEdge 0) := by
        rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]
      rw [hu, ← Category.assoc]
      simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    rw [h1]
    dsimp only [compEdge]
    rw [uncurry_curry, ← Category.assoc (liftedClassifyingC2 ◁ _), whisker_exchange,
      Category.assoc, ← uncurry_natural_left]
    have h0Leg : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ coneLegEdge =
        SSet.const (SSet.functionSpaceVertexEquiv _ _ (evalAtVertex k0 spaces.{0})) := by
      rw [SSet.const_comp]
      congr 1
      have h0Inl : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
            (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      change SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        coneLegEdge) = _
      dsimp only [coneLegEdge]
      rw [← Category.assoc, ← Category.assoc, h0Inl,
        simplicialJoinInl_comp_rightConeMap (SSet.const k0),
        Category.assoc, spaceColimitCone_base]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, SSet.yonedaEquiv_symm_zero, uncurry_const_vertex,
        Equiv.symm_apply_apply, comp_evalAtVertex, ← Category.assoc]
      have hcomp' :
          (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.const (X := (Δ[0] : SSet.{1})) k0) ≫
            (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom =
          CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) ≫
            CartesianMonoidalCategory.lift (SSet.const k0) (𝟙 ((ihom TowerIndex).obj spaces.{0})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp
      change (((ihom TowerIndex).obj spaces.{0}) ◁ SSet.const (X := (Δ[0] : SSet.{1})) k0) ≫
        (β_ ((ihom TowerIndex).obj spaces.{0}) TowerIndex).hom ≫ (ihom.ev TowerIndex).app spaces.{0} = _
      rw [← Category.assoc, hcomp', Category.assoc]
      rfl
    rw [h0Leg, uncurry_const_vertex, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
      show (rB ≫ (constFun ▷ (Δ[0] : SSet.{1}))) ≫
          CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) = constFun by
        simp [rB],
      comp_evalAtVertex]
    dsimp only [constFun, constTowerDiagram]
    rw [uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  have hCompTgt : edgeVertex compEdge 1 =
      colMap.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ constFun) := by
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have hcomp : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ compEdge =
        SSet.const (edgeVertex compEdge 1) := SSet.const_comp _ compEdge
    have h1 : (SSet.functionSpaceVertexEquiv liftedClassifyingC2 spaces.{0}).symm (edgeVertex compEdge 1) =
        rB ≫ (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          uncurry compEdge := by
      have hu : (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
            uncurry compEdge =
          CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫
            (SSet.functionSpaceVertexEquiv _ _).symm (edgeVertex compEdge 1) := by
        rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]
      rw [hu, ← Category.assoc]
      simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    rw [h1]
    dsimp only [compEdge]
    rw [uncurry_curry, ← Category.assoc (liftedClassifyingC2 ◁ _), whisker_exchange,
      Category.assoc, ← uncurry_natural_left]
    have h1Leg : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ coneLegEdge =
        SSet.const (SSet.functionSpaceVertexEquiv ((ihom TowerIndex).obj spaces.{0}) spaces.{0}
          (spaceColimitFunctor TowerIndex)) := by
      rw [SSet.const_comp]
      congr 1
      have h1Inr : SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
            (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      change SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        coneLegEdge) = _
      dsimp only [coneLegEdge]
      rw [← Category.assoc, ← Category.assoc, h1Inr,
        show simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ simplicialRightConeFunctor.map (SSet.const k0) =
          simplicialRightConePoint.app TowerIndex from
            simplicialJoinInr_comp_rightConeMap (SSet.const k0)]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [h1Leg, uncurry_const_vertex, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
      show (rB ≫ (constFun ▷ (Δ[0] : SSet.{1}))) ≫
          CartesianMonoidalCategory.fst ((ihom TowerIndex).obj spaces.{0}) (Δ[0] : SSet.{1}) = constFun by
        simp [rB]]
    dsimp only [colMap]
    rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
  have hCompEdgeIso : IsIso (HomotopyCategory.homMk (edgeOfMap compEdge)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv compEdge)) (edgeOfMap compEdge) rfl hCompIso
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hCompSrc.symm) ≪≫
    asIso (HomotopyCategory.homMk (edgeOfMap compEdge)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hCompTgt)⟩

/-- Evaluating `coordRestriction i` at `kanTowerPresheaf i n` recovers `skeletonSpaceDiagramVertex n`
in `Fun(B C₂, 𝒮).HomotopyCategory`. -/
private theorem nonempty_iso_coordRestriction_kanTower (i n : ℕ) :
    Nonempty (HomotopyCategory.mk (skeletonSpaceDiagramVertex n) ≅
      HomotopyCategory.mk ((coordRestriction i).app (op ⦋0⦌) (kanTowerPresheaf i n))) := by
  let colMap : (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) ⟶
      (ihom liftedClassifyingC2).obj spaces.{0} :=
    (ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)
  obtain ⟨eStep1⟩ := nonempty_iso_colimit_constTower n
  obtain ⟨eCR⟩ := nonempty_iso_constTower_restrTower i n
  have hRestrEval : colMap.app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
          (restrTowerDiagram i n)) =
      (coordRestriction i).app (op ⦋0⦌) (kanTowerPresheaf i n) :=
    congrArg (colMap.app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _)
  exact ⟨eStep1 ≪≫ (mapHomotopyCategory colMap).mapIso eCR ≪≫
    eqToIso (congrArg HomotopyCategory.mk hRestrEval)⟩

/-- The constant one-point diagram in `Fun(B C₂, 𝒮)`. -/
private abbrev constOnePointDiagramVertex :
    ((ihom liftedClassifyingC2).obj spaces.{0}) _⦋0⦌ :=
  SSet.functionSpaceVertexEquiv liftedClassifyingC2 spaces.{0}
    (SSet.const (spaces.ofKan onePointSpace.{0}))

set_option maxHeartbeats 600000 in
/-- For any noninitial sheaf `P ∈ profiniteSheaves`, there exists a coordinate `i : ℕ` such that
`constOnePointDiagramVertex` maps to `(coordRestriction i)(P.val)` in `Fun(B C₂, 𝒮).HomotopyCategory`. -/
private theorem exists_coord_and_hom_to_coordRestriction
    {P : profiniteSheaves _⦋0⦌} (hP : ¬ IsInitial profiniteSheaves P) :
    ∃ i : ℕ, Nonempty (HomotopyCategory.mk constOnePointDiagramVertex ⟶
      HomotopyCategory.mk ((coordRestriction i).app (op ⦋0⦌) P.val)) := by
  -- By HTT 6.2.2.18, since `P` is a noninitial sheaf, `P(V)` is nonempty at some `V` not covered by `⊥`.
  have h1 : ∀ c : (nerve FiniteSite) _⦋0⦌,
      (SiteSheaves.emptyCoverSieve infinityTopology).obj (HomotopyCategory.mk c) →
        IsWeaklyContractible (presheaves.kanValue P.val c).obj := by
    intro c hc
    exact SiteSheaves.isWeaklyContractible_kanValue_of_isLocal
      (fun d hd ↦ by
        obtain ⟨w, hm, hw⟩ := SiteSheaves.exists_correspondsToSieve_bot d
        exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩)
      ((SiteSheaves.mem_sheavesOnSite_iff infinityTopology P.val).1 P.property) hc
  have h2 : ¬ ∀ c : (nerve FiniteSite) _⦋0⦌,
      ¬ (SiteSheaves.emptyCoverSieve infinityTopology).obj (HomotopyCategory.mk c) →
        IsEmpty ((presheaves.kanValue P.val c).obj _⦋0⦌) := fun h ↦
    hP ((SiteSheaves.isInitial_sheavesOnSite_iff P).2 ⟨h1, h⟩)
  push Not at h2
  obtain ⟨c, hcNotBot, hne⟩ := h2
  obtain ⟨x₀⟩ := hne
  let V : FiniteSite := nerveEquiv c
  have hcEq : c = nerveEquiv.symm V := (Equiv.symm_apply_apply nerveEquiv c).symm
  -- Since `⊥ ∉ finiteTopology V`, `finitePoints.obj V` is nonempty.
  have hVne : Nonempty (finitePoints.obj V) := by
    by_contra hEmp
    rw [not_nonempty_iff] at hEmp
    apply hcNotBot
    rw [hcEq]
    exact (SiteSheaves.emptyCoverSieve_nerve_iff finiteTopology V).2
      (fun u ↦ (hEmp.false u).elim)
  obtain ⟨v₀⟩ := hVne
  -- Pick `i : ℕ` so that `levelSubgroup i` acts trivially on `V`.
  obtain ⟨i, hi⟩ := exists_level_trivial (finiteSiteEquiv.functor.obj V)
  refine ⟨i, ?_⟩
  -- Build the natural transformation `const (op V) ⟶ coordIndexFunctor i` induced by `v₀`.
  have hle_triv (k : ℕ) : ∀ g ∈ levelSubgroup (k + (i + 1)),
      (finiteSiteEquiv.functor.obj V).obj.ρ g = 1 :=
    fun g hg ↦ hi g (levelSubgroup_antitone (Nat.le_trans (Nat.le_succ i) (Nat.le_add_left (i + 1) k)) hg)
  let mkV (k : ℕ) : levelOrbit (k + (i + 1)) ⟶ V :=
    finiteSiteEquiv.functor.preimage
      ((levelOrbitComparison (k + (i + 1))).hom ≫
        fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀)
  have hnatV (q : C2) {k l : ℕ} (h : k ≤ l) :
      levelProj (Nat.add_le_add_right h (i + 1)) ≫
        levelTranslate (k + (i + 1)) (coordIncl i q) ≫ mkV k = mkV l := by
    apply finiteSiteEquiv.functor.map_injective
    simp only [Functor.map_comp, mkV, Functor.map_preimage]
    apply (cancel_epi (levelOrbitComparison (l + (i + 1))).inv).1
    apply levelOrbitAction_hom_ext
    have hnat1 : finiteSiteEquiv.functor.map (levelProj (Nat.add_le_add_right h (i + 1))) ≫
        (levelOrbitComparison (k + (i + 1))).hom =
        (levelOrbitComparison (l + (i + 1))).hom ≫ levelProjAction (Nat.add_le_add_right h (i + 1)) :=
      finiteSiteEquiv.counitIso.hom.naturality _
    have hnat2 : finiteSiteEquiv.functor.map (levelTranslate (k + (i + 1)) (coordIncl i q)) ≫
        (levelOrbitComparison (k + (i + 1))).hom =
        (levelOrbitComparison (k + (i + 1))).hom ≫ levelTranslateAction (k + (i + 1)) (coordIncl i q) :=
      finiteSiteEquiv.counitIso.hom.naturality _
    have hLHS : ((levelOrbitComparison (l + (i + 1))).inv ≫
        finiteSiteEquiv.functor.map (levelProj (Nat.add_le_add_right h (i + 1))) ≫
        finiteSiteEquiv.functor.map (levelTranslate (k + (i + 1)) (coordIncl i q)) ≫
        (levelOrbitComparison (k + (i + 1))).hom ≫
        fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀).hom.hom
        (levelBasepoint (l + (i + 1))) =
        ((finiteSiteEquiv.functor.obj V).obj.ρ (coordIncl i q)).asHom v₀ := by
      rw [← Category.assoc (finiteSiteEquiv.functor.map (levelTranslate _ _)), hnat2,
        Category.assoc, ← Category.assoc (finiteSiteEquiv.functor.map (levelProj _)), hnat1,
        Category.assoc, Iso.inv_hom_id_assoc]
      change (fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀).hom.hom
        ((levelTranslateAction (k + (i + 1)) (coordIncl i q)).hom.hom (levelBasepoint (k + (i + 1)))) = _
      have htr : (levelTranslateAction (k + (i + 1)) (coordIncl i q)).hom.hom (levelBasepoint (k + (i + 1))) =
          ((levelOrbitAction (k + (i + 1))).obj.ρ (coordIncl i q)).asHom (levelBasepoint (k + (i + 1))) := by
        funext m; change 1 * coordIncl i q m.1 = coordIncl i q m.1 * 1; rw [one_mul, mul_one]
      rw [htr]
      have hcomm : (fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀).hom.hom
          (((levelOrbitAction (k + (i + 1))).obj.ρ (coordIncl i q)).asHom (levelBasepoint (k + (i + 1)))) =
          ((finiteSiteEquiv.functor.obj V).obj.ρ (coordIncl i q)).asHom
            ((fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀).hom.hom
              (levelBasepoint (k + (i + 1)))) :=
        ConcreteCategory.congr_hom
          ((fromLevelOrbitAction (k + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv k) v₀).hom.comm
            (coordIncl i q)) _
      rw [hcomm, fromLevelOrbitAction_basepoint]
    have hRHS : ((levelOrbitComparison (l + (i + 1))).inv ≫
        (levelOrbitComparison (l + (i + 1))).hom ≫
        fromLevelOrbitAction (l + (i + 1)) (finiteSiteEquiv.functor.obj V) (hle_triv l) v₀).hom.hom
        (levelBasepoint (l + (i + 1))) = v₀ := by
      rw [Iso.inv_hom_id_assoc, fromLevelOrbitAction_basepoint]
    have hmem : coordIncl i q ∈ levelSubgroup i := by
      rw [mem_levelSubgroup_iff]
      intro m hm
      simp [coordIncl, Nat.ne_of_lt hm]
    have hfix : ((finiteSiteEquiv.functor.obj V).obj.ρ (coordIncl i q)).asHom v₀ = v₀ := by
      rw [hi (coordIncl i q) hmem]; rfl
    exact hLHS.trans (hfix.trans hRHS.symm)
  have hFin2Ne : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
  -- Build the cylinder functor `(SingleObj C2 × ℕ) × ULift.{0} (Fin 2) ⥤ FiniteSiteᵒᵖ` for `mkV`.
  let cylIdxObj (x : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2)) : FiniteSiteᵒᵖ :=
    if x.2.down = 0 then op V else (coordIndexFunctor i).obj x.1
  let cylIdxMapAux {x y : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2)} (f : x ⟶ y) :
      cylIdxObj x ⟶ cylIdxObj y :=
    if hx : x.2.down = 0 then
      if hy : y.2.down = 0 then
        eqToHom (ite_eq_left hx) ≫ 𝟙 (op V) ≫ eqToHom (ite_eq_left hy).symm
      else
        eqToHom (ite_eq_left hx) ≫ (mkV y.1.2).op ≫ eqToHom (ite_eq_right hy).symm
    else
      if hy : y.2.down = 0 then
        False.elim (by
          have hle : x.2.down ≤ y.2.down := f.2.down.down
          rw [hFin2Ne _ hx, hy] at hle; exact absurd hle (by decide))
      else
        eqToHom (ite_eq_right hx) ≫ (coordIndexFunctor i).map f.1 ≫ eqToHom (ite_eq_right hy).symm
  let cylIdx : (SingleObj C2 × ℕ) × ULift.{0} (Fin 2) ⥤ FiniteSiteᵒᵖ :=
    { obj := cylIdxObj
      map := fun f ↦ cylIdxMapAux f
      map_id := fun x ↦ by
        dsimp only [cylIdxMapAux]
        by_cases hx : x.2.down = 0
        · simp only [dite_eq_left hx, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · simp only [dite_eq_right hx]
          change eqToHom _ ≫ (coordIndexFunctor i).map (𝟙 x.1) ≫ eqToHom _ = 𝟙 _
          simp [(coordIndexFunctor i).map_id]
      map_comp := fun {x y z} f g ↦ by
        dsimp only [cylIdxMapAux]
        by_cases hx : x.2.down = 0
        · by_cases hy : y.2.down = 0
          · by_cases hz : z.2.down = 0
            · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, Category.assoc,
                eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            · simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_right hz, Category.assoc,
                eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          · by_cases hz : z.2.down = 0
            · exfalso
              have hle : y.2.down ≤ z.2.down := g.2.down.down
              rw [hFin2Ne _ hy, hz] at hle; exact absurd hle (by decide)
            · simp only [dite_eq_left hx, dite_eq_right hy, dite_eq_right hz, Category.assoc,
                eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              have hmk : (mkV z.1.2).op = (mkV y.1.2).op ≫ (coordIndexFunctor i).map g.1 := by
                change (mkV z.1.2).op = (mkV y.1.2).op ≫
                  (levelProj _ ≫ levelTranslate _ (coordIncl i g.1.1)).op
                rw [← op_comp, Category.assoc, hnatV g.1.1 (leOfHom g.1.2)]
              rw [hmk, Category.assoc]
        · by_cases hy : y.2.down = 0
          · exfalso
            have hle : x.2.down ≤ y.2.down := f.2.down.down
            rw [hFin2Ne _ hx, hy] at hle; exact absurd hle (by decide)
          · by_cases hz : z.2.down = 0
            · exfalso
              have hle : y.2.down ≤ z.2.down := g.2.down.down
              rw [hFin2Ne _ hy, hz] at hle; exact absurd hle (by decide)
            · simp only [dite_eq_right hx, dite_eq_right hy, dite_eq_right hz]
              change eqToHom _ ≫ (coordIndexFunctor i).map (f.1 ≫ g.1) ≫ eqToHom _ = _
              rw [(coordIndexFunctor i).map_comp]; simp }
  -- Postcompose `cylIdx` with `P.val`, curry to an edge in `Fun(B C₂, Fun(TowerIndex, 𝒮))`,
  -- and apply `spaceColimitFunctor TowerIndex`.
  let cylIdxBase : (liftedClassifyingC2 ⊗ TowerIndex) ⊗ (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
    ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
      (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
        UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
      (uliftProdIso _ _).inv ≫
      UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2)) ≫
        nerveMap cylIdx ≫ (nerveOpIso FiniteSite).hom) ≫
      presheaves.vertexEquiv (nerve FiniteSite) P.val
  let cylPre : (Δ[1] : SSet.{1}) ⟶ (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) :=
    curry (curry ((α_ TowerIndex liftedClassifyingC2 (Δ[1] : SSet.{1})).inv ≫
      ((β_ TowerIndex liftedClassifyingC2).hom ▷ (Δ[1] : SSet.{1})) ≫ cylIdxBase))
  let cylEdge : (Δ[1] : SSet.{1}) ⟶ (ihom liftedClassifyingC2).obj spaces.{0} :=
    cylPre ≫ (ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)
  -- The source of `cylEdge` is `const (spaceColimitFunctor TowerIndex (const (P.val(V))))`,
  -- and `x₀ : P.val(V)_0` gives an edge `onePointSpace ⟶ P.val(V)` and then the `k = 0` leg to its colimit!
  let xMap : onePointSpace.{0}.obj ⟶ (presheaves.kanValue P.val c).obj :=
    { app := fun d ↦ ↾fun _ ↦ (presheaves.kanValue P.val c).obj.map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀
      naturality := fun {d d'} α ↦ by
        apply ConcreteCategory.hom_ext; intro _
        change (presheaves.kanValue P.val c).obj.map (SimplexCategory.const d'.unop ⦋0⦌ 0).op x₀ =
          (presheaves.kanValue P.val c).obj.map α
            ((presheaves.kanValue P.val c).obj.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀)
        rw [← ConcreteCategory.comp_apply, ← (presheaves.kanValue P.val c).obj.map_comp]
        congr 2 }
  let ptEdge : spaces.{0}.Edge (spaces.ofKan onePointSpace.{0})
      (spaces.ofKan (presheaves.kanValue P.val c)) :=
    spacesEdge (X := onePointSpace.{0}.obj) (Y := (presheaves.kanValue P.val c).obj) xMap
  let k0 : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm 0)
  let pvVert : spaces.{0} _⦋0⦌ := spaces.ofKan (presheaves.kanValue P.val c)
  let pvConst : ((ihom TowerIndex).obj spaces.{0}) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv TowerIndex spaces.{0} (SSet.const pvVert : TowerIndex ⟶ spaces.{0})
  let legEdge : spaces.{0}.Edge pvVert ((spaceColimitFunctor TowerIndex).app (op ⦋0⦌) pvConst) :=
    (colimitConeLeg (spaceColimitCone TowerIndex ≫ evalAtVertex pvConst spaces.{0}) k0).ofEq
      (congrArg (fun φ : TowerIndex ⟶ spaces.{0} ↦ φ.app (op ⦋0⦌) k0)
        (spaceColimitFunctor_vertex (I := TowerIndex) (SSet.const pvVert : TowerIndex ⟶ spaces.{0})).1)
      (spaceColimitFunctor_vertex (I := TowerIndex) (SSet.const pvVert : TowerIndex ⟶ spaces.{0})).2.2.symm
  let constMap : spaces.{0} ⟶ (ihom liftedClassifyingC2).obj spaces.{0} :=
    curry (CartesianMonoidalCategory.snd liftedClassifyingC2 spaces.{0})
  have hConstMapApp (v : spaces.{0} _⦋0⦌) :
      constMap.app (op ⦋0⦌) v =
        SSet.functionSpaceVertexEquiv liftedClassifyingC2 spaces.{0} (SSet.const v) := by
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have h1 : (liftedClassifyingC2 ◁ SSet.const v) ≫ uncurry constMap =
        CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫
          (SSet.functionSpaceVertexEquiv _ _).symm (constMap.app (op ⦋0⦌) v) := by
      rw [← uncurry_natural_left, SSet.const_comp, uncurry_const_vertex]
    have h2 : (SSet.functionSpaceVertexEquiv _ _).symm (constMap.app (op ⦋0⦌) v) =
        rB ≫ (liftedClassifyingC2 ◁ SSet.const v) ≫ uncurry constMap := by
      rw [h1, ← Category.assoc]
      simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    rw [h2, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    simp [SSet.const_app]
  have hCylPre0 : edgeVertex cylPre 0 =
      SSet.functionSpaceVertexEquiv liftedClassifyingC2 ((ihom TowerIndex).obj spaces.{0})
        (SSet.const pvConst) := by
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    have hV := uncurry_curriedCylinder_vertex cylIdxBase (0 : Fin 2)
    change uncurry ((SSet.functionSpaceVertexEquiv _ _).symm
      (cylPre.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [hV]
    have hConst : uncurry (SSet.const pvConst : liftedClassifyingC2 ⟶ (ihom TowerIndex).obj spaces.{0}) =
        SSet.const pvVert := by
      have h0 : (SSet.const pvConst : liftedClassifyingC2 ⟶ (ihom TowerIndex).obj spaces.{0}) =
          stdSimplex.isTerminalObj₀.from liftedClassifyingC2 ≫ SSet.const pvConst := by
        rw [SSet.comp_const]
      rw [h0, uncurry_natural_left, uncurry_const_vertex, ← Category.assoc]
      have hpv : (SSet.functionSpaceVertexEquiv TowerIndex spaces.{0}).symm pvConst = SSet.const pvVert :=
        Equiv.symm_apply_apply _ _
      rw [hpv, SSet.comp_const]
    rw [hConst]
    dsimp only [cylIdxBase]
    have hidx0 : CartesianMonoidalCategory.lift (β_ TowerIndex liftedClassifyingC2).hom
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
        (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
          UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
        (uliftProdIso _ _).inv ≫
        UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2)) ≫
          nerveMap cylIdx ≫ (nerveOpIso FiniteSite).hom) =
        SSet.const (ULift.up (opObjEquiv.symm c)) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      rcases d with ⟨⟨m⟩⟩
      apply ULift.ext
      apply opObjEquiv.injective
      let s0 : (Δ[1] : SSet.{0}) _⦋m⦌ :=
        ((uliftStdIso.{0, 1} ⦋1⦌).inv.app (op ⦋m⦌)
          ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            (TowerIndex ⊗ liftedClassifyingC2) ⟶ Δ[1]).app (op ⦋m⦌) x)).down
      let z0 : ComposableArrows ((SingleObj C2 × ℕ) × ULift.{0} (Fin 2)) m :=
        (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))).app (op ⦋m⦌)
          ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋m⦌) (x.2.down, x.1.down),
            (SSet.stdSimplex.isoNerve.{0} 1).hom.app (op ⦋m⦌) s0)
      have hj0 : ∀ k : Fin (m + 1), (z0.obj k).2.down = 0 := fun k ↦ by
        dsimp only [z0]
        rw [nerveProdComparison_app]
        exact isoNerve_hom_app_obj s0 k
      change opObjEquiv ((nerveOpIso FiniteSite).hom.app (op ⦋m⦌) ((nerveMap cylIdx).app (op ⦋m⦌) z0)) = _
      refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
      · rw [nerveOpIso_hom_app_obj]
        change (cylIdxObj (z0.obj j.rev)).unop = _
        dsimp only [cylIdxObj]
        rw [ite_eq_left (hj0 j.rev), hcEq]; rfl
      · change (opObjEquiv ((nerveOpIso FiniteSite).hom.app (op ⦋m⦌) ((nerveMap cylIdx).app (op ⦋m⦌) z0))).map
            (homOfLE (Nat.le_succ j)) = _
        rw [nerveOpIso_hom_app_map]
        change eqToHom _ ≫ (cylIdxMapAux _).unop ≫ eqToHom _ = _
        dsimp only [cylIdxMapAux]
        simp only [dite_eq_left (hj0 _)]
        have hUnopEq : ∀ {a b : FiniteSiteᵒᵖ} (ha : a = op V) (hb : op V = b),
            (eqToHom ha ≫ 𝟙 (op V) ≫ eqToHom hb).unop =
              eqToHom (congrArg unop hb.symm) ≫ 𝟙 V ≫ eqToHom (congrArg unop ha.symm) := by
          rintro _ _ rfl rfl; simp
        rw [hUnopEq]
        simp only [Category.id_comp, eqToHom_trans]
        have hj' : j < m := hj
        let fConst (d : (nerve FiniteSite) _⦋0⦌) : ComposableArrows FiniteSite m :=
          opObjEquiv (((SSet.const (X := TowerIndex ⊗ liftedClassifyingC2)
            (Y := UL.obj (nerve FiniteSite).op) (ULift.up (opObjEquiv.symm d))).app (op ⦋m⦌) x).down)
        have hconst : ∀ (a : FiniteSite) (d : (nerve FiniteSite) _⦋0⦌) (hd : d = nerveEquiv.symm a)
            {X Y : FiniteSite}
            (h₁ : X = (fConst d).obj ⟨j, by omega⟩)
            (h₂ : (fConst d).obj ⟨j + 1, by omega⟩ = Y)
            (h₃ : X = Y),
            eqToHom h₃ = eqToHom h₁ ≫
              ComposableArrows.map' (fConst d) j (j + 1) (Nat.le_succ j) hj ≫
              eqToHom h₂ := by
          intro a d hd X Y h₁ h₂ h₃
          subst hd
          have h1a : X = a := h₁
          have h2a : a = Y := h₂
          subst h1a; subst h2a
          have hmap : ComposableArrows.map' (fConst (nerveEquiv.symm X)) j (j + 1) (Nat.le_succ j) hj = 𝟙 X := rfl
          rw [hmap]
          simp only [eqToHom_refl, Category.id_comp]
          exact (Category.comp_id (𝟙 X)).symm
        exact hconst V c hcEq _ _ _
    have hidx0' := reassoc_of% hidx0
    rw [hidx0', SSet.const_comp]
    congr 1
    exact (spaces.ofKan_vertexEquiv _).symm
  have hCylSrc : constMap.app (op ⦋0⦌) ((spaceColimitFunctor TowerIndex).app (op ⦋0⦌) pvConst) =
      edgeVertex cylEdge 0 := by
    let pvConstF : (functorSimplicialSet TowerIndex spaces.{0}) _⦋0⦌ := pvConst
    have hpre0 : (edgeVertex cylPre 0 :
          ((ihom liftedClassifyingC2).obj (functorSimplicialSet TowerIndex spaces.{0})) _⦋0⦌) =
        SSet.functionSpaceVertexEquiv liftedClassifyingC2 (functorSimplicialSet TowerIndex spaces.{0})
          (SSet.const pvConstF) := hCylPre0
    have h0 : edgeVertex cylEdge 0 =
        ((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv liftedClassifyingC2 (functorSimplicialSet TowerIndex spaces.{0})
            (SSet.const pvConstF)) :=
      congrArg (((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app (op ⦋0⦌)) hpre0
    rw [h0, hConstMapApp]
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_post]
    exact (SSet.const_comp pvConstF (spaceColimitFunctor TowerIndex)).symm
  have hCylTgt : edgeVertex cylEdge 1 = (coordRestriction i).app (op ⦋0⦌) P.val := by
    have h1 : edgeVertex cylEdge 1 =
        ((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app (op ⦋0⦌)
          (edgeVertex cylPre 1) := rfl
    rw [h1]
    change ((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app (op ⦋0⦌) (edgeVertex cylPre 1) =
      ((ihom liftedClassifyingC2).map (spaceColimitFunctor TowerIndex)).app (op ⦋0⦌) _
    congr 1
    apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
    apply uncurry_injective
    have hV := uncurry_curriedCylinder_vertex cylIdxBase (1 : Fin 2)
    change uncurry ((SSet.functionSpaceVertexEquiv _ _).symm
      (cylPre.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
    rw [hV]
    dsimp only [cylIdxBase]
    have hidx1 : CartesianMonoidalCategory.lift (β_ TowerIndex liftedClassifyingC2).hom
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        ((uliftProdIso classifyingC2 (nerve ℕ)).inv ⊗ₘ (uliftStdIso.{0, 1} ⦋1⦌).inv) ≫
        (UL.map (nerveProdComparison (SingleObj C2) ℕ) ⊗ₘ
          UL.map (SSet.stdSimplex.isoNerve 1).hom) ≫
        (uliftProdIso _ _).inv ≫
        UL.map (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2)) ≫
          nerveMap cylIdx ≫ (nerveOpIso FiniteSite).hom) =
        (β_ TowerIndex liftedClassifyingC2).hom ≫ coordIndexMap i := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      rcases d with ⟨⟨m⟩⟩
      apply ULift.ext
      let s1 : (Δ[1] : SSet.{0}) _⦋m⦌ :=
        ((uliftStdIso.{0, 1} ⦋1⦌).inv.app (op ⦋m⦌)
          ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            (TowerIndex ⊗ liftedClassifyingC2) ⟶ Δ[1]).app (op ⦋m⦌) x)).down
      let z1 : ComposableArrows ((SingleObj C2 × ℕ) × ULift.{0} (Fin 2)) m :=
        (nerveProdComparison (SingleObj C2 × ℕ) (ULift.{0} (Fin 2))).app (op ⦋m⦌)
          ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋m⦌) (x.2.down, x.1.down),
            (SSet.stdSimplex.isoNerve.{0} 1).hom.app (op ⦋m⦌) s1)
      have hz1_fst : (nerveMap (CategoryTheory.Prod.fst (SingleObj C2 × ℕ) (ULift.{0} (Fin 2)))).app (op ⦋m⦌) z1 =
          (nerveProdComparison (SingleObj C2) ℕ).app (op ⦋m⦌) (x.2.down, x.1.down) := by
        dsimp only [z1]
        rw [nerveProdComparison_app]
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      have hj1 : ∀ k : Fin (m + 1), (z1.obj k).2.down ≠ 0 := fun k ↦ by
        dsimp only [z1]
        rw [nerveProdComparison_app]
        change (((SSet.stdSimplex.isoNerve.{0} 1).hom.app (op ⦋m⦌) s1).obj k).down ≠ 0
        rw [isoNerve_hom_app_obj s1 k]
        have hs1 : s1 k = 1 := rfl
        rw [hs1]; decide
      change (nerveOpIso FiniteSite).hom.app (op ⦋m⦌) ((nerveMap cylIdx).app (op ⦋m⦌) z1) =
        (nerveOpIso FiniteSite).hom.app (op ⦋m⦌)
          ((nerveMap (coordIndexFunctor i)).app (op ⦋m⦌)
            ((nerveProdComparison (SingleObj C2) ℕ).app (op ⦋m⦌) (x.2.down, x.1.down)))
      apply congrArg ((nerveOpIso FiniteSite).hom.app (op ⦋m⦌))
      rw [← hz1_fst]
      refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
      · change cylIdxObj (z1.obj j) = (coordIndexFunctor i).obj (z1.obj j).1
        dsimp only [cylIdxObj]
        rw [ite_eq_right (hj1 j)]
      · change cylIdxMapAux _ = eqToHom _ ≫ (coordIndexFunctor i).map _ ≫ eqToHom _
        dsimp only [cylIdxMapAux]
        simp only [dite_eq_right (hj1 _)]; rfl
    have hidx1' := reassoc_of% hidx1
    rw [hidx1']
    -- Compare with the pre-colimit part of `coordRestriction i` at `P.val`.
    let F : presheaves (nerve FiniteSite) ⟶
        (ihom liftedClassifyingC2).obj ((ihom TowerIndex).obj spaces.{0}) :=
      (pre (coordIndexMap i)).app spaces.{0} ≫
        curry (curry ((α_ TowerIndex liftedClassifyingC2 _).inv ≫
          ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) ≫
          (ihom.ev (liftedClassifyingC2 ⊗ TowerIndex)).app spaces.{0}))
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have hcomp : SSet.const (X := (Δ[0] : SSet.{1})) P.val ≫ F =
        SSet.const (F.app (op ⦋0⦌) P.val) := SSet.const_comp P.val F
    have hF1 : (SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) P.val) =
        rB ≫ (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) P.val) ≫ uncurry F := by
      have hu : (liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) P.val) ≫ uncurry F =
          CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫
            (SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) P.val) := by
        rw [← uncurry_natural_left, hcomp, uncurry_const_vertex]
      rw [hu, ← Category.assoc]
      simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    change _ = uncurry ((SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) P.val))
    rw [hF1, uncurry_natural_left, uncurry_natural_left]
    dsimp only [F]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
    let v₀ := ((pre (coordIndexMap i)).app spaces.{0}).app (op ⦋0⦌) P.val
    have hv₀ : (SSet.functionSpaceVertexEquiv (liftedClassifyingC2 ⊗ TowerIndex) spaces.{0}).symm v₀ =
        coordIndexMap i ≫ presheaves.vertexEquiv (nerve FiniteSite) P.val := by
      apply (SSet.functionSpaceVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre]
      dsimp only [v₀]; congr 1
      exact (Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv _ _) P.val).symm
    have hMove : TowerIndex ◁ rB ≫
        TowerIndex ◁ liftedClassifyingC2 ◁ SSet.const (X := (Δ[0] : SSet.{1})) P.val ≫
        TowerIndex ◁ liftedClassifyingC2 ◁ (pre (coordIndexMap i)).app spaces.{0} ≫
        (α_ TowerIndex liftedClassifyingC2 _).inv ≫
        ((β_ TowerIndex liftedClassifyingC2).hom ▷ _) =
        ((β_ TowerIndex liftedClassifyingC2).hom ≫
          CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) ≫
        ((liftedClassifyingC2 ⊗ TowerIndex) ◁ SSet.const (X := (Δ[0] : SSet.{1})) v₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [rB, CartesianMonoidalCategory.lift_fst]
      · simp [rB, v₀, SSet.comp_const, SSet.const_comp]; rfl
    have hMove' := reassoc_of% hMove
    rw [hMove', ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
      uncurry_const_vertex, hv₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let step1 : HomotopyCategory.mk constOnePointDiagramVertex ⟶
      HomotopyCategory.mk (constMap.app (op ⦋0⦌) ((spaceColimitFunctor TowerIndex).app (op ⦋0⦌) pvConst)) :=
    eqToHom (congrArg HomotopyCategory.mk (hConstMapApp (spaces.ofKan onePointSpace.{0})).symm) ≫
      (mapHomotopyCategory constMap).map (HomotopyCategory.homMk ptEdge ≫ HomotopyCategory.homMk legEdge)
  let step2 : HomotopyCategory.mk (edgeVertex cylEdge 0) ⟶
      HomotopyCategory.mk (edgeVertex cylEdge 1) :=
    HomotopyCategory.homMk (edgeOfMap cylEdge)
  exact ⟨step1 ≫ eqToHom (congrArg HomotopyCategory.mk hCylSrc) ≫ step2 ≫
    eqToHom (congrArg HomotopyCategory.mk hCylTgt)⟩

end TowerAndCoordinateRestriction

/-! ### Section 5: Edge-to-equivariant-map bridge and main HTT Remark 6.5.4.6 theorems -/

section MainObstruction

/-- There is no morphism in `Fun(B C₂, 𝒮).HomotopyCategory` from the constant one-point diagram
to `strictKanDiagramNerve (freeC2SkeletonDiagram n ⋙ kanReplacement)`. -/
private theorem isEmpty_hom_constOnePoint_to_skeleton (n : ℕ) :
    IsEmpty (HomotopyCategory.mk constOnePointDiagramVertex ⟶
      HomotopyCategory.mk (skeletonSpaceDiagramVertex n)) := by
  refine ⟨fun φ ↦ ?_⟩
  let H : SingleObj C2 ⥤ SSet.{0} := freeC2SkeletonDiagram n ⋙ kanReplacement
  have hH : ∀ c, (H.obj c).KanComplex := fun _ ↦ kanComplex_kanReplacement _
  let D : liftedClassifyingC2 ⟶ spaces.{0} := strictKanDiagramNerve H hH
  -- Lift `φ` to an edge `e : Δ[1] ⟶ Fun(B C₂, 𝒮)`.
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom φ
  let eMap : (Δ[1] : SSet.{1}) ⟶ (ihom liftedClassifyingC2).obj spaces.{0} :=
    SSet.yonedaEquiv.symm e.edge
  -- Uncurry + swap gives a 0-simplex of `sectionSpace (fixedSourceArrowsTarget (spaces.ofKan onePointSpace)) D`.
  let a : (Δ[1] : SSet.{1}) ⊗ liftedClassifyingC2 ⟶ spaces.{0} :=
    (β_ (Δ[1] : SSet.{1}) liftedClassifyingC2).hom ≫ uncurry eMap
  have ha0 : leftCylinderEndpoint 0 liftedClassifyingC2 ≫ a =
      SSet.const (spaces.ofKan onePointSpace.{0}) := by
    have he0 : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.const constOnePointDiagramVertex := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_zero, e.src_eq]; rfl
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 liftedClassifyingC2) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have hcomp : leftCylinderEndpoint 0 liftedClassifyingC2 ≫
        (β_ (Δ[1] : SSet.{1}) liftedClassifyingC2).hom =
        rB ≫ (liftedClassifyingC2 ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [rB, leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
    change leftCylinderEndpoint 0 liftedClassifyingC2 ≫
      (β_ (Δ[1] : SSet.{1}) liftedClassifyingC2).hom ≫ uncurry eMap = _
    rw [← Category.assoc, hcomp, Category.assoc]
    have hunc := uncurry_natural_left (stdSimplex.δ (1 : Fin 2)) eMap
    rw [← hunc, he0, uncurry_const_vertex, ← Category.assoc]
    simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    exact Equiv.symm_apply_apply _ _
  have ha1 : leftCylinderEndpoint 1 liftedClassifyingC2 ≫ a = D := by
    have he1 : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.const (skeletonSpaceDiagramVertex n) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_zero, e.tgt_eq]; rfl
    let rB : liftedClassifyingC2 ⟶ liftedClassifyingC2 ⊗ (Δ[0] : SSet.{1}) :=
      CartesianMonoidalCategory.lift (𝟙 liftedClassifyingC2) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
    have hcomp : leftCylinderEndpoint 1 liftedClassifyingC2 ≫
        (β_ (Δ[1] : SSet.{1}) liftedClassifyingC2).hom =
        rB ≫ (liftedClassifyingC2 ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [rB, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    change leftCylinderEndpoint 1 liftedClassifyingC2 ≫
      (β_ (Δ[1] : SSet.{1}) liftedClassifyingC2).hom ≫ uncurry eMap = _
    rw [← Category.assoc, hcomp, Category.assoc]
    have hunc := uncurry_natural_left (stdSimplex.δ (0 : Fin 2)) eMap
    rw [← hunc, he1, uncurry_const_vertex, ← Category.assoc]
    simp only [rB, CartesianMonoidalCategory.lift_fst, Category.id_comp, Equiv.symm_apply_apply]; rfl
  let secFix : liftedClassifyingC2 ⟶ fixedSourceArrows (spaces.ofKan onePointSpace.{0}) :=
    (fixedSourceArrowsHomEquiv (spaces.ofKan onePointSpace.{0})).symm ⟨a, ha0⟩
  have hsecFix : secFix ≫ fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{0}) = D := by
    rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply]
    exact ha1
  have hneFix : Nonempty ((sectionSpace (fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{0})) D) _⦋0⦌) :=
    ⟨SSet.yonedaEquiv ((sectionSpaceHomEquiv _ D (Δ[0] : SSet.{1})).symm
      ⟨CartesianMonoidalCategory.fst liftedClassifyingC2 (Δ[0] : SSet.{1}) ≫ secFix,
        by rw [Category.assoc, hsecFix]⟩)⟩
  -- Transport `Nonempty (_ _⦋0⦌)` along the chain of Kan homotopy equivalences to
  -- `UL.obj (GroupRelativeNerve.groupEquivariantMappingSpace C2 H)`.
  have hneOfKanIso {X Y : SSet.{1}} [X.KanComplex] [Y.KanComplex]
      (eIso : toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj Y)
      (hX : Nonempty (X _⦋0⦌)) : Nonempty (Y _⦋0⦌) := by
    obtain ⟨g, -⟩ := Quot.mk_surjective eIso.hom
    obtain ⟨rY, -, -⟩ := hasSimplicialHomotopyInverse_kanReplacementUnit Y
    obtain ⟨x⟩ := hX
    exact ⟨(kanReplacementUnit.app X ≫ g ≫ rY).app (op ⦋0⦌) x⟩
  -- Step 1: `fixedSourceArrowsTarget ≃ pointedSpacesProjection`.
  have hpt : onePointSpaceVertex.{0} = SSet.const (spaces.ofKan onePointSpace.{0}) :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨_, _, hFixEq⟩ := (undercategoryToFixedSource_sectionEquivalence hpt) (Over.mk D)
  obtain ⟨invFix, -, -⟩ := hFixEq
  have hnePt : Nonempty ((sectionSpace pointedSpacesProjection D) _⦋0⦌) :=
    hneFix.map (invFix.app (op ⦋0⦌))
  -- Step 2: `sectionSpace pointedSpacesProjection D ≅ sectionSpace (pullback.snd pointedSpacesProjection D) (𝟙 _)`.
  let baseIso := asIso (sectionSpaceBaseChange pointedSpacesProjection D (𝟙 liftedClassifyingC2) D
    (Category.id_comp D))
  have hnePb : Nonempty ((sectionSpace (pullback.snd pointedSpacesProjection D) (𝟙 liftedClassifyingC2)) _⦋0⦌) :=
    hnePt.map (baseIso.hom.app (op ⦋0⦌))
  -- Step 3: Classify `pullback.snd pointedSpacesProjection D` via `strictKanDiagram_relativeNerve_classifies`.
  obtain ⟨eClass⟩ := (strictKanDiagram_relativeNerve_classifies H hH).nonempty_sectionIso (𝟙 liftedClassifyingC2)
  -- Step 4: Identify lifted relative nerve sections with `UL.obj (sectionSpace (relativeNerveProjection (H ⋙ opFunctor)) (𝟙 classifyingC2))`.
  have hHop : ∀ c, ((H ⋙ SSet.opFunctor).obj c).KanComplex := fun c ↦ by
    let : (H.obj c).KanComplex := hH c
    exact inferInstanceAs (H.obj c).op.KanComplex
  let eUL : UL.obj (sectionSpace (relativeNerveProjection (H ⋙ SSet.opFunctor)) (𝟙 classifyingC2)) ≅
      sectionSpace (UL.map (relativeNerveProjection (H ⋙ SSet.opFunctor))) (𝟙 liftedClassifyingC2) :=
    (uliftSectionSpaceIso.{0, 1} (relativeNerveProjection (H ⋙ SSet.opFunctor)) (𝟙 classifyingC2)
      (Iso.refl _) (Iso.refl _) (𝟙 liftedClassifyingC2) (by simp)).trans
      (eqToIso (by simp))
  -- Step 5: Remove `opFunctor` via `RelativeNerve.relativeNerve_covariantZigzag_opFunctor`, then apply `groupSectionSpaceIso`.
  obtain ⟨eOp⟩ := (RelativeNerve.relativeNerve_covariantZigzag_opFunctor H hH).nonempty_sectionIso (𝟙 classifyingC2)
  have eOpUL : toKanHomotopyCategory.obj
        (UL.obj (sectionSpace (relativeNerveProjection (H ⋙ SSet.opFunctor)) (𝟙 classifyingC2))) ≅
      toKanHomotopyCategory.obj
        (UL.obj (sectionSpace (relativeNerveProjection H) (𝟙 classifyingC2))) := by
    let : (sectionSpace (relativeNerveProjection (H ⋙ SSet.opFunctor)) (𝟙 classifyingC2)).KanComplex :=
      kanComplex_sectionSpace_left (leftFibrations_relativeNerveProjection _ hHop) _
    let : (sectionSpace (relativeNerveProjection H) (𝟙 classifyingC2)).KanComplex :=
      kanComplex_sectionSpace_left (leftFibrations_relativeNerveProjection _ hH) _
    exact uliftKanHomotopyIso eOp
  let eGrp := GroupRelativeNerve.groupSectionSpaceIso C2 H
  let : (sectionSpace (pullback.snd pointedSpacesProjection D) (𝟙 liftedClassifyingC2)).KanComplex :=
    kanComplex_sectionSpace_left
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection) _
  let : (sectionSpace (relativeNerveProjection H) (𝟙 classifyingC2)).KanComplex :=
    kanComplex_sectionSpace_left (leftFibrations_relativeNerveProjection _ hH) _
  let : (GroupRelativeNerve.groupEquivariantMappingSpace C2 H).KanComplex :=
    kanComplex_of_iso eGrp.symm
  let : (UL.obj (GroupRelativeNerve.groupEquivariantMappingSpace C2 H)).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  have eTotal : toKanHomotopyCategory.obj
        (sectionSpace (pullback.snd pointedSpacesProjection D) (𝟙 liftedClassifyingC2)) ≅
      toKanHomotopyCategory.obj
        (UL.obj (GroupRelativeNerve.groupEquivariantMappingSpace C2 H)) :=
    eClass.symm ≪≫ (toKanHomotopyCategory.mapIso eUL).symm ≪≫ eOpUL ≪≫
      toKanHomotopyCategory.mapIso (UL.mapIso eGrp)
  obtain ⟨⟨g0⟩⟩ := hneOfKanIso eTotal hnePb
  -- A 0-simplex of `groupEquivariantMappingSpace C2 H` is a `C₂`-equivariant map `freeC2Diagram ⟶ H`.
  let gNat : freeC2Diagram ⟶ H :=
    { app := fun _ ↦ CartesianMonoidalCategory.lift (𝟙 freeC2Space)
        (SSet.stdSimplex.isTerminalObj₀.from freeC2Space) ≫ g0.val
      naturality := fun {c₁ c₂} a ↦ by
        cases c₁; cases c₂
        have hprop : ((GroupRelativeNerve.groupEGDiagram C2).map a ▷ (Δ[0] : SSet.{0})) ≫ g0.val =
            g0.val ≫ H.map a := g0.property a
        have hcomm : freeC2Shift a ≫ CartesianMonoidalCategory.lift (𝟙 freeC2Space)
              (SSet.stdSimplex.isTerminalObj₀.from freeC2Space) =
            CartesianMonoidalCategory.lift (𝟙 freeC2Space)
              (SSet.stdSimplex.isTerminalObj₀.from freeC2Space) ≫
              ((GroupRelativeNerve.groupEGDiagram C2).map a ▷ (Δ[0] : SSet.{0})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [GroupRelativeNerve.groupEGDiagram, freeC2Shift]
          · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        change freeC2Shift a ≫
            (CartesianMonoidalCategory.lift (𝟙 freeC2Space)
              (SSet.stdSimplex.isTerminalObj₀.from freeC2Space) ≫ g0.val) =
            (CartesianMonoidalCategory.lift (𝟙 freeC2Space)
              (SSet.stdSimplex.isTerminalObj₀.from freeC2Space) ≫ g0.val) ≫ H.map a
        rw [← Category.assoc, hcomm, Category.assoc, hprop, ← Category.assoc] }
  exact (isEmpty_equivariant_map_to_kanReplacement_skeleton n).false gNat
where
  uliftKanHomotopyIso {X Y : SSet.{0}} [X.KanComplex] [Y.KanComplex]
      (e : toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj Y) :
      toKanHomotopyCategory.obj (UL.obj X) ≅ toKanHomotopyCategory.obj (UL.obj Y) := by
    let g := (Quot.mk_surjective e.hom).choose
    have hg : KanHomotopyCategory.classOf g = e.hom := (Quot.mk_surjective e.hom).choose_spec
    have hIsoG : IsIso (KanHomotopyCategory.classOf g) := by
      rw [hg]; infer_instance
    have hGeomG : simplicialGeometricWeakEquivalences g :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse g).1 hIsoG)
    have hRY := hasSimplicialHomotopyInverse_kanReplacementUnit Y
    let rY := hRY.choose
    have hrY₁ := hRY.choose_spec.1
    have hrY₂ := hRY.choose_spec.2
    have hGeomX : simplicialGeometricWeakEquivalences (kanReplacementUnit.app X) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_kanReplacementUnit X)
    have hGeomRY : simplicialGeometricWeakEquivalences rY :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨kanReplacementUnit.app Y, hrY₂, hrY₁⟩
    have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    let f : X ⟶ Y := kanReplacementUnit.app X ≫ g ≫ rY
    have hGeom : simplicialGeometricWeakEquivalences f :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ hGeomX
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hGeomG hGeomRY)
    have hULGeom : simplicialGeometricWeakEquivalences (UL.map f) :=
      (simplicialGeometricWeakEquivalences_ulift_iff f).2 hGeom
    have : IsIso (toKanHomotopyCategory.map (UL.map f)) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hULGeom
    exact asIso (toKanHomotopyCategory.map (UL.map f))

set_option maxHeartbeats 400000 in
/-- **HTT Remark 6.5.4.6 (compact-object obstruction)**: every compact object of the `∞`-topos
`profiniteSheaves` of space-valued sheaves on the coherent profinite site `(FiniteSite, finiteTopology)`
is initial. -/
theorem isInitial_of_isCompactObject {P : profiniteSheaves _⦋0⦌}
    (hP : IsCompactObject.{1, 0} P) : IsInitial profiniteSheaves P := by
  by_contra hNotInit
  obtain ⟨i, ⟨hPt⟩⟩ := exists_coord_and_hom_to_coordRestriction hNotInit
  -- `towerCocone i ≫ sheafificationFunctor` is a small filtered colimit cone with final apex.
  let c : simplicialRightCone TowerIndex ⟶ profiniteSheaves :=
    towerCocone i ≫ sheafificationFunctor
  have hc : IsColimitDiagram c :=
    isQuasicategoryLeftAdjoint_sheafification.isColimitDiagram_comp (towerCocone i)
      (isColimitDiagram_towerCocone i)
  let t : profiniteSheaves _⦋0⦌ := sheafificationFunctor.app (op ⦋0⦌) (apexPresheaf i)
  have ht : IsFinal profiniteSheaves t := isFinal_sheafification_apex i
  have ht_apex : simplicialRightConePoint.app TowerIndex ≫ c = SSet.const t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  obtain ⟨gEdge, hg0, hg1⟩ := ht.exists_hom P
  let g : profiniteSheaves.Edge P t := Edge.mk gEdge hg0 hg1
  -- Compactness of `P` factors `g : P ⟶ t` through some finite stage `k` of `TowerIndex`.
  have hTowerFilt0 : IsKappaFiltered TowerIndex Cardinal.aleph0.{0} :=
    (isKappaFiltered_lift_iff.{1, 0, 1} _ _).1 (Cardinal.lift_aleph0.{1, 0}.symm ▸ isFiltered_towerIndex)
  obtain ⟨k, T, hT0, hT1⟩ :=
    hP.exists_triangle_along_filteredConeLeg hTowerFilt0 c hc ht_apex g
  let n : ℕ := nerveEquiv k.down
  have hk : k = ULift.up (nerveEquiv.symm n) := ULift.ext (Equiv.symm_apply_apply nerveEquiv _).symm
  -- The `δ 2` face of `T` is an edge `P ⟶ sheafificationFunctor (kanTowerPresheaf i n)`.
  let fEdge : profiniteSheaves.Edge P (sheafificationFunctor.app (op ⦋0⦌) (kanTowerPresheaf i n)) :=
    (edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ T)).ofEq
      (by
        have h := edgeVertex_face_src T
        rw [h, hT1, ← edge_δ_one, Equiv.apply_symm_apply, g.src_eq])
      (by
        have h := edgeVertex_face_tgt T
        rw [h, hT0, hk]
        have h0Inl : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
          rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        let kn : TowerIndex _⦋0⦌ := ULift.up (nerveEquiv.symm n)
        change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const kn) ≫ c) = _
        rw [← Category.assoc, ← Category.assoc, h0Inl,
          simplicialJoinInl_comp_rightConeMap (SSet.const kn),
          Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
        dsimp only [c, kanTowerPresheaf, kn, NatTrans.comp_app, types_comp_apply]; rfl)
  -- Apply `ι ≫ coordRestriction i`, invert the sheafification unit, and compare with `skeletonSpaceDiagramVertex n`.
  obtain ⟨eUnit⟩ := nonempty_iso_coordRestriction_sheafificationUnit i (kanTowerPresheaf i n)
  obtain ⟨eSkel⟩ := nonempty_iso_coordRestriction_kanTower i n
  let badHom : HomotopyCategory.mk constOnePointDiagramVertex ⟶
      HomotopyCategory.mk (skeletonSpaceDiagramVertex n) :=
    hPt ≫ HomotopyCategory.homMk ((fEdge.map (SiteSheaves.sheavesOnSite infinityTopology).ι).map (coordRestriction i)) ≫
      eUnit.inv ≫ eSkel.inv
  exact (isEmpty_hom_constOnePoint_to_skeleton n).false badHom
where
  edgeVertex_face_src {X : SSet.{1}} (σ : (Δ[2] : SSet.{1}) ⟶ X) :
      edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 = edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 := by
    refine congrArg (σ.app (op ⦋0⦌)) ?_
    apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl
  edgeVertex_face_tgt {X : SSet.{1}} (σ : (Δ[2] : SSet.{1}) ⟶ X) :
      edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 = edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
    refine congrArg (σ.app (op ⦋0⦌)) ?_
    apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl

/-- Initial objects of `profiniteSheaves` are compact. -/
private theorem isCompactObject_of_isInitial_profiniteSheaves {o : profiniteSheaves _⦋0⦌}
    (ho : IsInitial profiniteSheaves o) : IsCompactObject.{1, 0} o := by
  let E : SSet.{1} := nerve (Discrete PEmpty.{2})
  have hE (d) : IsEmpty (E.obj d) := ⟨fun x ↦ (x.obj 0).as.elim⟩
  have hE' : Limits.IsInitial E := isInitialNerveDiscretePEmpty
  let c : simplicialJoin E (Δ[0] : SSet.{1}) ⟶ profiniteSheaves := SSet.const o
  have hv : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{1}) ≫ c) = o := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial hE' _).2 (hv.symm ▸ ho)
  have : IsEmpty E.N := ⟨fun x ↦ (hE _).false x.simplex⟩
  have hC : HasSmallKappaFilteredColimits.{1, 0, 0} profiniteSheaves Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0,
      fun _ d ↦ isInfinityTopos_profiniteSheaves.admitsSmallColimits d⟩
  have h := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{0, 1} hC
    (hasCardinalLT_of_finite E.N _ le_rfl) _ hc fun k ↦ ((hE _).false k).elim
  exact (show colimitConeApex c = o from hv) ▸ h

/-- **HTT Remark 6.5.4.6 (compactness iff initial)**: an object of `profiniteSheaves` is compact
if and only if it is initial. -/
theorem isCompactObject_iff_isInitial {P : profiniteSheaves _⦋0⦌} :
    IsCompactObject.{1, 0} P ↔ IsInitial profiniteSheaves P :=
  ⟨isInitial_of_isCompactObject, isCompactObject_of_isInitial_profiniteSheaves⟩

/-- **HTT Remark 6.5.4.6 (non-compactness of final objects)**: no final object of
`profiniteSheaves` is compact. -/
theorem not_isCompactObject_of_isFinal {t : profiniteSheaves _⦋0⦌}
    (ht : IsFinal profiniteSheaves t) : ¬ IsCompactObject.{1, 0} t := by
  intro hComp
  have hInit : IsInitial profiniteSheaves t := isInitial_of_isCompactObject hComp
  -- Since `t` is final and `terminalSheaf` is final, `t ≅ terminalSheaf`, so `t(terminalFiniteSite)` is nonempty.
  obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨h2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_terminalSheaf).isTerminal_homotopyCategory
  let eIso := h2.uniqueUpToIso h1
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
  let c₀ : (nerve FiniteSite) _⦋0⦌ := ComposableArrows.mk₀ terminalFiniteSite
  have hTne : Nonempty ((presheaves.kanValue terminalSheaf.val c₀).obj _⦋0⦌) :=
    SiteSheaves.nonempty_kanValue_ofSieve_iff.2 trivial
  have htNe : Nonempty ((presheaves.kanValue t.val c₀).obj _⦋0⦌) :=
    presheaves.nonempty_kanValue_of_edge
      (e.map (SiteSheaves.sheavesOnSite infinityTopology).ι) c₀ hTne
  -- Yet `terminalFiniteSite` is nonempty, so `⊥ ∉ finiteTopology terminalFiniteSite`, contradicting `IsInitial t`.
  have hNotBot : ¬ (SiteSheaves.emptyCoverSieve infinityTopology).obj (HomotopyCategory.mk c₀) := by
    change ¬ (SiteSheaves.emptyCoverSieve
      ((infinityGrothendieckTopologyNerveEquiv FiniteSite).symm finiteTopology)).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ terminalFiniteSite : (nerve FiniteSite) _⦋0⦌))
    rw [SiteSheaves.emptyCoverSieve_nerve_iff]
    intro hbot
    have hpt : finitePoints.obj terminalFiniteSite :=
      (finiteSiteEquiv.counitIso.inv.app terminalFiniteAction).hom.hom PUnit.unit
    obtain ⟨_, _, hf, _⟩ := hbot hpt
    exact hf
  exact not_isEmpty_iff.2 htNe (((SiteSheaves.isInitial_sheavesOnSite_iff t).1 hInit).2 c₀ hNotBot)

/-- **HTT Remark 6.5.4.6 (failure of compact generation)**: although `profiniteSheaves` is a
`1`-localic `∞`-topos whose `0`-truncation is the coherent ordinary topos of continuous discrete
`ProfiniteC2`-sets, `profiniteSheaves` is not compactly generated. -/
theorem not_isCompactlyGeneratedQuasicategory_profiniteSheaves :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} profiniteSheaves := by
  intro hCG
  obtain ⟨I, hIw, c, hIf, hc, hComp, ⟨hApexIso⟩⟩ :=
    hCG.2.isFilteredColimitOfCompactObjects terminalSheaf
  -- Every vertex of the filtered diagram `c` is compact, hence initial in `profiniteSheaves`.
  have hInitStage : ∀ k : I _⦋0⦌,
      IsInitial profiniteSheaves
        (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)) :=
    fun k ↦ isInitial_of_isCompactObject (hComp k)
  -- The initial sheaf `o := emptyCoverSheaf infinityTopology` is `(-1)`-truncated, hence `0`-truncated.
  let o : profiniteSheaves _⦋0⦌ := SiteSheaves.emptyCoverSheaf infinityTopology
  have hoInit : IsInitial profiniteSheaves o := SiteSheaves.isInitial_emptyCoverSheaf infinityTopology
  have hoTrunc : IsTruncatedObject 0 o := by
    rw [isTruncatedObject_sheavesOnSite_iff_val]
    exact (presheaves.ofSieve_isTruncatedObject (SiteSheaves.emptyCoverSieve infinityTopology)).mono
      (by decide)
  -- Since every `c(k)` is initial, there is a unique compatible cocone `c(k) ⟶ o` in `HomotopyCategory`.
  have hInitHC (k : I _⦋0⦌) :
      Limits.IsInitial (HomotopyCategory.mk
        (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k))) :=
    (((SimplicialMap.isHInitial_iff_isInitial _).2 (hInitStage k)).isInitial_homotopyCategory).some
  obtain ⟨χ, -⟩ := hc.exists_homMk_colimitConeLeg_comp_eq hoTrunc
    (fun k ↦ (hInitHC k).to (HomotopyCategory.mk o))
    (fun k k' _ ↦ (hInitHC k).hom_ext _ _)
  -- Composing `terminalSheaf ≅ colimitConeApex c ⟶ o` gives an edge `terminalSheaf ⟶ o`.
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom (hApexIso.inv ≫ χ)
  let q : (Δ[1] : SSet.{1}) ⟶ profiniteSheaves := SSet.yonedaEquiv.symm g.edge
  let : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1})) fun x _ _ ↦
      PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type 1))).app d x)
  have h₀ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = terminalSheaf := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.src_eq]; rfl
  have h₁ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = o := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.tgt_eq]; rfl
  have hTermInit : IsInitial profiniteSheaves terminalSheaf :=
    h₀ ▸ isInitial_of_edge_to_isInitial
      (isInfinityTopos_profiniteSheaves.hasSmallUniversalColimits (⊥_ SSet.{1})) q (h₁.symm ▸ hoInit)
  exact not_isCompactObject_of_isFinal isFinal_terminalSheaf
    (isCompactObject_of_isInitial_profiniteSheaves hTermInit)

end MainObstruction

end HigherToposTheory.ProfiniteCompactObstruction

end
