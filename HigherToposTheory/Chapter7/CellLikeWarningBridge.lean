module

public import HigherToposTheory.Chapter7.CellLikeANRGeometricProperness
public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter7.CellLikePullbackStability
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.ShapeMappingTests
public import HigherToposTheory.Chapter7.ToposShape.ParacompactShapeEquivalence
public import HigherToposTheory.Chapter7.ToposShape.TrivialShape
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.CellLikeANRHaver
import HigherToposTheory.Chapter7.GermComparisonInduction
import HigherToposTheory.Chapter7.ParacompactConstantSheafFunctor
import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition
import HigherToposTheory.Chapter7.ProperTopologicalMaps
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Separation.Regular

/-!
# HTT Warning 7.3.6.2: literal cell-like closure, ANR equivalence, and compact-metric separation bridge

This module formalizes the clauses of
[HTT Warning 7.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799)
(April 9, 2017 IAS edition, printed p. 781, PDF p. 799) newly unlocked by the unconditional
formalizations of HTT Propositions 7.3.1.6 (`ProperGeometricMorphismComposition`),
7.3.6.6 (`CellLikeANRGeometricProperness`), 7.1.6.8 (`ToposShape.ParacompactShapeEquivalence`),
Theorem 7.3.1.16 (`ProperTopologicalMaps`), Corollary 7.3.6.5 (`CellLikeProperMorphisms`), and
Remark 7.3.6.8 (`CellLikePullbackStability`), together with the compact-metric separation route
outlined by `@Yonoha` on Hub `#3912`.

## Attribution

Section 3 (the trivial classical `π₀`-shape to `HasTrivialSheafShape` upgrade via finite-limit
preservation of `Γ_F Δ_F`, the non-factoring/non-null-homotopic shape obstruction via HTT
Proposition 7.1.6.8, and the structured assembly over Sakai's corrected Taylor construction)
follows the mathematical route proposed by **Yonoha** in
[`higher-category-formalization/synthetic-and-analytic-higher-categories#3912#issuecomment-8020028869`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3912#issuecomment-8020028869),
referencing K. Sakai, *A corrected proof of J. L. Taylor's counterexample in shape theory*,
Glasnik Matematički 46(66) (2011), pp. 483–487 (<https://hrcak.srce.hr/file/110169>).
Specifically:

- `hasTrivialShape_of_forall_surjective_unit_spacesπ₀`,
  `hasTrivialSheafShape_of_forall_surjective_mapπ₀_pre`,
  `hasTrivialSheafShape_of_forall_bijective_mapπ₀_pre`,
  `hasTrivialSheafShape_of_forall_nullHomotopic`, and
  `hasTrivialSheafShape_iff_forall_nullHomotopic` formalize `@Yonoha`'s bullet 2 (upgrading the
  classical `π₀` mapping condition to an actual unit equivalence `K ⟶ Γ_F Δ_F K` for every Kan
  complex `K`, using finite-limit preservation of `Γ_F Δ_F` and connectivity induction on
  iterated fibre products in `spaces`).
- `not_isShapeEquivalence_of_not_factors_up_to_homotopy`,
  `not_hasFullyFaithfulInverseImage_of_not_factors_up_to_homotopy`,
  `not_isToposCellLike_of_not_factors_up_to_homotopy`,
  `not_isToposCellLike_of_contractible_target_nonNullHomotopic`,
  `not_isToposCellLike_of_contractible_target_nonNullHomotopic_homotopyEquiv_kan`, and
  `not_isToposCellLike_of_contractible_target_nonNullHomotopic_realization` formalize `@Yonoha`'s
  bullet 3 (concrete failure of `IsShapeEquivalence`, `HasFullyFaithfulInverseImage`, and literal
  `IsToposCellLike IsProperGeometricMorphism` from a non-null-homotopic map out of `X` when `Y` is
  contractible, via HTT 7.1.6.8 and 7.3.6.3).
- `SakaiCompactMetricSeparationInput` and `SakaiCompactMetricSeparationInput.separation_conclusions`
  isolate the two remaining topological inputs of Sakai (2011, pp. 483–487) as a clean structure
  spec and discharge every topos-theoretic conclusion of HTT Warning 7.3.6.2 unconditionally from
  those two inputs.

## Main results

1. **Literal `IsToposCellLike IsProperGeometricMorphism` closure (HTT 7.3.6.2, 7.3.1.6, 7.3.6.8)**:
   - `isToposCellLike_comp`: unconditional stability of literal cell-like geometric morphisms under
     composition.
   - `isToposCellLike_of_equivalence`, `isToposCellLike_ofIso`, `isToposCellLike_id`: closure under
     equivalences, isomorphisms, and identities.
   - `isToposCellLike_iff_of_areHomotopic`: homotopy invariance of literal cell-likeness.
   - `isToposCellLike_of_pullback`: stability under base change in `rTop`.
   - `isToposCellLike_sheafGeometricMorphism_id`,
     `isToposCellLike_sheafGeometricMorphism_of_homeomorph`, and
     `isToposCellLike_sheafGeometricMorphism_comp`: literal closure on
     `sheafGeometricMorphism (uliftContinuousMap p)`.
2. **Locally compact ANR, compact ANR, and compact Hausdorff finite-dimensional equivalences +
   obstructions (HTT 7.3.6.6, 7.3.6.5, 7.3.1.16)**:
   - `isProperGeometricMorphism_of_compactHausdorff`,
     `isToposCellLike_iff_hasFullyFaithfulInverseImage_of_compactHausdorff`,
     `isToposCellLike_iff_isToposCellLikeMap_of_compactHausdorff`.
   - `isToposCellLike_tfae_locallyCompact_anr`: unconditional 4-way equivalence between literal
     `IsToposCellLike IsProperGeometricMorphism`, `IsToposCellLikeMap`,
     `RestrictsToHomotopyEquivalences`, and `HasFiberwiseTrivialShape` for proper maps of locally
     compact ANRs.
   - `isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr` and
     `isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim`.
   - `not_hasCoveringDimLE_of_compactHausdorff_separation`,
     `not_both_anr_of_proper_locallyCompact_separation`, and
     `not_both_anr_of_compactHausdorff_separation`: obstruction theorems showing any compact
     Hausdorff separating witness must have an infinite-dimensional target and cannot have both
     domain and codomain ANRs.
3. **`@Yonoha`'s compact-metric separation route (HTT 7.1.6.8 + connectivity induction)**:
   - Unconditional `π₀`-shape → `HasTrivialSheafShape` equivalence for paracompact Hausdorff spaces.
   - Unconditional non-factoring / non-null-homotopic obstructions against `IsShapeEquivalence`,
     `HasFullyFaithfulInverseImage`, and literal `IsToposCellLike IsProperGeometricMorphism`.
   - Structured Sakai (2011) input spec `SakaiCompactMetricSeparationInput` and unconditional
     topos-theoretic assembly `SakaiCompactMetricSeparationInput.separation_conclusions`.

## Scope

This module leaves `docs/ledger.csv` row `7.3.6.2` at `planned`: the remaining open item for full
printed Warning 7.3.6.2 is constructing an actual inhabitant of `SakaiCompactMetricSeparationInput`
(the compact metric space `T` and non-null projection `T → A` built from an Adams map in Sakai
2011, pp. 483–487).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.CellLikeANRGeometricProperness
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikePullbackStability
open HigherToposTheory.ProperGeometricMorphismComposition
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikeWarningBridge

noncomputable section

/-! ### 1. Literal `IsToposCellLike IsProperGeometricMorphism` closure properties -/

section LiteralClosure

variable {X Y Z : SSet.{u + 1}}

/-- **HTT Warning 7.3.6.2 (unconditional composition stability for literal cell-like geometric
morphisms).** If `p : X ⟶ Y` and `q : Y ⟶ Z` are cell-like geometric morphisms in the literal sense
of HTT Definition 7.3.6.1 (`IsToposCellLike IsProperGeometricMorphism`), then their composite
`p.comp q : X ⟶ Z` is cell-like. Unlocked unconditionally by HTT Proposition 7.3.1.6(4)
(`ProperGeometricMorphismComposition.isProperGeometricMorphism_comp`). -/
theorem isToposCellLike_comp {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsToposCellLike IsProperGeometricMorphism p)
    (hq : IsToposCellLike IsProperGeometricMorphism q) :
    IsToposCellLike IsProperGeometricMorphism (p.comp q) :=
  hp.comp (fun _ _ hf hg ↦ isProperGeometricMorphism_comp hf hg) hq

/-- Every categorical equivalence of ∞-topoi is cell-like in the literal sense of HTT Definition
7.3.6.1 (`IsToposCellLike IsProperGeometricMorphism`), via HTT Proposition 7.3.1.6(1). -/
theorem isToposCellLike_of_equivalence (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : SimplicialMap.IsCategoricalEquivalence p.pushforward) :
    IsToposCellLike IsProperGeometricMorphism p :=
  isToposCellLike_of_categoricalEquivalence
    (fun f hf ↦ isProperGeometricMorphism_of_equivalence f hf.categoricalEquivalences) p hp

/-- Every simplicial isomorphism of ∞-topoi induces a literal cell-like geometric morphism. -/
theorem isToposCellLike_ofIso (hY : IsInfinityTopos.{u, u + 1} Y) (e : X ≅ Y) :
    IsToposCellLike IsProperGeometricMorphism (GeometricMorphism.ofIso hY e) :=
  CellLikeFiberVsToposComparison.isToposCellLike_ofIso
    (fun f hf ↦ isProperGeometricMorphism_of_equivalence f hf.categoricalEquivalences) hY e

/-- Every identity geometric morphism of an ∞-topos is cell-like in the literal sense of HTT
Definition 7.3.6.1. -/
theorem isToposCellLike_id (hX : IsInfinityTopos.{u, u + 1} X) :
    IsToposCellLike IsProperGeometricMorphism (identityGeometricMorphism hX) := by
  refine ⟨isProperGeometricMorphism_id hX, ?_⟩
  exact hasFullyFaithfulInverseImage_of_categoricalEquivalence (identityGeometricMorphism hX)
    (identityGeometricMorphism_pushforward hX ▸ SimplicialMap.IsCategoricalEquivalence.id X)

/-- Literal cell-likeness (`IsToposCellLike IsProperGeometricMorphism`) depends only on the direct
image up to homotopy, via HTT Proposition 7.3.1.6(2). -/
theorem isToposCellLike_iff_of_areHomotopic {p q : GeometricMorphism.{u, u + 1} X Y}
    (h : AreHomotopic p.pushforward q.pushforward) :
    IsToposCellLike IsProperGeometricMorphism p ↔ IsToposCellLike IsProperGeometricMorphism q :=
  and_congr (isProperGeometricMorphism_iff_of_areHomotopic h)
    (hasFullyFaithfulInverseImage_iff_of_areHomotopic h)

/-- Literal cell-likeness (`IsToposCellLike IsProperGeometricMorphism`) is stable under pullback
in `rTop.{u}` (HTT Remark 7.3.6.8). -/
theorem isToposCellLike_of_pullback {X' Y' : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p' :=
  CellLikePullbackStability.isToposCellLike_of_isPullbackSquare σ hσ hLeft hRight hp

/-- The identity continuous map on any topological space `A` induces a literal cell-like geometric
morphism `Shv(ULift A) ⟶ Shv(ULift A)`. -/
theorem isToposCellLike_sheafGeometricMorphism_id (A : Type u) [TopologicalSpace A] :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.id A))) := by
  have hpush : (sheafGeometricMorphism
      (uliftContinuousMap.{u, u + 1} (ContinuousMap.id A))).pushforward = 𝟙 _ := by
    change sheafDirectImage (uliftContinuousMap.{u, u + 1} (ContinuousMap.id A)) spaces.{u} = 𝟙 _
    have hid : uliftContinuousMap.{u, u + 1} (ContinuousMap.id A) =
        ContinuousMap.id (ULift.{u + 1} A) := by
      ext a
      rfl
    rw [hid, sheafDirectImage_id]
  exact isToposCellLike_of_equivalence _ (hpush ▸ SimplicialMap.IsCategoricalEquivalence.id _)

/-- Every homeomorphism `e : A ≃ₜ B` induces a literal cell-like geometric morphism
`Shv(ULift A) ⟶ Shv(ULift B)`. -/
theorem isToposCellLike_sheafGeometricMorphism_of_homeomorph {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (e : C(A, B)))) := by
  let uE : C(ULift.{u + 1} A, ULift.{u + 1} B) := uliftContinuousMap.{u, u + 1} (e : C(A, B))
  let uI : C(ULift.{u + 1} B, ULift.{u + 1} A) := uliftContinuousMap.{u, u + 1} (e.symm : C(B, A))
  have h1 : sheafDirectImage uE spaces.{u} ≫ sheafDirectImage uI spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : uI.comp uE = ContinuousMap.id _ := by
      ext x
      exact e.symm_apply_apply x.down
    rw [hcomp, sheafDirectImage_id]
  have h2 : sheafDirectImage uI spaces.{u} ≫ sheafDirectImage uE spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : uE.comp uI = ContinuousMap.id _ := by
      ext y
      exact e.apply_symm_apply y.down
    rw [hcomp, sheafDirectImage_id]
  let iso : (sheavesOfSpace (ULift.{u + 1} A) spaces.{u} : SSet.{u + 1}) ≅
      (sheavesOfSpace (ULift.{u + 1} B) spaces.{u} : SSet.{u + 1}) :=
    { hom := sheafDirectImage uE spaces.{u}
      inv := sheafDirectImage uI spaces.{u}
      hom_inv_id := h1
      inv_hom_id := h2 }
  have : IsIso (sheafGeometricMorphism uE).pushforward := iso.isIso_hom
  exact isToposCellLike_of_equivalence _ (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- **Unconditional composition stability on sheaf geometric morphisms of spaces.** If
`p : C(A, B)` and `q : C(B, C)` induce literal cell-like geometric morphisms on sheaves of spaces,
then `q.comp p : C(A, C)` also induces a literal cell-like geometric morphism on sheaves of
spaces. -/
theorem isToposCellLike_sheafGeometricMorphism_comp {A B C : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {p : C(A, B)} {q : C(B, C)}
    (hp : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)))
    (hq : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q))) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (q.comp p))) := by
  have hcomp : uliftContinuousMap.{u, u + 1} (q.comp p) =
      (uliftContinuousMap.{u, u + 1} q).comp (uliftContinuousMap.{u, u + 1} p) := by
    ext x
    rfl
  have hpush : (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (q.comp p))).pushforward =
      ((sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)).comp
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q))).pushforward := by
    change sheafDirectImage (uliftContinuousMap.{u, u + 1} (q.comp p)) spaces.{u} =
      sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u} ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}
    rw [hcomp, sheafDirectImage_comp]
  exact (isToposCellLike_iff_of_areHomotopic (hpush ▸ AreHomotopic.refl _)).2
    (isToposCellLike_comp hp hq)

end LiteralClosure

/-! ### 2. Locally compact ANR & finite-dimensional equivalences + obstructions -/

section ANRAndFiniteDim

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous map between compact Hausdorff spaces induces a proper geometric morphism
`Shv(ULift X) ⟶ Shv(ULift Y)` via HTT Theorem 7.3.1.16 (`ProperTopologicalMaps`). -/
theorem isProperGeometricMorphism_of_compactHausdorff [T2Space X] [CompactSpace X] [T2Space Y]
    (p : C(X, Y)) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space p.continuous.isProperMap

/-- For a continuous map `p : C(X, Y)` from a compact Hausdorff space to a Hausdorff space, literal
topos-theoretic cell-likeness is equivalent to full faithfulness of `p^*`. -/
theorem isToposCellLike_iff_hasFullyFaithfulInverseImage_of_compactHausdorff
    [T2Space X] [CompactSpace X] [T2Space Y] (p : C(X, Y)) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      HasFullyFaithfulInverseImage
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  ⟨fun h ↦ h.2, fun hff ↦ ⟨isProperGeometricMorphism_of_compactHausdorff p, hff⟩⟩

/-- For a continuous map `p : C(X, Y)` from a compact Hausdorff space to a Hausdorff space, literal
topos-theoretic cell-likeness is equivalent to `IsToposCellLikeMap p`. -/
theorem isToposCellLike_iff_isToposCellLikeMap_of_compactHausdorff
    [T2Space X] [CompactSpace X] [T2Space Y] (p : C(X, Y)) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      IsToposCellLikeMap p :=
  (isToposCellLike_iff_hasFullyFaithfulInverseImage_of_compactHausdorff p).trans
    ⟨fun hff ↦ ⟨p.continuous.isProperMap, hff⟩, fun h ↦ h.2⟩

/-- **HTT Warning 7.3.6.2 (locally compact ANR equivalence, 4-way TFAE).** For any proper
continuous map `p : C(X, Y)` between locally compact ANRs, the following four conditions are
unconditionally equivalent (via HTT Proposition 7.3.6.6):
1. `p_* : Shv(ULift X) ⟶ Shv(ULift Y)` is cell-like in the literal sense of HTT Definition 7.3.6.1
   (`IsToposCellLike IsProperGeometricMorphism`);
2. `IsToposCellLikeMap p` (`IsProperMap p` and `p^*` is fully faithful);
3. `RestrictsToHomotopyEquivalences p` (every open restriction `p⁻¹ U ⟶ U` is a homotopy
   equivalence);
4. `HasFiberwiseTrivialShape p` (every point fiber `p ⁻¹' {y}` has trivial sheaf shape). -/
theorem isToposCellLike_tfae_locallyCompact_anr
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)),
      IsToposCellLikeMap p,
      RestrictsToHomotopyEquivalences p,
      HasFiberwiseTrivialShape p].TFAE := by
  have h3 := CellLikeANRGeometricProperness.isToposCellLike_tfae_locallyCompact_anr hX hY hp
  have h12 := isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_isAbsoluteNeighborhoodRetract
    hX hp
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h3.out 1 2
  tfae_have 1 ↔ 4 := h3.out 1 3
  tfae_finish

/-- **HTT Warning 7.3.6.2 (compact ANR equivalence).** For ANY continuous map `p : C(X, Y)`
between compact ANRs (properness is automatic), literal topos-theoretic cell-likeness of `p_*` is
equivalent to fiberwise trivial sheaf shape (`HasFiberwiseTrivialShape p`). -/
theorem isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr
    [CompactSpace X] [CompactSpace Y]
    (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y) (p : C(X, Y)) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      HasFiberwiseTrivialShape p := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : MetrizableSpace Y := hY.metrizableSpace
  have : T2Space X := inferInstance
  have : T2Space Y := inferInstance
  exact (isToposCellLike_tfae_locallyCompact_anr hX hY p.continuous.isProperMap).out 1 4

/-- **Compact Hausdorff finite-covering-dimension equivalence.** For ANY continuous map
`p : C(X, Y)` between compact Hausdorff spaces where `Y` has finite covering dimension
`HasCoveringDimLE Y n`, literal topos-theoretic cell-likeness of `p_*` is equivalent to fiberwise
trivial sheaf shape (`HasFiberwiseTrivialShape p`), via HTT Corollary 7.3.6.5 and Theorem
7.3.1.16. -/
theorem isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n) (p : C(X, Y)) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      HasFiberwiseTrivialShape p :=
  CellLikeProperMorphisms.isToposCellLike_iff_hasFiberwiseTrivialShape hY
    (isProperGeometricMorphism_of_compactHausdorff p)

/-- **Infinite-dimensionality obstruction for Warning 7.3.6.2.** Any continuous map `p : C(X, Y)`
between compact Hausdorff spaces that has fiberwise trivial sheaf shape yet fails literal
topos-theoretic cell-likeness must have an infinite-dimensional target (`¬ HasCoveringDimLE Y n`
for every `n : ℕ`). -/
theorem not_hasCoveringDimLE_of_compactHausdorff_separation
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] {p : C(X, Y)}
    (hFib : HasFiberwiseTrivialShape p)
    (hNot : ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) (n : ℕ) :
    ¬ HasCoveringDimLE Y n := fun hdim ↦
  hNot ((isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim hdim p).2 hFib)

/-- **Non-ANR obstruction for proper maps of locally compact spaces.** A proper continuous map
`p : C(X, Y)` between locally compact spaces that has fiberwise trivial sheaf shape yet fails
literal topos-theoretic cell-likeness cannot have both `X` and `Y` ANRs. -/
theorem not_both_anr_of_proper_locallyCompact_separation
    [LocallyCompactSpace X] [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p)
    (hFib : HasFiberwiseTrivialShape p)
    (hNot : ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) :
    ¬ (IsAbsoluteNeighborhoodRetract X ∧ IsAbsoluteNeighborhoodRetract Y) := by
  rintro ⟨hX, hY⟩
  exact hNot (((isToposCellLike_tfae_locallyCompact_anr hX hY hp).out 1 4).2 hFib)

/-- **Non-ANR obstruction for Warning 7.3.6.2 on compact Hausdorff spaces.** Any continuous map
`p : C(X, Y)` between compact Hausdorff spaces that has fiberwise trivial sheaf shape yet fails
literal topos-theoretic cell-likeness cannot have both `X` and `Y` ANRs. -/
theorem not_both_anr_of_compactHausdorff_separation
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] {p : C(X, Y)}
    (hFib : HasFiberwiseTrivialShape p)
    (hNot : ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) :
    ¬ (IsAbsoluteNeighborhoodRetract X ∧ IsAbsoluteNeighborhoodRetract Y) :=
  not_both_anr_of_proper_locallyCompact_separation p.continuous.isProperMap hFib hNot

end ANRAndFiniteDim

/-! ### 3. `@Yonoha`'s compact-metric separation route (`#3912#issuecomment-8020028869`) -/

section YonohaSeparationRoute

/-! #### 3A. Trivial classical `π₀`-shape implies `HasTrivialSheafShape` -/

private theorem isSquareWithSides_map_local {C D : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {p q : C _⦋0⦌} {f : Edge p q} {g : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]}
      (hf : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← hf, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨key h.left, key h.top, key h.bottom, key h.right⟩

private theorem squareTensorVertex_app_zero_zero {C : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    s.app (op ⦋0⦌) (squareTensorVertex 0 0) = x := by
  have hpt : (SSet.const (squareTensorVertex 0 0) :
      (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) =
      stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have h1 : SSet.yonedaEquiv (SSet.const (squareTensorVertex 0 0) ≫ s) =
      s.app (op ⦋0⦌) (squareTensorVertex 0 0) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← h1, hpt, Category.assoc, ← h.left, xa.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

private theorem squareTensorVertex_app_one_one {C : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    s.app (op ⦋0⦌) (squareTensorVertex 1 1) = c := by
  have hpt : (SSet.const (squareTensorVertex 1 1) :
      (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) =
      stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have h1 : SSet.yonedaEquiv (SSet.const (squareTensorVertex 1 1) ≫ s) =
      s.app (op ⦋0⦌) (squareTensorVertex 1 1) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← h1, hpt, Category.assoc, ← h.bottom, ac.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- **General `π₀`-surjectivity criterion for trivial topos shape.** Let `q : X ⟶ 𝒮` be any
geometric morphism of ∞-topoi and `η : 𝟙 𝒮 ⟶ q_* ∘ q^*` a unit transformation (`η.IsUnit`).
Since `q^*` is left exact and `q_*` is a right adjoint, `q_* ∘ q^* : 𝒮 ⟶ 𝒮` preserves finite
limits; thus the family of unit components `{η_A : A ⟶ q_* q^* A}` is closed under fibre products
of points (`IsFiberProductClosed`). Consequently, if `η_A` is surjective on `π₀` for every
`A ∈ 𝒮`, then `η_A` is an equivalence for every `A ∈ 𝒮`, `q^*` is fully faithful, and `X` has
trivial shape (`ToposShape.HasTrivialShape X`).

This formalizes the finite-limit + iterated-loop-space mechanism of `@Yonoha`'s argument in
Hub `#3912#issuecomment-8020028869` via `IsFiberProductClosed.isIso_homMk`. -/
theorem hasTrivialShape_of_forall_surjective_unit_spacesπ₀ {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation q.inverseImage q.pushforward) (hη : η.IsUnit)
    (hsurj : ∀ K : KanCat.{u},
      Function.Surjective (spacesπ₀.map (homMk (η.component (spaces.ofKan K))))) :
    HasFullyFaithfulInverseImage q ∧ ToposShape.HasTrivialShape X := by
  have : X.Quasicategory := q.sourceTopos.quasicategory
  let T : spaces.{u} ⟶ spaces.{u} := q.inverseImage ≫ q.pushforward
  have hT_lex : IsLeftExact T :=
    LeftExactInfinityCategories.isLeftExact_comp q.leftExact q.isLeftExact_pushforward
  have h0 : ∀ a : spaces.{u} _⦋0⦌, IsEffectiveEpimorphism (η.component a) := by
    intro a
    obtain ⟨K, rfl⟩ := spaces.vertexEquiv.symm.surjective a
    rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    intro c
    obtain ⟨d, hd⟩ := hsurj K c
    exact ⟨d, (spacesπ₀_map_homMk (η.component (spaces.ofKan K)) d).symm.trans hd⟩
  have hclosed : IsFiberProductClosed (fun a : spaces.{u} _⦋0⦌ ↦ η.component a) := by
    intro a x x'
    let A : KanCat.{u} := spaces.vertexEquiv a
    have ha : spaces.ofKan A = a := spaces.vertexEquiv.symm_apply_apply a
    let u₁ : Edge (spaces.ofKan onePointSpace.{u}) a :=
      (spacesEdgeOfHom (pointHom (Y := A) x)).ofEq rfl ha
    let u₂ : Edge (spaces.ofKan onePointSpace.{u}) a :=
      (spacesEdgeOfHom (pointHom (Y := A) x')).ofEq rfl ha
    obtain ⟨g₀, p₁, p₂, s, hs_pb, hs_sides⟩ :=
      exists_isPullbackSquare_isSquareWithSides spaces_arrowTarget_isCartesianFibration u₁ u₂
    let K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u} :=
      (s ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
    have hK₀ : SSet.ι₀ ≫ K = s := by
      dsimp only [K]
      rw [SSet.ι₀_comp_assoc, η.h₀, Category.comp_id]
    have hK₁ : SSet.ι₁ ≫ K = s ≫ T := by
      dsimp only [K]
      rw [SSet.ι₁_comp_assoc, η.h₁]
    have hEdgeAt : ∀ (v : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) (z : spaces.{u} _⦋0⦌),
        s.app (op ⦋0⦌) v = z →
        lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
          SSet.yonedaEquiv.symm (η.component z).edge := by
      intro v z hv
      rw [η.component_yoneda z]
      dsimp only [K]
      rw [← Category.assoc]
      refine congrArg (· ≫ η.h) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, hv]
        simp [IntervalCorrespondence.intervalEdge]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        simp [IntervalCorrespondence.intervalEdge]
    have hs00 : s.app (op ⦋0⦌) (squareTensorVertex 0 0) = g₀ :=
      squareTensorVertex_app_zero_zero hs_sides
    have hs11 : s.app (op ⦋0⦌) (squareTensorVertex 1 1) = a :=
      squareTensorVertex_app_one_one hs_sides
    have hpt_eq : ∀ (y : A.obj _⦋0⦌)
        (p : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj _⦋0⦌),
        π₀.mk ((spacesHom ((spacesEdgeOfHom (pointHom (Y := A) y)).ofEq rfl ha)).hom.app (op ⦋0⦌) p) =
          π₀.mk ((spacesHom (Edge.id a)).hom.app (op ⦋0⦌) y) := by
      intro y p
      have h1 : π₀.mk ((spacesHom ((spacesEdgeOfHom (pointHom (Y := A) y)).ofEq rfl ha)).hom.app (op ⦋0⦌) p) =
          π₀.mk y := by
        have hstep : spacesπ₀.map (homMk ((spacesEdgeOfHom (pointHom (Y := A) y)).ofEq rfl ha))
            (π₀.mk p) =
            π₀.mk ((spacesHom ((spacesEdgeOfHom (pointHom (Y := A) y)).ofEq rfl ha)).hom.app (op ⦋0⦌) p) := by
          rw [spacesπ₀_map_homMk, mapπ₀_mk]
        rw [← hstep]
        have aux : ∀ {z₁ z₂ : spaces.{u} _⦋0⦌} (hz : z₁ = z₂)
            (e : Edge (spaces.ofKan onePointSpace.{u}) z₁),
            HEq (spacesπ₀.map (homMk (e.ofEq rfl hz)) (π₀.mk p))
              (spacesπ₀.map (homMk e) (π₀.mk p)) := by
          rintro z₁ _ rfl e
          rfl
        have h2 := eq_of_heq (aux ha (spacesEdgeOfHom (pointHom (Y := A) y)))
        have h3 : spacesπ₀.map (homMk (spacesEdgeOfHom (pointHom (Y := A) y))) (π₀.mk p) =
            π₀.mk y := by
          rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom, mapπ₀_mk]
          change π₀.mk ((SSet.const (X := onePointSpace.{u}.obj) y).app (op ⦋0⦌) p) = π₀.mk y
          change π₀.mk (A.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = π₀.mk y
          rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
          rfl
        exact h2.trans h3
      have h2 : π₀.mk ((spacesHom (Edge.id a)).hom.app (op ⦋0⦌) y) = π₀.mk y := by
        have hstep : spacesπ₀.map (homMk (Edge.id a)) (π₀.mk y) =
            π₀.mk ((spacesHom (Edge.id a)).hom.app (op ⦋0⦌) y) := by
          rw [spacesπ₀_map_homMk, mapπ₀_mk]
        rw [← hstep, HomotopyCategory.homMk_id, spacesπ₀.map_id]
        rfl
      exact h1.trans h2.symm
    refine ⟨K, a, T.app (op ⦋0⦌) a, η.component a,
      Edge.id a, Edge.id (T.app (op ⦋0⦌) a),
      by rw [HomotopyCategory.homMk_id]; infer_instance,
      by rw [HomotopyCategory.homMk_id]; infer_instance,
      by rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.comp_id, Category.id_comp],
      g₀, spaces.ofKan onePointSpace.{u}, spaces.ofKan onePointSpace.{u},
      T.app (op ⦋0⦌) g₀, T.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}),
      T.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}),
      u₁, u₂, u₁.map T, u₂.map T, p₁, p₂, p₁.map T, p₂.map T,
      η.component g₀, g₀, Iso.refl _, Iso.refl _,
      hK₀.symm ▸ hs_pb,
      hK₁.symm ▸ UniversalToposSheafMorphisms.isPullbackSquare_postcomp_of_isLeftExact hT_lex hs_pb,
      hK₀.symm ▸ hs_sides,
      hK₁.symm ▸ isSquareWithSides_map_local hs_sides T,
      isFinal_onePointSpace, isFinal_onePointSpace,
      SliceClassification.isFinal_app_of_isLeftExact hT_lex isFinal_onePointSpace,
      SliceClassification.isFinal_app_of_isLeftExact hT_lex isFinal_onePointSpace,
      hEdgeAt (squareTensorVertex 1 1) a hs11,
      hEdgeAt (squareTensorVertex 0 0) g₀ hs00,
      fun p ↦ hpt_eq x p,
      fun p ↦ hpt_eq x' p,
      by simp⟩
  have hff : HasFullyFaithfulInverseImage q :=
    (η.isFullyFaithful_iff_isIso_component hη).2 fun a ↦ hclosed.isIso_homMk h0 a
  exact ⟨hff, (ToposShape.hasTrivialShape_iff_isFullyFaithful q).2 hff⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Trivial classical `π₀`-shape implies `HasTrivialSheafShape` (surjective form).**
Let `F` be a paracompact Hausdorff space such that, for every Kan complex `K`, precomposition along
`const : F ⟶ PUnit` is surjective on `π₀ (Map_Top(PUnit, |K|)) → π₀ (Map_Top(F, |K|))`. Then
`F` has trivial sheaf shape (`HasTrivialSheafShape (ULift F)`). -/
theorem hasTrivialSheafShape_of_forall_surjective_mapπ₀_pre
    {F : Type u} [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
    (hsurj : ∀ (K : SSet.{u}) [K.KanComplex],
      Function.Surjective (SSet.mapπ₀
        (ShapeMappingTests.pre (T := |K|) (ContinuousMap.const F PUnit.unit)))) :
    HasTrivialSheafShape (ULift.{u + 1} F) := by
  let qF := ToposShape.globalSectionsMorphism (ULift.{u + 1} F)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 qF.adjunction
  obtain ⟨adjF, hadjF⟩ := hη.hasPointwiseCounit.exists_adjunction
  have hpi : ∀ K : KanCat.{u},
      Function.Surjective (spacesπ₀.map (homMk (η.component (spaces.ofKan K)))) := by
    intro K
    let : K.obj.KanComplex := K.property
    let q : C(F, PUnit.{u + 1}) := ContinuousMap.const F PUnit.unit
    -- Identify `η_K` with `constantSections F K ⊤` via `leftAdjointConstantSectionsIso_spec`.
    have hspec := leftAdjointConstantSectionsIso_spec F adjF K
    have hunit : homMk (η.component (spaces.ofKan K)) ≫
        (mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} F) spaces.{u})).map
          (leftAdjointConstantSectionsIso F adjF K).hom =
        homMk (constantSectionsSheafEdge (TopCat.of F) K) := by
      rw [← hadjF (spaces.ofKan K)]
      exact (adjF.homEquiv_unit (X := HomotopyCategory.mk (spaces.ofKan K))
        (Y := HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of F) K.obj)))
        (f := (leftAdjointConstantSectionsIso F adjF K).hom)).symm.trans hspec
    -- For `PUnit`, `constantSections PUnit K ⊤` is an isomorphism in `ho(spaces)` because `PUnit`
    -- has trivial sheaf shape.
    have hPUnitTriv : HasTrivialSheafShape (ULift.{u + 1} PUnit.{u + 1}) :=
      hasTrivialSheafShape_of_subsingleton
    have hPUnitFF : SimplicialMap.IsFullyFaithful
        (constantSheafFunctor (ULift.{u + 1} PUnit.{u + 1})) :=
      (ToposShape.hasTrivialShape_iff_isFullyFaithful
        (ToposShape.globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1}))).1
          ((ToposShape.hasTrivialShape_sheavesOfSpace_iff (ULift.{u + 1} PUnit.{u + 1})).2
            hPUnitTriv)
    obtain ⟨adjP⟩ :=
      (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} PUnit.{u + 1})).nonempty_adjunction
    have hPUnitIso : IsIso (homMk (constantSectionsSheafEdge (TopCat.of PUnit.{u + 1}) K)) := by
      have hspecP := leftAdjointConstantSectionsIso_spec PUnit.{u + 1} adjP K
      have huP : IsIso (adjP.unit.app (HomotopyCategory.mk (spaces.ofKan K))) :=
        ((constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} PUnit.{u + 1})).isFullyFaithful_iff_isIso_unit
          adjP).1 hPUnitFF _
      have hunitP : adjP.unit.app (HomotopyCategory.mk (spaces.ofKan K)) ≫
          (mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
            (leftAdjointConstantSectionsIso PUnit.{u + 1} adjP K).hom =
          homMk (constantSectionsSheafEdge (TopCat.of PUnit.{u + 1}) K) :=
        (adjP.homEquiv_unit (X := HomotopyCategory.mk (spaces.ofKan K))
          (Y := HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of PUnit.{u + 1}) K.obj)))
          (f := (leftAdjointConstantSectionsIso PUnit.{u + 1} adjP K).hom)).symm.trans hspecP
      rw [← hunitP]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ huP
        ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).mapIso
          (leftAdjointConstantSectionsIso PUnit.{u + 1} adjP K)).isIso_hom
    -- `constantSections F K ⊤` factors as `constantSections PUnit K ⊤ ≫ singularPrecomp (topPreimageMap q)`.
    have hfac : constantSections (TopCat.of PUnit.{u + 1}) K.obj ⊤ ≫
        ShapeMappingTests.singularPrecomp (T := |K.obj|) (ShapeMappingTests.topPreimageMap q) =
        constantSections (TopCat.of F) K.obj ⊤ := by
      ext n a
      apply Subtype.ext
      ext z
      rfl
    have hSurjP : Function.Surjective (SSet.mapπ₀ (constantSections (TopCat.of PUnit.{u + 1}) K.obj ⊤)) := by
      have h1 : Function.Bijective (spacesπ₀.map (homMk (constantSectionsSheafEdge (TopCat.of PUnit.{u + 1}) K))) :=
        (isIso_iff_bijective _).1 (Functor.map_isIso spacesπ₀ _)
      have he : (constantSectionsSheafEdge (TopCat.of PUnit.{u + 1}) K).edge =
          (spacesEdgeOfHom (X := K)
            (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K.obj| PUnit.{u + 1}) ⊤,
              relativeSingularSet_kanComplex _ ⊤⟩)
            (ObjectProperty.homMk (constantSections (TopCat.of PUnit.{u + 1}) K.obj ⊤))).edge :=
        constantSectionsSheafEdge_edge (TopCat.of PUnit.{u + 1}) K
      have htgt : ((sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf (trivialRealizationOver (TopCat.of PUnit.{u + 1}) K.obj))) =
          spaces.ofKan ⟨relativeSingularSet (ShapeMappingTests.productOver |K.obj| PUnit.{u + 1}) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩ := by
        have := (constantSectionsSheafEdge (TopCat.of PUnit.{u + 1}) K).tgt_eq
        rw [he] at this
        exact this.symm.trans (spacesEdgeOfHom _).tgt_eq
      have aux : ∀ {z₁ z₂ : spaces.{u} _⦋0⦌} (hz : z₁ = z₂)
          (e₁ : Edge (spaces.ofKan K) z₁) (e₂ : Edge (spaces.ofKan K) z₂),
          e₁.edge = e₂.edge →
          Function.Surjective (spacesπ₀.map (homMk e₁)) →
          Function.Surjective (spacesπ₀.map (homMk e₂)) := by
        rintro z₁ _ rfl e₁ e₂ hEq hS
        obtain rfl : e₁ = e₂ := Edge.ext hEq
        exact hS
      have hS2 := aux htgt _ _ he h1.2
      intro y
      obtain ⟨x, hx⟩ := hS2 y
      refine ⟨x, ?_⟩
      have h2 : spacesπ₀.map (homMk (spacesEdgeOfHom (X := K)
          (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K.obj| PUnit.{u + 1}) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩)
          (ObjectProperty.homMk (constantSections (TopCat.of PUnit.{u + 1}) K.obj ⊤)))) x =
          SSet.mapπ₀ (constantSections (TopCat.of PUnit.{u + 1}) K.obj ⊤) x := by
        rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
        rfl
      exact h2.symm.trans hx
    have hSurjPre : Function.Surjective (SSet.mapπ₀
        (ShapeMappingTests.singularPrecomp (T := |K.obj|) (ShapeMappingTests.topPreimageMap q))) := by
      have hsq := ShapeMappingTests.topSectionIso_pre (T := |K.obj|) q
      have hIsoF : Function.Bijective (SSet.mapπ₀ (ShapeMappingTests.topSectionIso F |K.obj|).hom) :=
        (isIso_iff_bijective _).1 (Functor.map_isIso SSet.π₀Functor _)
      have hIsoP : Function.Bijective (SSet.mapπ₀ (ShapeMappingTests.topSectionIso PUnit.{u + 1} |K.obj|).hom) :=
        (isIso_iff_bijective _).1 (Functor.map_isIso SSet.π₀Functor _)
      intro y
      obtain ⟨z, hz⟩ := hsurj K.obj (SSet.mapπ₀ (ShapeMappingTests.topSectionIso F |K.obj|).hom y)
      obtain ⟨x, hx⟩ := hIsoP.2 z
      refine ⟨x, hIsoF.1 ?_⟩
      rw [← SSet.mapπ₀_comp_apply, hsq, SSet.mapπ₀_comp_apply, hx, hz]
    have hSurjF : Function.Surjective (SSet.mapπ₀ (constantSections (TopCat.of F) K.obj ⊤)) := by
      intro y
      obtain ⟨z, hz⟩ := hSurjPre y
      obtain ⟨x, hx⟩ := hSurjP z
      refine ⟨x, ?_⟩
      rw [← hfac, SSet.mapπ₀_comp_apply, hx, hz]
    -- Transport surjectivity back across `leftAdjointConstantSectionsIso F adjF K`.
    have hSurjEdge : Function.Surjective (spacesπ₀.map (homMk (constantSectionsSheafEdge (TopCat.of F) K))) := by
      have he : (constantSectionsSheafEdge (TopCat.of F) K).edge =
          (spacesEdgeOfHom (X := K)
            (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K.obj| F) ⊤,
              relativeSingularSet_kanComplex _ ⊤⟩)
            (ObjectProperty.homMk (constantSections (TopCat.of F) K.obj ⊤))).edge :=
        constantSectionsSheafEdge_edge (TopCat.of F) K
      have htgt : ((sheafGlobalSections (ULift.{u + 1} F) spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf (trivialRealizationOver (TopCat.of F) K.obj))) =
          spaces.ofKan ⟨relativeSingularSet (ShapeMappingTests.productOver |K.obj| F) ⊤,
            relativeSingularSet_kanComplex _ ⊤⟩ := by
        have := (constantSectionsSheafEdge (TopCat.of F) K).tgt_eq
        rw [he] at this
        exact this.symm.trans (spacesEdgeOfHom _).tgt_eq
      have aux : ∀ {z₁ z₂ : spaces.{u} _⦋0⦌} (hz : z₁ = z₂)
          (e₁ : Edge (spaces.ofKan K) z₁) (e₂ : Edge (spaces.ofKan K) z₂),
          e₁.edge = e₂.edge →
          Function.Surjective (spacesπ₀.map (homMk e₂)) →
          Function.Surjective (spacesπ₀.map (homMk e₁)) := by
        rintro z₁ _ rfl e₁ e₂ hEq hS
        obtain rfl : e₁ = e₂ := Edge.ext hEq
        exact hS
      refine aux htgt _ _ he fun y ↦ ?_
      obtain ⟨x, hx⟩ := hSurjF y
      refine ⟨x, ?_⟩
      rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
      exact hx
    have hIsoRight : Function.Bijective (spacesπ₀.map
        ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} F) spaces.{u})).map
          (leftAdjointConstantSectionsIso F adjF K).hom)) :=
      (isIso_iff_bijective _).1
        (spacesπ₀.mapIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} F) spaces.{u})).mapIso
          (leftAdjointConstantSectionsIso F adjF K))).isIso_hom
    intro y
    obtain ⟨x, hx⟩ := hSurjEdge
      (spacesπ₀.map ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} F) spaces.{u})).map
        (leftAdjointConstantSectionsIso F adjF K).hom) y)
    refine ⟨x, hIsoRight.1 ?_⟩
    exact (Functor.map_comp_apply spacesπ₀ (homMk (η.component (spaces.ofKan K)))
      ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} F) spaces.{u})).map
        (leftAdjointConstantSectionsIso F adjF K).hom) x).symm.trans
      ((congrArg (fun φ ↦ spacesπ₀.map φ x) hunit).trans hx)
  exact (ToposShape.hasTrivialShape_sheavesOfSpace_iff (ULift.{u + 1} F)).1
    (hasTrivialShape_of_forall_surjective_unit_spacesπ₀ qF η hη hpi).2

/-- **Trivial classical `π₀`-shape implies `HasTrivialSheafShape` (bijective form).**
Following `@Yonoha` (`#3912#issuecomment-8020028869`): if `F` is paracompact Hausdorff and
`SSet.mapπ₀ (ShapeMappingTests.pre (T := |K|) (const F PUnit.unit))` is bijective for every Kan
complex `K`, then `F` has trivial sheaf shape (`HasTrivialSheafShape (ULift F)`). -/
theorem hasTrivialSheafShape_of_forall_bijective_mapπ₀_pre
    {F : Type u} [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
    (hbij : ∀ (K : SSet.{u}) [K.KanComplex],
      Function.Bijective (SSet.mapπ₀
        (ShapeMappingTests.pre (T := |K|) (ContinuousMap.const F PUnit.unit)))) :
    HasTrivialSheafShape (ULift.{u + 1} F) :=
  hasTrivialSheafShape_of_forall_surjective_mapπ₀_pre fun K _ ↦ (hbij K).2

/-- **Null-homotopy criterion for trivial sheaf shape.** If `F` is a paracompact Hausdorff space
such that every continuous map `F ⟶ |K|` into the geometric realization of every Kan complex `K`
is null-homotopic, then `F` has trivial sheaf shape (`HasTrivialSheafShape (ULift F)`). -/
theorem hasTrivialSheafShape_of_forall_nullHomotopic
    {F : Type u} [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
    (hnull : ∀ (K : SSet.{u}) [K.KanComplex] (f : C(F, |K|)),
      ∃ z : |K|, f.Homotopic (ContinuousMap.const F z)) :
    HasTrivialSheafShape (ULift.{u + 1} F) := by
  refine hasTrivialSheafShape_of_forall_surjective_mapπ₀_pre fun K _ c ↦ ?_
  obtain ⟨f, rfl⟩ := ShapeMappingTests.vertex_surj c
  obtain ⟨z, hz⟩ := hnull K f
  refine ⟨π₀.mk (ShapeMappingTests.vertex (ContinuousMap.const PUnit.{u + 1} z)), ?_⟩
  rw [ShapeMappingTests.pre_vertex]
  have hcomp : (ContinuousMap.const PUnit.{u + 1} z).comp (ContinuousMap.const F PUnit.unit) =
      ContinuousMap.const F z := by
    ext x
    rfl
  rw [hcomp, ShapeMappingTests.vertex_iff]
  exact hz.symm

/-- **Characterization of trivial sheaf shape for paracompact Hausdorff spaces.** A paracompact
Hausdorff space `F` has trivial sheaf shape (`HasTrivialSheafShape (ULift F)`) if and only if every
continuous map `F ⟶ |K|` into the geometric realization of every Kan complex `K` is null-homotopic.
Combines `CellLikeANRHaver.nullHomotopic_of_hasTrivialSheafShape_kan` (forward direction) with
`@Yonoha`'s finite-limit connectivity upgrade (backward direction). -/
theorem hasTrivialSheafShape_iff_forall_nullHomotopic
    {F : Type u} [TopologicalSpace F] [T2Space F] [ParacompactSpace F] :
    HasTrivialSheafShape (ULift.{u + 1} F) ↔
      ∀ (K : SSet.{u}) [K.KanComplex] (f : C(F, |K|)),
        ∃ z : |K|, f.Homotopic (ContinuousMap.const F z) :=
  ⟨fun hF K _ f ↦ CellLikeANRHaver.nullHomotopic_of_hasTrivialSheafShape_kan hF K f,
    hasTrivialSheafShape_of_forall_nullHomotopic⟩

/-! #### 3B. Non-factoring / non-null-homotopic obstructions via HTT 7.1.6.8 -/

section NonFactoringObstructions

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

/-- **Non-factoring obstruction against `IsShapeEquivalence` (via HTT 7.1.6.8).** If `p : C(X, Y)`
is a continuous map of paracompact Hausdorff spaces and `φ : C(X, |K|)` into the geometric
realization of a Kan complex `K` does not factor through `p` up to homotopy, then `p` does not
induce a shape equivalence `Shv(ULift X) ⟶ Shv(ULift Y)`. -/
theorem not_isShapeEquivalence_of_not_factors_up_to_homotopy {p : C(X, Y)}
    {K : SSet.{u}} [K.KanComplex] (φ : C(X, |K|))
    (hφ : ∀ g : C(Y, |K|), ¬ φ.Homotopic (g.comp p)) :
    ¬ ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} Y)) := by
  intro hShape
  have hsurj := (ToposShape.bijective_mapπ₀_pre_of_isShapeEquivalence p hShape K).2
  obtain ⟨c, hc⟩ := hsurj (π₀.mk (ShapeMappingTests.vertex φ))
  obtain ⟨g, rfl⟩ := ShapeMappingTests.vertex_surj c
  rw [ShapeMappingTests.pre_vertex, ShapeMappingTests.vertex_iff] at hc
  exact hφ g hc.symm

/-- **Non-factoring obstruction against `HasFullyFaithfulInverseImage`.** Under the hypotheses of
`not_isShapeEquivalence_of_not_factors_up_to_homotopy`, the inverse image `p^* : Shv(Y) ⟶ Shv(X)`
is not fully faithful (via HTT Remark 7.3.6.3 and Proposition 7.1.6.8). -/
theorem not_hasFullyFaithfulInverseImage_of_not_factors_up_to_homotopy {p : C(X, Y)}
    {K : SSet.{u}} [K.KanComplex] (φ : C(X, |K|))
    (hφ : ∀ g : C(Y, |K|), ¬ φ.Homotopic (g.comp p)) :
    ¬ HasFullyFaithfulInverseImage
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := fun hff ↦
  not_isShapeEquivalence_of_not_factors_up_to_homotopy φ hφ
    (ToposShape.isShapeEquivalence_of_isFullyFaithful _ _ hff)

/-- **Non-factoring obstruction against literal `IsToposCellLike IsProperGeometricMorphism`.** -/
theorem not_isToposCellLike_of_not_factors_up_to_homotopy {p : C(X, Y)}
    {K : SSet.{u}} [K.KanComplex] (φ : C(X, |K|))
    (hφ : ∀ g : C(Y, |K|), ¬ φ.Homotopic (g.comp p)) :
    ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := fun h ↦
  not_hasFullyFaithfulInverseImage_of_not_factors_up_to_homotopy φ hφ h.2

/-- **Contractible-target non-null-homotopy obstruction (`@Yonoha` `#3912#issuecomment-8020028869`,
bullet 3).** Let `p : C(X, Y)` be a continuous map of paracompact Hausdorff spaces with `Y`
contractible. If there exist a Kan complex `K` and a continuous map `φ : C(X, |K|)` that is not
null-homotopic, then `p` fails to be a shape equivalence, fails `HasFullyFaithfulInverseImage`,
fails `IsToposCellLikeMap`, and fails literal `IsToposCellLike IsProperGeometricMorphism`. -/
theorem not_isToposCellLike_of_contractible_target_nonNullHomotopic [ContractibleSpace Y]
    {p : C(X, Y)} {K : SSet.{u}} [K.KanComplex] (φ : C(X, |K|))
    (hφ : ∀ z : |K|, ¬ φ.Homotopic (ContinuousMap.const X z)) :
    ¬ ToposShape.IsShapeEquivalence
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
        (ToposShape.globalSectionsMorphism (ULift.{u + 1} Y)) ∧
      ¬ HasFullyFaithfulInverseImage
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ∧
      ¬ IsToposCellLikeMap p ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have hnoFac : ∀ g : C(Y, |K|), ¬ φ.Homotopic (g.comp p) := by
    intro g hgp
    obtain ⟨z, hz⟩ := (_root_.id_nullhomotopic Y).comp_right g
    have hgconst : g.Homotopic (ContinuousMap.const Y z) := by
      simpa [ContinuousMap.comp_id] using hz
    have hcomp : (g.comp p).Homotopic (ContinuousMap.const X z) := by
      have h1 := hgconst.comp (ContinuousMap.Homotopic.refl p)
      have heq : (ContinuousMap.const Y z).comp p = ContinuousMap.const X z := by
        ext x
        rfl
      exact heq ▸ h1
    exact hφ z (hgp.trans hcomp)
  have hnotShape := not_isShapeEquivalence_of_not_factors_up_to_homotopy φ hnoFac
  have hnotFF := not_hasFullyFaithfulInverseImage_of_not_factors_up_to_homotopy φ hnoFac
  exact ⟨hnotShape, hnotFF, fun h ↦ hnotFF h.2, fun h ↦ hnotFF h.2⟩

/-- Variant of `not_isToposCellLike_of_contractible_target_nonNullHomotopic` for any target space
`A` homotopy equivalent to `|K|` for a Kan complex `K` (for example, a compact polyhedron with
`K = Sing(A)` as in `@Yonoha`'s `#3912#issuecomment-8020028869`). -/
theorem not_isToposCellLike_of_contractible_target_nonNullHomotopic_homotopyEquiv_kan
    [ContractibleSpace Y] {p : C(X, Y)} {A : Type u} [TopologicalSpace A]
    {K : SSet.{u}} [K.KanComplex] (e : ContinuousMap.HomotopyEquiv A |K|)
    (φ : C(X, A)) (hφ : ∀ a : A, ¬ φ.Homotopic (ContinuousMap.const X a)) :
    ¬ ToposShape.IsShapeEquivalence
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
        (ToposShape.globalSectionsMorphism (ULift.{u + 1} Y)) ∧
      ¬ HasFullyFaithfulInverseImage
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ∧
      ¬ IsToposCellLikeMap p ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  refine not_isToposCellLike_of_contractible_target_nonNullHomotopic (e.toFun.comp φ) fun z hz ↦ ?_
  have h1 : (e.invFun.comp (e.toFun.comp φ)).Homotopic φ := by
    have hassoc : e.invFun.comp (e.toFun.comp φ) = (e.invFun.comp e.toFun).comp φ := rfl
    rw [hassoc]
    simpa [ContinuousMap.id_comp] using e.left_inv.comp (ContinuousMap.Homotopic.refl φ)
  have h2 : (e.invFun.comp (e.toFun.comp φ)).Homotopic (ContinuousMap.const X (e.invFun z)) := by
    have hc : e.invFun.comp (ContinuousMap.const X z) = ContinuousMap.const X (e.invFun z) := by
      ext x
      rfl
    rw [← hc]
    exact (ContinuousMap.Homotopic.refl e.invFun).comp hz
  exact hφ (e.invFun z) (h1.symm.trans h2)

/-- Variant of `not_isToposCellLike_of_contractible_target_nonNullHomotopic` for any realized
simplicial set `|S|` (using `K = Sing(|S|)` via `realizedSingularCounitHomotopyEquiv S`). -/
theorem not_isToposCellLike_of_contractible_target_nonNullHomotopic_realization
    [ContractibleSpace Y] {p : C(X, Y)} (S : SSet.{u})
    (φ : C(X, |S|)) (hφ : ∀ s : |S|, ¬ φ.Homotopic (ContinuousMap.const X s)) :
    ¬ ToposShape.IsShapeEquivalence
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
        (ToposShape.globalSectionsMorphism (ULift.{u + 1} Y)) ∧
      ¬ HasFullyFaithfulInverseImage
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ∧
      ¬ IsToposCellLikeMap p ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  have : (TopCat.toSSet.obj |S|).KanComplex := singularSet_kanComplex |S|
  not_isToposCellLike_of_contractible_target_nonNullHomotopic_homotopyEquiv_kan
    (realizedSingularCounitHomotopyEquiv S).symm φ hφ

end NonFactoringObstructions

/-! #### 3C. Structured Sakai (2011) topological input spec & unconditional assembly -/

/-- **Structured topological input specification for HTT Warning 7.3.6.2 (compact metric
separation).** Encodes the two topological inputs of Sakai's corrected Taylor construction
(K. Sakai, *A corrected proof of J. L. Taylor's counterexample in shape theory*, Glasnik
Matematički 46(66) (2011), pp. 483–487, <https://hrcak.srce.hr/file/110169>) isolated by `@Yonoha`
in Hub `#3912#issuecomment-8020028869`:

1. Two compact metric spaces `X` and `Y` (in Sakai: `T` and the Hilbert cube `Q`), with `Y`
   contractible, and a continuous map `p : C(X, Y)`.
2. **Fiberwise trivial classical `π₀`-shape**: for every point `y : Y` and every Kan complex `K`,
   every continuous map from the actual fibre `p ⁻¹' {y}` to `|K|` is null-homotopic (which holds
   for nonempty compact metric fibres of trivial classical shape via finite CW approximation).
3. **Non-null-homotopic projection**: a Kan complex `K` (in Sakai: `Sing(A)` for a compact
   polyhedron `A`) and a continuous map `φ : C(X, |K|)` that is not null-homotopic.

No axioms or `sorry` are assumed; constructing an inhabitant of this structure is the single
remaining topological step needed to promote `docs/ledger.csv` row `7.3.6.2` to `proved`. -/
structure SakaiCompactMetricSeparationInput where
  /-- Compact metric source space (Sakai's inverse-limit space `T`). -/
  X : Type u
  /-- Compact metric target space (Sakai's Hilbert cube `Q`). -/
  Y : Type u
  metricX : MetricSpace X
  compactX : CompactSpace X
  metricY : MetricSpace Y
  compactY : CompactSpace Y
  contractibleY : ContractibleSpace Y
  /-- Continuous map `p : X ⟶ Y` (automatically topologically proper). -/
  p : C(X, Y)
  /-- Every continuous map from every actual point fibre `p ⁻¹' {y}` into the geometric
  realization of a Kan complex is null-homotopic (trivial classical `π₀`-shape). -/
  fiber_nullHomotopic :
    ∀ (y : Y) (K : SSet.{u}) [K.KanComplex] (f : C(p ⁻¹' {y}, |K|)),
      ∃ z : |K|, f.Homotopic (ContinuousMap.const _ z)
  /-- Target Kan complex witnessing the non-null-homotopic map (Sakai's `Sing(A)`). -/
  K : SSet.{u}
  kanK : K.KanComplex
  /-- Continuous map `φ : X ⟶ |K|` that is not null-homotopic (Sakai's first projection
  `T ⟶ A ≃ₕ |Sing(A)|`). -/
  φ : C(X, |K|)
  not_nullHomotopic_φ : ∀ z : |K|, ¬ φ.Homotopic (ContinuousMap.const X z)

namespace SakaiCompactMetricSeparationInput

attribute [instance] metricX compactX metricY compactY contractibleY kanK

/-- The map `S.p : S.X ⟶ S.Y` is topologically proper (compact to Hausdorff). -/
theorem isProperMap (S : SakaiCompactMetricSeparationInput.{u}) : IsProperMap S.p :=
  S.p.continuous.isProperMap

/-- The induced geometric morphism `S.p_* : Shv(ULift S.X) ⟶ Shv(ULift S.Y)` is proper in the
literal sense of HTT Definition 7.3.1.4 (via HTT Theorem 7.3.1.16). -/
theorem isProperGeometricMorphism (S : SakaiCompactMetricSeparationInput.{u}) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) :=
  isProperGeometricMorphism_of_compactHausdorff S.p

/-- Every actual point fibre `S.p ⁻¹' {y}` has trivial sheaf shape (`HasFiberwiseTrivialShape`),
upgraded unconditionally from `S.fiber_nullHomotopic` via `@Yonoha`'s finite-limit connectivity
bridge. -/
theorem hasFiberwiseTrivialShape (S : SakaiCompactMetricSeparationInput.{u}) :
    HasFiberwiseTrivialShape S.p := by
  intro y
  have hClosed : IsClosed (S.p ⁻¹' {y}) := isClosed_singleton.preimage S.p.continuous
  have : CompactSpace (S.p ⁻¹' {y}) := isCompact_iff_compactSpace.1 hClosed.isCompact
  exact hasTrivialSheafShape_of_forall_nullHomotopic (S.fiber_nullHomotopic y)

/-- `S.p` does not induce a shape equivalence `Shv(ULift S.X) ⟶ Shv(ULift S.Y)`. -/
theorem not_isShapeEquivalence (S : SakaiCompactMetricSeparationInput.{u}) :
    ¬ ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} S.Y)) :=
  (not_isToposCellLike_of_contractible_target_nonNullHomotopic S.φ S.not_nullHomotopic_φ).1

/-- `S.p^* : Shv(ULift S.Y) ⟶ Shv(ULift S.X)` is not fully faithful. -/
theorem not_hasFullyFaithfulInverseImage (S : SakaiCompactMetricSeparationInput.{u}) :
    ¬ HasFullyFaithfulInverseImage
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) :=
  (not_isToposCellLike_of_contractible_target_nonNullHomotopic S.φ S.not_nullHomotopic_φ).2.1

/-- `S.p` fails `IsToposCellLikeMap`. -/
theorem not_isToposCellLikeMap (S : SakaiCompactMetricSeparationInput.{u}) :
    ¬ IsToposCellLikeMap S.p :=
  (not_isToposCellLike_of_contractible_target_nonNullHomotopic S.φ S.not_nullHomotopic_φ).2.2.1

/-- `S.p_* : Shv(ULift S.X) ⟶ Shv(ULift S.Y)` fails literal topos-theoretic cell-likeness
(`IsToposCellLike IsProperGeometricMorphism`). -/
theorem not_isToposCellLike (S : SakaiCompactMetricSeparationInput.{u}) :
    ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) :=
  (not_isToposCellLike_of_contractible_target_nonNullHomotopic S.φ S.not_nullHomotopic_φ).2.2.2

/-- The compact metric target `S.Y` must be infinite-dimensional (`¬ HasCoveringDimLE S.Y n` for
all `n : ℕ`). -/
theorem not_hasCoveringDimLE (S : SakaiCompactMetricSeparationInput.{u}) (n : ℕ) :
    ¬ HasCoveringDimLE S.Y n :=
  not_hasCoveringDimLE_of_compactHausdorff_separation S.hasFiberwiseTrivialShape
    S.not_isToposCellLike n

/-- The compact metric spaces `S.X` and `S.Y` cannot both be ANRs. -/
theorem not_both_anr (S : SakaiCompactMetricSeparationInput.{u}) :
    ¬ (IsAbsoluteNeighborhoodRetract S.X ∧ IsAbsoluteNeighborhoodRetract S.Y) :=
  not_both_anr_of_compactHausdorff_separation S.hasFiberwiseTrivialShape S.not_isToposCellLike

/-- **Unconditional assembly of HTT Warning 7.3.6.2 separation from Sakai's topological inputs.**
Discharges all topos-theoretic, shape-theoretic, dimensional, and ANR conclusions simultaneously
from any inhabitant `S : SakaiCompactMetricSeparationInput`. -/
theorem separation_conclusions (S : SakaiCompactMetricSeparationInput.{u}) :
    IsProperMap S.p ∧
      IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) ∧
      HasFiberwiseTrivialShape S.p ∧
      ¬ ToposShape.IsShapeEquivalence
          (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p))
          (ToposShape.globalSectionsMorphism (ULift.{u + 1} S.Y)) ∧
      ¬ HasFullyFaithfulInverseImage
          (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) ∧
      ¬ IsToposCellLikeMap S.p ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
          (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} S.p)) ∧
      (∀ n : ℕ, ¬ HasCoveringDimLE S.Y n) ∧
      ¬ (IsAbsoluteNeighborhoodRetract S.X ∧ IsAbsoluteNeighborhoodRetract S.Y) :=
  ⟨S.isProperMap, S.isProperGeometricMorphism, S.hasFiberwiseTrivialShape,
    S.not_isShapeEquivalence, S.not_hasFullyFaithfulInverseImage, S.not_isToposCellLikeMap,
    S.not_isToposCellLike, S.not_hasCoveringDimLE, S.not_both_anr⟩

end SakaiCompactMetricSeparationInput

end YonohaSeparationRoute

end

end HigherToposTheory.CellLikeWarningBridge
