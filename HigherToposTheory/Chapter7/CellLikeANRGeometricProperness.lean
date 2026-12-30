module

public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.CompletelyRegularCompactification
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import Mathlib.Topology.Separation.CompletelyRegular

import HigherToposTheory.Chapter7.CellLikeANRCWHomotopyType
import HigherToposTheory.Chapter7.CellLikeANRHaverProof
import HigherToposTheory.Chapter7.CellLikeANRSections
import HigherToposTheory.Chapter7.ProperTopologicalMaps
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Literal geometric properness and cell-like condition (1) for maps of locally compact ANRs

In [HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800), condition (1)
asserts that for a proper map `p : X ⟶ Y` of locally compact absolute neighborhood retracts (ANRs),
the induced geometric morphism `p_* : Shv(X) ⟶ Shv(Y)` is *cell-like* in the literal sense of
[HTT Definition 7.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798):
`IsToposCellLike IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap p))`, i.e.
`p_*` is a proper geometric morphism (`IsProperGeometricMorphism`) AND its inverse image `p^*` is
fully faithful.

Earlier modules for HTT Proposition 7.3.6.6 stated condition (1) using full faithfulness of `p^*`
alone because HTT Theorem 7.3.1.16 (`ProperTopologicalMaps`) was not yet mounted. This thin module:

1. Reuses HTT Theorem 7.3.1.16
   (`ProperTopologicalMaps.isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space`) together
   with the fact that every metrizable space (in particular, every ANR) is Tychonoff (`T35Space`)
   to show that every proper continuous map `p : C(X, Y)` from an ANR induces a proper geometric
   morphism `sheafGeometricMorphism (uliftContinuousMap p)`.
2. Establishes the literal condition (1) equivalences:
   - `isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_isAbsoluteNeighborhoodRetract`
   - `isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_isAbsoluteNeighborhoodRetract`
3. Combines literal condition (1) with the already-proved unconditional implications `(2) ⇒ (1)`
   (`CellLikeANRSections.homotopyEquivalenceSectionsEquivalence`) and `(3) ⇒ (2)`
   (`CellLikeANRHaverProof.cellLikeRestrictionHomotopyEquivalence`):
   - `isToposCellLike_of_restrictsToHomotopyEquivalences`: unconditional `(2) ⇒ (1)` (literal);
   - `isToposCellLike_of_hasTrivialSheafShape_fibre`: unconditional `(3) ⇒ (1)` (literal);
   - `hasTrivialSheafShape_fibre_of_isToposCellLike`: unconditional `(1) ⇒ (3)` (literal);
   - `isToposCellLike_iff_hasTrivialSheafShape_fibre`: unconditional `(1) ↔ (3)` (literal);
   - `isToposCellLike_tfae_of_openSubsetsHaveCWHomotopyType`: the full literal TFAE of HTT
     Proposition 7.3.6.6 depending only on the single remaining CW-homotopy-type input
     `OpenSubsetsHaveCWHomotopyType`.
-/

public section

open CategoryTheory SSet TopologicalSpace Topology
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.CellLikeANRSections
open HigherToposTheory.CellLikeANRHaverProof

namespace HigherToposTheory.CellLikeANRGeometricProperness

noncomputable section

universe u

/-! ### Complete regularity and geometric properness for metrizable spaces and ANRs -/

/-- Every metrizable topological space is Tychonoff (`T35Space`). -/
theorem t35Space_of_metrizableSpace {X : Type u} [TopologicalSpace X] [MetrizableSpace X] :
    T35Space X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

/-- Every absolute neighborhood retract is metrizable and therefore Tychonoff (`T35Space`). -/
theorem t35Space_of_isAbsoluteNeighborhoodRetract {X : Type u} [TopologicalSpace X]
    (hX : IsAbsoluteNeighborhoodRetract X) : T35Space X :=
  have := hX.metrizableSpace
  t35Space_of_metrizableSpace

/-- Every absolute neighborhood retract is completely regular in the sense of HTT Definition
7.3.1.12. -/
theorem isCompletelyRegular_of_isAbsoluteNeighborhoodRetract {X : Type u} [TopologicalSpace X]
    (hX : IsAbsoluteNeighborhoodRetract X) : IsCompletelyRegular X :=
  have := t35Space_of_isAbsoluteNeighborhoodRetract hX
  isCompletelyRegular_iff_t35Space.2 inferInstance

/-- **Geometric properness for proper maps from metrizable spaces.** By HTT Theorem 7.3.1.16,
every proper continuous map `p : C(X, Y)` out of a metrizable space `X` induces a proper geometric
morphism `sheafGeometricMorphism (uliftContinuousMap p) : Shv(X) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_of_isProperMap_of_metrizableSpace
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X]
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  have := t35Space_of_metrizableSpace (X := X)
  isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space hp

/-- **Geometric properness for proper maps from ANRs.** Every proper continuous map `p : C(X, Y)`
from an absolute neighborhood retract `X` induces a proper geometric morphism
`sheafGeometricMorphism (uliftContinuousMap p) : Shv(X) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_of_isProperMap_of_isAbsoluteNeighborhoodRetract
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsAbsoluteNeighborhoodRetract X) {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  have := hX.metrizableSpace
  isProperGeometricMorphism_of_isProperMap_of_metrizableSpace hp

/-! ### Literal condition (1) equivalence -/

/-- For a proper continuous map `p : C(X, Y)` from a Tychonoff space `X`, literal topos-theoretic
cell-likeness (`IsToposCellLike IsProperGeometricMorphism`) of
`sheafGeometricMorphism (uliftContinuousMap p)` is equivalent to full faithfulness of `p^*`. -/
theorem isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_t35Space
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X]
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  ⟨fun h ↦ h.2, fun hff ↦ ⟨isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space hp, hff⟩⟩

/-- For a proper continuous map `p : C(X, Y)` from a Tychonoff space `X`, literal topos-theoretic
cell-likeness of `sheafGeometricMorphism (uliftContinuousMap p)` is equivalent to
`IsToposCellLikeMap p`. -/
theorem isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_t35Space
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X]
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      IsToposCellLikeMap p :=
  (isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_t35Space hp).trans
    ⟨fun hff ↦ ⟨hp, hff⟩, fun h ↦ h.2⟩

/-- **Literal condition (1) equivalence for ANRs.** For a proper continuous map `p : C(X, Y)` from
an ANR `X`, the geometric morphism `sheafGeometricMorphism (uliftContinuousMap p)` is cell-like in
the literal sense of HTT Definition 7.3.6.1 (`IsToposCellLike IsProperGeometricMorphism`) if and
only if its inverse image `sheafPullback (uliftContinuousMap p)` is fully faithful. -/
theorem isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsAbsoluteNeighborhoodRetract X) {p : C(X, Y)} (hp : IsProperMap p) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  have := t35Space_of_isAbsoluteNeighborhoodRetract hX
  isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_t35Space hp

/-- For a proper continuous map `p : C(X, Y)` from an ANR `X`, literal topos-theoretic
cell-likeness of `sheafGeometricMorphism (uliftContinuousMap p)` is equivalent to
`IsToposCellLikeMap p`. -/
theorem isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_isAbsoluteNeighborhoodRetract
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsAbsoluteNeighborhoodRetract X) {p : C(X, Y)} (hp : IsProperMap p) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      IsToposCellLikeMap p :=
  have := t35Space_of_isAbsoluteNeighborhoodRetract hX
  isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_t35Space hp

/-! ### Unconditional implications and literal HTT Proposition 7.3.6.6 assembly -/

/-- **Unconditional `(2) ⇒ (1)` (literal HTT Proposition 7.3.6.6).** Let `p : C(X, Y)` be a proper
map of locally compact ANRs such that every open restriction `p⁻¹ U ⟶ U` is a homotopy equivalence.
Then `p_* : Shv(X) ⟶ Shv(Y)` is a cell-like geometric morphism (`IsToposCellLike
IsProperGeometricMorphism`). -/
theorem isToposCellLike_of_restrictsToHomotopyEquivalences
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p)
    (hR : RestrictsToHomotopyEquivalences p) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  (isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
    hX hp).2 <|
    (isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).2
      (homotopyEquivalenceSectionsEquivalence p hX hY hp hR)

/-- **Unconditional `(3) ⇒ (1)` (literal HTT Proposition 7.3.6.6).** Let `p : C(X, Y)` be a proper
map of locally compact ANRs whose fibres all have trivial sheaf shape. Then
`p_* : Shv(X) ⟶ Shv(Y)` is a cell-like geometric morphism (`IsToposCellLike
IsProperGeometricMorphism`). -/
theorem isToposCellLike_of_hasTrivialSheafShape_fibre
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p)
    (hFib : ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isToposCellLike_of_restrictsToHomotopyEquivalences hX hY hp
    (cellLikeRestrictionHomotopyEquivalence p hX hY hp hFib)

/-- **Unconditional `(1) ⇒ (3)` (literal HTT Proposition 7.3.6.6).** Let `p : C(X, Y)` be a proper
map of ANRs with `Y` locally compact. If `p_* : Shv(X) ⟶ Shv(Y)` is a cell-like geometric morphism,
then every fibre `p ⁻¹' {y}` has trivial sheaf shape. -/
theorem hasTrivialSheafShape_fibre_of_isToposCellLike
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p)
    (h : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) (y : Y) :
    HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) :=
  hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract hX hY hp h.2 y

/-- **Unconditional `(1) ↔ (3)` (literal HTT Proposition 7.3.6.6).** For any proper map
`p : C(X, Y)` of locally compact ANRs, the induced geometric morphism `p_* : Shv(X) ⟶ Shv(Y)` is
cell-like (`IsToposCellLike IsProperGeometricMorphism`) if and only if every fibre `p ⁻¹' {y}` has
trivial sheaf shape. No CW-homotopy-type input is required for this equivalence. -/
theorem isToposCellLike_iff_hasTrivialSheafShape_fibre
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) :=
  ⟨hasTrivialSheafShape_fibre_of_isToposCellLike hX hY hp,
    isToposCellLike_of_hasTrivialSheafShape_fibre hX hY hp⟩

/-- **Full-faithfulness TFAE of HTT Proposition 7.3.6.6 with inputs `(b)` and `(c)` discharged.**
Only the CW-homotopy-type input `OpenSubsetsHaveCWHomotopyType` remains. -/
theorem cellLike_tfae_of_openSubsetsHaveCWHomotopyType_unconditional_bc
    (hCW : OpenSubsetsHaveCWHomotopyType.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  cellLike_tfae_of_openSubsetsHaveCWHomotopyType hCW
    homotopyEquivalenceSectionsEquivalence
    cellLikeRestrictionHomotopyEquivalence
    hX hY hp

/-- **Literal HTT Proposition 7.3.6.6 TFAE (from `ShapeEquivalenceHomotopyEquivalence`).**
For any proper map `p : C(X, Y)` of locally compact ANRs, the following are equivalent:
1. `p_* : Shv(X) ⟶ Shv(Y)` is a cell-like geometric morphism (`IsToposCellLike
   IsProperGeometricMorphism`);
2. for every open `U ⊆ Y`, the restriction `p⁻¹ U ⟶ U` is a homotopy equivalence;
3. every fibre `p ⁻¹' {y}` has trivial sheaf shape.

Both `(2) ⇒ (1)` and `(3) ⇒ (2)` and geometric properness of `p_*` are discharged unconditionally;
only the `(1) ⇒ (2)` input `ShapeEquivalenceHomotopyEquivalence` remains explicit. -/
theorem isToposCellLike_tfae_of_shapeEquivalenceHomotopyEquivalence
    (h₁₂ : ShapeEquivalenceHomotopyEquivalence.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE := by
  have h1ff :=
    isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
      hX hp
  tfae_have 1 → 2 := fun h U ↦
    h₁₂ p hX hY U ((isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).1 (h1ff.1 h) U)
  tfae_have 2 → 1 := isToposCellLike_of_restrictsToHomotopyEquivalences hX hY hp
  tfae_have 1 → 3 := hasTrivialSheafShape_fibre_of_isToposCellLike hX hY hp
  tfae_have 3 → 2 := cellLikeRestrictionHomotopyEquivalence p hX hY hp
  tfae_finish

/-- **Literal HTT Proposition 7.3.6.6 TFAE (from `OpenSubsetsHaveCWHomotopyType`).**
For any proper map `p : C(X, Y)` of locally compact ANRs, the following are equivalent:
1. `p_* : Shv(X) ⟶ Shv(Y)` is a cell-like geometric morphism in the literal sense of HTT Definition
   7.3.6.1 (`IsToposCellLike IsProperGeometricMorphism`);
2. for every open `U ⊆ Y`, the restriction `p⁻¹ U ⟶ U` is a homotopy equivalence;
3. every fibre `p ⁻¹' {y}` has trivial sheaf shape.

Geometric properness of `p_*` (via HTT Theorem 7.3.1.16), `(2) ⇒ (1)`, `(3) ⇒ (2)`, and `(1) ⇒ (3)`
are all discharged unconditionally; only the single CW-homotopy-type input
`OpenSubsetsHaveCWHomotopyType` remains explicit. -/
theorem isToposCellLike_tfae_of_openSubsetsHaveCWHomotopyType
    (hCW : OpenSubsetsHaveCWHomotopyType.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  isToposCellLike_tfae_of_shapeEquivalenceHomotopyEquivalence
    (shapeEquivalenceHomotopyEquivalence_of_openSubsetsHaveCWHomotopyType hCW)
    hX hY hp

/-- For a proper map between locally compact ANRs, the induced geometric morphism is cell-like
if and only if all open restrictions are homotopy equivalences, and if and only if every fibre has
trivial sheaf shape. -/
theorem isToposCellLike_tfae_locallyCompact_anr
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE := by
  rw [propext
    (isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
      hX hp)]
  exact cellLike_tfae_locallyCompact_anr hX hY hp

end

end HigherToposTheory.CellLikeANRGeometricProperness
