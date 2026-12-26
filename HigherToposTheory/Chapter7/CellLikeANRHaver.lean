module

public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import HigherToposTheory.Chapter7.ToposShape.ParacompactShapeEquivalence
public import Mathlib.Topology.Homotopy.Equiv

import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter7.HypercompleteSheaves
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Cell-like maps of locally compact ANRs: Haver's conditions and Book-native comparisons

This module develops Book-native comparisons and the classical Haver (1975) framework toward
`CellLikeRestrictionHomotopyEquivalence`, i.e., input `(c)` for `(3) ⇒ (2)` of
[HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800) (April 9, 2017,
printed p. 782), citing W. E. Haver, *Mappings between ANRs that are fine homotopy equivalences*,
Pacific J. Math. 58 (1975), 457–461.

## Main results

1. **Open-restriction shape equivalences from full faithfulness and HTT Corollary 7.3.6.5:**
   - `isShapeEquivalence_restrictPreimage_of_isFullyFaithful`: for any continuous map `p : C(X, Y)`
     between metrizable spaces with fully faithful `p^*`, every open restriction
     `p.restrictPreimage U : p ⁻¹' U ⟶ U` is a shape equivalence.
   - `isShapeEquivalence_restrictPreimage_of_hypercomplete_of_hasTrivialSheafShape_fibre` and
     `isShapeEquivalence_restrictPreimage_of_hasCoveringDimLE`: reusing mounted HTT Corollary
     7.3.6.5 (`CellLikeSheafMaps`), a proper map of locally compact metrizable spaces onto a
     target with hypercomplete sheaf topos (in particular, of finite covering dimension) whose
     fibres have trivial sheaf shape restricts to a shape equivalence over every open subset.
   - `isHomotopyEquivalence_restrictPreimage_of_hasCoveringDimLE_of_cwHomotopyType` and
     `restrictsToHomotopyEquivalences_of_hasCoveringDimLE`: when the open sets have CW homotopy
     type (e.g., under `OpenSubsetsHaveCWHomotopyType`), every open restriction is a homotopy
     equivalence.

2. **Trivial sheaf shape to null-homotopy into realized simplicial sets:**
   - `isShapeEquivalence_toPUnit_of_hasTrivialSheafShape`: a paracompact Hausdorff space of
     trivial sheaf shape has shape-equivalent map to `PUnit`.
   - `nullHomotopic_of_hasTrivialSheafShape_kan`,
     `nullHomotopic_of_hasTrivialSheafShape_realization`, and
     `nullHomotopic_of_hasTrivialSheafShape_of_homotopyDominated`: every continuous map from a
     paracompact Hausdorff space of trivial sheaf shape into the realization `|S|` of any
     simplicial set `S` (or any space homotopy dominated by `|S|`) is null-homotopic.

3. **Haver's `UV^∞` and fine homotopy equivalence framework and clopen pasting:**
   - `NullHomotopicIn`, `IsUVInfinity`, `IsUVInfinityMap`, `IsFineHomotopyEquivalence`, and
     `HaverClosedUVInfinityHomotopyEquivalence` (Haver 1975, pp. 457–461).
   - `isHomotopyEquivalence_of_isFineHomotopyEquivalence`: every fine homotopy equivalence is a
     homotopy equivalence.
   - `isHomotopyEquivalence_of_clopen_cover`: pasting homotopy equivalences across a partition
     into pairwise disjoint clopen subsets (preparing the component-wise separability reduction).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.CellLikeANRHaver

noncomputable section

/-! ### 1. Open-restriction shape equivalences from 7.3.6.5 and 7.1.6.8 -/

section OpenRestrictionShape

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Open restrictions of maps with fully faithful inverse image are shape equivalences.**
For every continuous map `p : C(X, Y)` of metrizable spaces whose inverse image
`p^* : Shv(Y) ⟶ Shv(X)` is fully faithful and every open subset `U ⊆ Y`, the restriction
`p.restrictPreimage U : p ⁻¹' U ⟶ U` induces a shape equivalence of sheaf ∞-topoi. -/
theorem isShapeEquivalence_restrictPreimage_of_isFullyFaithful
    [MetrizableSpace X] [MetrizableSpace Y] {p : C(X, Y)}
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)))
    (U : Opens Y) :
    ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (p.restrictPreimage U)))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} U)) := by
  have : MetrizableSpace (p ⁻¹' (U : Set Y)) := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  have : ParacompactSpace (p ⁻¹' (U : Set Y)) := by
    let := metrizableSpaceMetric (p ⁻¹' (U : Set Y))
    infer_instance
  have : ParacompactSpace U := by
    let := metrizableSpaceMetric U
    infer_instance
  refine (ToposShape.isShapeEquivalence_sheafGeometricMorphism_iff (p.restrictPreimage U)).2
    fun K _ ↦ ?_
  exact (isSectionsEquivalence_constantSheaf_iff p U K).1
    ((isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).1 hp U _)

/-- **Open-restriction shape equivalences over a hypercomplete target.** Let `p : X ⟶ Y` be a
proper map of metrizable spaces with `Y` locally compact and `Shv(Y)` hypercomplete. If every
fibre of `p` has trivial sheaf shape, then `p.restrictPreimage U : p ⁻¹' U ⟶ U` is a shape
equivalence for every open subset `U ⊆ Y`. -/
theorem isShapeEquivalence_restrictPreimage_of_hypercomplete_of_hasTrivialSheafShape_fibre
    [MetrizableSpace X] [MetrizableSpace Y] [LocallyCompactSpace Y]
    (hY : hypercompletion (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) = ⊤)
    {p : C(X, Y)} (hp : IsProperMap p)
    (hFib : ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) (U : Opens Y) :
    ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (p.restrictPreimage U)))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} U)) := by
  have : LocallyCompactSpace X := locallyCompactSpace_of_isProperMap hp
  have (y : Y) : CompactSpace (p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (hp.isCompact_preimage isCompact_singleton)
  let fibIncl : ∀ y : ULift.{u + 1} Y, C(ULift.{u + 1} (p ⁻¹' {y.down}), ULift.{u + 1} X) :=
    fun y ↦ uliftContinuousMap ⟨Subtype.val, continuous_subtype_val⟩
  have hff : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
    isFullyFaithful_sheafPullback_of_hasTrivialSheafShape_fibre hY
      (isProperMap_uliftContinuousMap hp) (W := fun y ↦ ULift.{u + 1} (p ⁻¹' {y.down}))
      (j := fibIncl)
      (fun y a b hab ↦ ULift.down_injective (Subtype.val_injective (congrArg ULift.down hab)))
      (fun y ↦ by
        ext x
        constructor
        · rintro ⟨w, rfl⟩
          exact ULift.down_injective w.down.2
        · intro hx
          exact ⟨⟨⟨x.down, congrArg ULift.down hx⟩⟩, rfl⟩)
      (fun y ↦ hFib y.down)
  exact isShapeEquivalence_restrictPreimage_of_isFullyFaithful hff U

/-- **Open-restriction shape equivalences over finite-dimensional targets (via HTT 7.3.6.5).**
Let `p : X ⟶ Y` be a proper map of metrizable spaces with `Y` locally compact and of finite
covering dimension. If every fibre of `p` has trivial sheaf shape, then `p.restrictPreimage U` is
a shape equivalence for every open subset `U ⊆ Y`. -/
theorem isShapeEquivalence_restrictPreimage_of_hasCoveringDimLE
    [MetrizableSpace X] [MetrizableSpace Y] [LocallyCompactSpace Y]
    {n : ℕ} (hY : HasCoveringDimLE Y n) {p : C(X, Y)} (hp : IsProperMap p)
    (hFib : ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) (U : Opens Y) :
    ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (p.restrictPreimage U)))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} U)) := by
  have : ParacompactSpace Y := by let := metrizableSpaceMetric Y; infer_instance
  exact isShapeEquivalence_restrictPreimage_of_hypercomplete_of_hasTrivialSheafShape_fibre
    hY.hypercompletion_eq_top_of_paracompactSpace hp hFib U

/-- **Finite-dimensional open-restriction homotopy equivalence for CW-type opens.** Let
`p : X ⟶ Y` be a proper map of metrizable spaces with `Y` locally compact and of finite covering
dimension, whose fibres all have trivial sheaf shape. For every open `U ⊆ Y` such that both
`p ⁻¹' U` and `U` have the homotopy type of realizations of simplicial sets, the restriction
`p.restrictPreimage U : p ⁻¹' U ⟶ U` is a homotopy equivalence. -/
theorem isHomotopyEquivalence_restrictPreimage_of_hasCoveringDimLE_of_cwHomotopyType
    [MetrizableSpace X] [MetrizableSpace Y] [LocallyCompactSpace Y]
    {n : ℕ} (hY : HasCoveringDimLE Y n) {p : C(X, Y)} (hp : IsProperMap p)
    (hFib : ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) (U : Opens Y)
    {A B : SSet.{u}} (eX : ContinuousMap.HomotopyEquiv (p ⁻¹' (U : Set Y)) |A|)
    (eY : ContinuousMap.HomotopyEquiv U |B|) :
    IsHomotopyEquivalence (p.restrictPreimage U) := by
  have : MetrizableSpace (p ⁻¹' (U : Set Y)) := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  have : ParacompactSpace (p ⁻¹' (U : Set Y)) := by
    let := metrizableSpaceMetric (p ⁻¹' (U : Set Y)); infer_instance
  have : ParacompactSpace U := by
    let := metrizableSpaceMetric U; infer_instance
  have hShape := isShapeEquivalence_restrictPreimage_of_hasCoveringDimLE hY hp hFib U
  let K₁ : SSet.{u} := TopCat.toSSet.obj |A|
  let K₂ : SSet.{u} := TopCat.toSSet.obj |B|
  have : K₁.KanComplex := singularSet_kanComplex |A|
  have : K₂.KanComplex := singularSet_kanComplex |B|
  let a : ContinuousMap.HomotopyEquiv (p ⁻¹' (U : Set Y)) |K₁| :=
    eX.trans (realizedSingularCounitHomotopyEquiv A).symm
  let b : ContinuousMap.HomotopyEquiv U |K₂| :=
    eY.trans (realizedSingularCounitHomotopyEquiv B).symm
  exact ShapeMappingTests.exists_homotopyEquiv_of_twoTargetPiZeroTest (p.restrictPreimage U) a b
    (ToposShape.bijective_mapπ₀_pre_of_isShapeEquivalence (p.restrictPreimage U) hShape K₁).2
    (ToposShape.bijective_mapπ₀_pre_of_isShapeEquivalence (p.restrictPreimage U) hShape K₂).1

/-- **Input `(c)` of HTT Proposition 7.3.6.6 for finite-dimensional targets.** If `Y` has finite
covering dimension, then `(3) ⇒ (2)` follows from mounted HTT Corollary 7.3.6.5 and Proposition
7.1.6.8 together with `OpenSubsetsHaveCWHomotopyType` (the same classical ANR CW-type input as
input `(a)`). -/
theorem restrictsToHomotopyEquivalences_of_hasCoveringDimLE
    (hCW : OpenSubsetsHaveCWHomotopyType.{u}) [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    {n : ℕ} (hdim : HasCoveringDimLE Y n) (hp : IsProperMap p)
    (hFib : ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) :
    RestrictsToHomotopyEquivalences p := by
  have := hX.metrizableSpace
  have := hY.metrizableSpace
  have : ParacompactSpace Y := by let := metrizableSpaceMetric Y; infer_instance
  have hff : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
    (isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hdim hp).2 hFib
  intro U
  exact shapeEquivalenceHomotopyEquivalence_of_openSubsetsHaveCWHomotopyType hCW p hX hY U
    ((isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).1 hff U)

end OpenRestrictionShape

/-! ### 2. From trivial sheaf shape to null-homotopy into realized simplicial sets -/

section ShapeNullHomotopy

/-- A paracompact Hausdorff space of trivial sheaf shape has shape-equivalent map to `PUnit`. -/
theorem isShapeEquivalence_toPUnit_of_hasTrivialSheafShape {K : Type u} [TopologicalSpace K]
    [T2Space K] [ParacompactSpace K] (hK : HasTrivialSheafShape (ULift.{u + 1} K)) :
    ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (ContinuousMap.const K PUnit.unit : C(K, PUnit.{u + 1}))))
      (ToposShape.globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1})) := by
  have hff : SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{u, u + 1}
        (ContinuousMap.const K PUnit.unit : C(K, PUnit.{u + 1})))) :=
    (hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback
      (uliftContinuousMap.{u, u + 1} (ContinuousMap.const K PUnit.unit : C(K, PUnit.{u + 1})))).1 hK
  exact ToposShape.isShapeEquivalence_of_isFullyFaithful _ _ hff

/-- Every continuous map from a paracompact Hausdorff space of trivial sheaf shape to the
realization `|M|` of a Kan complex `M` is null-homotopic. -/
theorem nullHomotopic_of_hasTrivialSheafShape_kan {K : Type u} [TopologicalSpace K]
    [T2Space K] [ParacompactSpace K] (hK : HasTrivialSheafShape (ULift.{u + 1} K))
    (M : SSet.{u}) [M.KanComplex] (f : C(K, |M|)) :
    ∃ m₀ : |M|, f.Homotopic (ContinuousMap.const K m₀) := by
  let q : C(K, PUnit.{u + 1}) := ContinuousMap.const K PUnit.unit
  have hShape := isShapeEquivalence_toPUnit_of_hasTrivialSheafShape hK
  have hSurj := (ToposShape.bijective_mapπ₀_pre_of_isShapeEquivalence q hShape M).2
  obtain ⟨c, hc⟩ := hSurj (π₀.mk (ShapeMappingTests.vertex f))
  obtain ⟨g, rfl⟩ := ShapeMappingTests.vertex_surj c
  refine ⟨g PUnit.unit, ?_⟩
  have hEq : g.comp q = ContinuousMap.const K (g PUnit.unit) := by
    ext k; rfl
  rw [← hEq]
  exact ((ShapeMappingTests.vertex_iff (g.comp q) f).1 hc).symm

/-- Every continuous map from a paracompact Hausdorff space of trivial sheaf shape to the
realization `|S|` of any simplicial set `S` is null-homotopic. -/
theorem nullHomotopic_of_hasTrivialSheafShape_realization {K : Type u} [TopologicalSpace K]
    [T2Space K] [ParacompactSpace K] (hK : HasTrivialSheafShape (ULift.{u + 1} K))
    (S : SSet.{u}) (f : C(K, |S|)) :
    ∃ s₀ : |S|, f.Homotopic (ContinuousMap.const K s₀) := by
  let M : SSet.{u} := TopCat.toSSet.obj |S|
  have : M.KanComplex := singularSet_kanComplex |S|
  let e := realizedSingularCounitHomotopyEquiv S
  obtain ⟨m₀, hm⟩ := nullHomotopic_of_hasTrivialSheafShape_kan hK M (e.invFun.comp f)
  refine ⟨e.toFun m₀, ?_⟩
  have h1 : (e.toFun.comp (e.invFun.comp f)).Homotopic f := by
    have hassoc : e.toFun.comp (e.invFun.comp f) = (e.toFun.comp e.invFun).comp f := rfl
    rw [hassoc]
    simpa [ContinuousMap.id_comp] using e.right_inv.comp (ContinuousMap.Homotopic.refl f)
  have h2 : (e.toFun.comp (e.invFun.comp f)).Homotopic (ContinuousMap.const K (e.toFun m₀)) := by
    have hc : e.toFun.comp (ContinuousMap.const K m₀) = ContinuousMap.const K (e.toFun m₀) := by
      ext k; rfl
    rw [← hc]
    exact (ContinuousMap.Homotopic.refl e.toFun).comp hm
  exact h1.symm.trans h2

/-- Every continuous map from a paracompact Hausdorff space of trivial sheaf shape into a space
homotopy dominated by the realization `|S|` of a simplicial set `S` is null-homotopic. -/
theorem nullHomotopic_of_hasTrivialSheafShape_of_homotopyDominated {K T : Type u}
    [TopologicalSpace K] [T2Space K] [ParacompactSpace K] [TopologicalSpace T]
    (hK : HasTrivialSheafShape (ULift.{u + 1} K)) (S : SSet.{u})
    (i : C(T, |S|)) (r : C(|S|, T)) (hri : (r.comp i).Homotopic (ContinuousMap.id T))
    (f : C(K, T)) :
    ∃ t₀ : T, f.Homotopic (ContinuousMap.const K t₀) := by
  obtain ⟨s₀, hs⟩ := nullHomotopic_of_hasTrivialSheafShape_realization hK S (i.comp f)
  refine ⟨r s₀, ?_⟩
  have h1 : (r.comp (i.comp f)).Homotopic f := by
    have hassoc : r.comp (i.comp f) = (r.comp i).comp f := rfl
    rw [hassoc]
    simpa [ContinuousMap.id_comp] using hri.comp (ContinuousMap.Homotopic.refl f)
  have h2 : (r.comp (i.comp f)).Homotopic (ContinuousMap.const K (r s₀)) := by
    have hc : r.comp (ContinuousMap.const K s₀) = ContinuousMap.const K (r s₀) := by
      ext k; rfl
    rw [← hc]
    exact (ContinuousMap.Homotopic.refl r).comp hs
  exact h1.symm.trans h2

end ShapeNullHomotopy

/-! ### 3. Haver (1975) definitions and clopen pasting of homotopy equivalences -/

section HaverDefinitions

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of `V` into `U` (where `V ⊆ U ⊆ X`) is null-homotopic inside `U`. -/
@[expose] def NullHomotopicIn (V U : Set X) (hVU : V ⊆ U) : Prop :=
  ∃ u₀ : U,
    (⟨fun v : V ↦ ⟨v.1, hVU v.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(V, U)).Homotopic
      (ContinuousMap.const V u₀)

/-- **Property `UV^∞` in `X`** (Haver 1975, p. 457). A subset `K ⊆ X` has property `UV^∞` if `K`
is nonempty and every open neighborhood `U` of `K` contains an open neighborhood `V` of `K` whose
inclusion `V ↪ U` is null-homotopic in `U`. -/
@[expose] def IsUVInfinity (K : Set X) : Prop :=
  K.Nonempty ∧
    ∀ U : Set X, IsOpen U → K ⊆ U →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ hVU : V ⊆ U, NullHomotopicIn V U hVU

/-- **A `UV^∞`-mapping** (Haver 1975, p. 457): a surjective continuous map `p : C(X, Y)` every
point-inverse `p ⁻¹' {y}` of which has property `UV^∞` in `X`. -/
@[expose] def IsUVInfinityMap (p : C(X, Y)) : Prop :=
  Function.Surjective p ∧ ∀ y : Y, IsUVInfinity (p ⁻¹' {y})

/-- A homotopy `H : f.Homotopy g` between maps into `Z` is limited by a family `α` of subsets of
`Z` if every track `t ↦ H (t, a)` is contained in some member of `α`. -/
@[expose] def HomotopyLimitedBy {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z]
    {f g : C(A, Z)} (H : f.Homotopy g) (α : Set (Set Z)) : Prop :=
  ∀ a : A, ∃ W ∈ α, ∀ t : I, H (t, a) ∈ W

/-- **Fine homotopy equivalence** (Haver 1975, p. 457). A continuous map `p : C(X, Y)` is a fine
homotopy equivalence if for every open cover `α` of `Y` there exists `g : C(Y, X)` such that
`p.comp g` is homotopic to `id_Y` via a homotopy limited by `α`, and `g.comp p` is homotopic to
`id_X` via a homotopy limited by `{p ⁻¹' W | W ∈ α}`. -/
@[expose] def IsFineHomotopyEquivalence (p : C(X, Y)) : Prop :=
  ∀ α : Set (Set Y), (∀ W ∈ α, IsOpen W) → ⋃₀ α = Set.univ →
    ∃ g : C(Y, X),
      (∃ H : (p.comp g).Homotopy (ContinuousMap.id Y), HomotopyLimitedBy H α) ∧
      (∃ H' : (g.comp p).Homotopy (ContinuousMap.id X),
        HomotopyLimitedBy H' ((fun W ↦ p ⁻¹' W) '' α))

/-- Every fine homotopy equivalence is an ordinary homotopy equivalence (taking the trivial open
cover `{Set.univ}`). -/
theorem isHomotopyEquivalence_of_isFineHomotopyEquivalence {p : C(X, Y)}
    (hp : IsFineHomotopyEquivalence p) : IsHomotopyEquivalence p := by
  obtain ⟨g, ⟨H, -⟩, ⟨H', -⟩⟩ := hp {Set.univ}
    (by rintro W rfl; exact isOpen_univ) (Set.sUnion_singleton Set.univ)
  exact ⟨⟨p, g, ⟨H'⟩, ⟨H⟩⟩, rfl⟩

/-- **Haver's theorem (1975, Pacific J. Math. 58, p. 457).** Every closed `UV^∞`-mapping between
separable ANRs is a fine homotopy equivalence. -/
@[expose] def HaverClosedUVInfinityHomotopyEquivalence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SeparableSpace X] [SeparableSpace Y] (p : C(X, Y)),
    IsAbsoluteNeighborhoodRetract X → IsAbsoluteNeighborhoodRetract Y →
      IsClosedMap p → IsUVInfinityMap p → IsFineHomotopyEquivalence p

/-- **Clopen pasting of homotopy equivalences.** Suppose `Y` is covered by a family `{C i}` of
pairwise disjoint open (hence clopen) subsets, and for every `i` the restriction
`p ⁻¹' (C i) ⟶ C i` of `p : C(X, Y)` is a homotopy equivalence. Then `p` itself is a homotopy
equivalence. -/
theorem isHomotopyEquivalence_of_clopen_partition {ι : Type*} (C : ι → Set Y)
    (hOpen : ∀ i, IsOpen (C i)) (hDisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hCover : ⋃ i, C i = Set.univ) (p : C(X, Y))
    (hEq : ∀ i, IsHomotopyEquivalence
      (p.restrictPreimage (⟨C i, hOpen i⟩ : Opens Y))) :
    IsHomotopyEquivalence p := by
  classical
  choose e he using hEq
  have hMem : ∀ y : Y, ∃ i, y ∈ C i := fun y ↦
    Set.mem_iUnion.1 (hCover.symm ▸ Set.mem_univ y)
  choose idx hidx using hMem
  have hIdxUnique : ∀ {i} {y : Y}, y ∈ C i → idx y = i := by
    intro i y hy
    by_contra hne
    exact (hDisj hne).le_bot ⟨hidx y, hy⟩
  let gFun : Y → X := fun y ↦ (e (idx y)).invFun ⟨y, hidx y⟩ |>.1
  have hInvEq : ∀ {i j : ι} (hij : i = j) {y : Y} (hi : y ∈ C i) (hj : y ∈ C j),
      ((e i).invFun ⟨y, hi⟩).1 = ((e j).invFun ⟨y, hj⟩).1 := by
    rintro i _ rfl y hi hj
    rfl
  have hg_cont : Continuous gFun := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have hContAt : ContinuousWithinAt gFun (C (idx y)) y := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict gFun (hidx y)]
      have hSub : ContinuousAt (fun z : C (idx y) ↦ ((e (idx y)).invFun z).1) ⟨y, hidx y⟩ :=
        (continuous_subtype_val.comp (e (idx y)).invFun.continuous).continuousAt
      have hEqSub : (C (idx y)).domRestrict gFun =
          (fun z : C (idx y) ↦ ((e (idx y)).invFun z).1) := by
        funext z
        exact hInvEq (hIdxUnique z.2) (hidx z.1) z.2
      rw [hEqSub]
      exact hSub
    exact hContAt.continuousAt ((hOpen (idx y)).mem_nhds (hidx y))
  let g : C(Y, X) := ⟨gFun, hg_cont⟩
  let Hleft : ∀ i, ((e i).invFun.comp (e i).toFun).Homotopy (ContinuousMap.id _) :=
    fun i ↦ (e i).left_inv.some
  let Hright : ∀ i, ((e i).toFun.comp (e i).invFun).Homotopy (ContinuousMap.id _) :=
    fun i ↦ (e i).right_inv.some
  have hHrightEq : ∀ {i j : ι} (hij : i = j) (t : I) {y : Y} (hi : y ∈ C i) (hj : y ∈ C j),
      (Hright i (t, ⟨y, hi⟩)).1 = (Hright j (t, ⟨y, hj⟩)).1 := by
    rintro i _ rfl t y hi hj
    rfl
  have hHleftEq : ∀ {i j : ι} (hij : i = j) (t : I) {x : X} (hi : p x ∈ C i) (hj : p x ∈ C j),
      (Hleft i (t, ⟨x, hi⟩)).1 = (Hleft j (t, ⟨x, hj⟩)).1 := by
    rintro i _ rfl t x hi hj
    rfl
  have hRight : (p.comp g).Homotopic (ContinuousMap.id Y) := by
    let HR : I × Y → Y := fun z ↦ (Hright (idx z.2) (z.1, ⟨z.2, hidx z.2⟩)).1
    have hHR_cont : Continuous HR := by
      refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ ↦ ?_
      have hOpenProd : IsOpen (Set.univ ×ˢ C (idx y) : Set (I × Y)) :=
        isOpen_univ.prod (hOpen (idx y))
      have hMemProd : (t, y) ∈ (Set.univ ×ˢ C (idx y) : Set (I × Y)) := ⟨trivial, hidx y⟩
      have hContAt : ContinuousWithinAt HR (Set.univ ×ˢ C (idx y)) (t, y) := by
        rw [continuousWithinAt_iff_continuousAt_domRestrict HR hMemProd]
        let φ : (Set.univ ×ˢ C (idx y) : Set (I × Y)) → I × C (idx y) :=
          fun w ↦ (w.1.1, ⟨w.1.2, w.2.2⟩)
        have hφ : Continuous φ :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        have hEqOn : (Set.univ ×ˢ C (idx y) : Set (I × Y)).domRestrict HR =
            (fun q : I × C (idx y) ↦ (Hright (idx y) q).1) ∘ φ := by
          funext w
          exact hHrightEq (hIdxUnique w.2.2) w.1.1 (hidx w.1.2) w.2.2
        rw [hEqOn]
        exact ((continuous_subtype_val.comp (Hright (idx y)).continuous).comp hφ).continuousAt
      exact hContAt.continuousAt (hOpenProd.mem_nhds hMemProd)
    refine ⟨{
      toFun := HR
      continuous_toFun := hHR_cont
      map_zero_left := fun y ↦ by
        change (Hright (idx y) (0, ⟨y, hidx y⟩)).1 = p (g y)
        rw [(Hright (idx y)).apply_zero]
        change ((e (idx y)).toFun ((e (idx y)).invFun ⟨y, hidx y⟩)).1 = p (g y)
        rw [he (idx y)]
        rfl
      map_one_left := fun y ↦ by
        change (Hright (idx y) (1, ⟨y, hidx y⟩)).1 = y
        rw [(Hright (idx y)).apply_one]
        rfl }⟩
  have hLeft : (g.comp p).Homotopic (ContinuousMap.id X) := by
    let HL : I × X → X := fun z ↦ (Hleft (idx (p z.2)) (z.1, ⟨z.2, hidx (p z.2)⟩)).1
    have hHL_cont : Continuous HL := by
      refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦ ?_
      have hOpenPre : IsOpen (p ⁻¹' C (idx (p x))) := (hOpen (idx (p x))).preimage p.continuous
      have hOpenProd : IsOpen (Set.univ ×ˢ (p ⁻¹' C (idx (p x))) : Set (I × X)) :=
        isOpen_univ.prod hOpenPre
      have hMemProd : (t, x) ∈ (Set.univ ×ˢ (p ⁻¹' C (idx (p x))) : Set (I × X)) :=
        ⟨trivial, hidx (p x)⟩
      have hContAt : ContinuousWithinAt HL (Set.univ ×ˢ (p ⁻¹' C (idx (p x)))) (t, x) := by
        rw [continuousWithinAt_iff_continuousAt_domRestrict HL hMemProd]
        let φ : (Set.univ ×ˢ (p ⁻¹' C (idx (p x))) : Set (I × X)) →
            I × (p ⁻¹' C (idx (p x)) : Set X) :=
          fun w ↦ (w.1.1, ⟨w.1.2, w.2.2⟩)
        have hφ : Continuous φ :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        have hEqOn : (Set.univ ×ˢ (p ⁻¹' C (idx (p x))) : Set (I × X)).domRestrict HL =
            (fun q : I × (p ⁻¹' C (idx (p x)) : Set X) ↦ (Hleft (idx (p x)) q).1) ∘ φ := by
          funext w
          exact hHleftEq (hIdxUnique w.2.2) w.1.1 (hidx (p w.1.2)) w.2.2
        rw [hEqOn]
        exact ((continuous_subtype_val.comp (Hleft (idx (p x))).continuous).comp hφ).continuousAt
      exact hContAt.continuousAt (hOpenProd.mem_nhds hMemProd)
    refine ⟨{
      toFun := HL
      continuous_toFun := hHL_cont
      map_zero_left := fun x ↦ by
        change (Hleft (idx (p x)) (0, ⟨x, hidx (p x)⟩)).1 = g (p x)
        rw [(Hleft (idx (p x))).apply_zero]
        change ((e (idx (p x))).invFun ((e (idx (p x))).toFun ⟨x, hidx (p x)⟩)).1 = g (p x)
        rw [he (idx (p x))]
        rfl
      map_one_left := fun x ↦ by
        change (Hleft (idx (p x)) (1, ⟨x, hidx (p x)⟩)).1 = x
        rw [(Hleft (idx (p x))).apply_one]
        rfl }⟩
  exact ⟨⟨p, g, hLeft, hRight⟩, rfl⟩

end HaverDefinitions

end

end HigherToposTheory.CellLikeANRHaver
