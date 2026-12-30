module

public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.GrothendieckVanishing
public import HigherToposTheory.Chapter7.HeytingDimension
public import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.TruncationLeftExactComparison
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter7.HomotopyDimensionParacompact
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StalkwiseEquivalences

/-!
# Grothendieck's vanishing theorem for Noetherian spaces (HTT Corollary 7.2.4.20)

This module completes the formalization of
[HTT Corollary 7.2.4.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766)
(Jacob Lurie, *Higher Topos Theory*, April 9, 2017 PDF, §7.2.4, printed p. 748, PDF p. 766) under
the literal printed definition of cohomological dimension
([HTT Definition 7.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748), formalized as
`HigherToposTheory.AbelianSheafCohomology.HasAbelianCohomologicalDimensionLE`).

HTT Corollary 7.2.4.20 states:

> Let `X` be a Noetherian topological space of Krull dimension `≤ n`. Then `X` has cohomological
> dimension `≤ n`.

As in HTT, the proof combines Proposition 7.2.4.7 (`hasHeytingDimLE_iff_krullDim_le` /
`hasHeytingDimLE_nat_iff_topologicalKrullDim_le`), Corollary 7.2.4.17
(`HasHeytingDimLE.hasHomotopyDimensionLE_sheavesOfSpace`), and the first sentence of
Corollary 7.2.2.30 (`hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE`). Here
`Shv(X)` denotes `sheavesOfSpace (ULift.{u + 1} X) spaces.{u}`.

## Main results

- `NoetherianCohomologicalDimension.discreteObjectsCartesianMonoidal`,
  `NoetherianCohomologicalDimension.discreteObjectsBraided`: canonical chosen-finite-products
  `CartesianMonoidalCategory` and `BraidedCategory` structures on `Disc(X)` for any `∞`-topos `X`,
  discharging the monoidal typeclass parameters of `HasAbelianCohomologicalDimensionLE` internally.
- `NoetherianCohomologicalDimension.hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal`:
  invariance of `HasAbelianCohomologicalDimensionLE` under changing the `CartesianMonoidalCategory`
  and `BraidedCategory` structures on `Disc(X)`.
- `NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace`: **HTT Corollary
  7.2.4.20** for Mathlib's `topologicalKrullDim` and all `n : WithBot ℕ` (`n ≥ -1`), bundling
  `∃ t, IsFinal (Shv(X)) t` and literal `HasAbelianCohomologicalDimensionLE` with no extra
  monoidal hypotheses.
- `NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_of_krullDim_le`: the
  same theorem formulated directly with the Book's ordinal Krull dimension `krullDim` from HTT
  Proposition 7.2.4.7.
- `NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_forall_monoidal` and
  `NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_subsingleton_cohomology`:
  arbitrary-monoidal-structure and unpacked `H^k(Shv(X); A) = 0` forms.
- `NoetherianCohomologicalDimension.grothendieckVanishing_heytingSpace` and
  `HasHeytingDimLE.hasAbelianCohomologicalDimensionLE_sheavesOfSpace`: the Heyting-space
  generalization (HTT Corollary 7.2.4.17 + Corollary 7.2.2.30).
- `NoetherianCohomologicalDimension.not_hasAbelianCohomologicalDimensionLE_bot_of_point`,
  `NoetherianCohomologicalDimension.not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace`,
  and `NoetherianCohomologicalDimension.hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace_iff_isEmpty`:
  sharp lower bound at `n = -1` — any `∞`-topos admitting a point fails cohomological dimension
  `≤ -1`, and `Shv(X)` has literal cohomological dimension `≤ -1` if and only if `X` is empty.
- `NoetherianCohomologicalDimension.exact_zero_abelianCohomologicalDimension_primeSpectrum_of_isLocalRing`:
  for any local ring `R`, `Shv(Spec R)` has exact literal cohomological dimension `0` (`≤ 0` and
  not `≤ -1`).

## Scope note on classical sheaf cohomology

HTT's proof of Corollary 7.2.4.20 establishes cohomological dimension `≤ n` directly in the sense
of HTT Definition 7.2.2.18 (`H^k(Shv(X); A) = π₀ Map_{Shv(X)}(1, K(A, k))` for every
`A : CommGrp (Disc (Shv(X)))` and `k > n`). The comparison between `∞`-topos cohomology and
classical derived-functor sheaf cohomology (`Sheaf.H`) is HTT Remark 7.2.2.17 (tracked separately
and not invoked by HTT's proof of Corollary 7.2.4.20).

## Provenance

Builds directly on the mounted HTT Book formalizations in
`HigherToposTheory.Chapter7.GrothendieckVanishing` (PR `#1394` / Hub `#3567`, `@windshower`) and
`HigherToposTheory.Chapter7.AbelianSheafCohomology` (PR `#2234` / Hub `#4553`). The distinction
between HTT Definition 7.2.2.18 and classical `Sheaf.H` (HTT Remark 7.2.2.17) was highlighted by
Keima Akasaka (`@Yonoha`) in Hub `#3567`
(https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3567#issuecomment-7983529370).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.CohomologyProductFunctoriality
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace NoetherianCohomologicalDimension

noncomputable section

/-! ### Section 1: Canonical monoidal structures on `Disc(X)` and invariance -/

/-- Canonical chosen-finite-products `CartesianMonoidalCategory` structure on `Disc(X)` for an
`∞`-topos `X`, constructed from `ConnectivityAmbient.hasFiniteProducts_discreteObjectsCategory`. -/
@[instance_reducible, expose] def discreteObjectsCartesianMonoidal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    CartesianMonoidalCategory (discreteObjectsCategory X) :=
  letI : HasFiniteProducts (discreteObjectsCategory X) :=
    hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- Canonical `BraidedCategory` structure on `Disc(X)` induced by
`discreteObjectsCartesianMonoidal`. -/
@[instance_reducible, expose] def discreteObjectsBraided {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    letI := discreteObjectsCartesianMonoidal hX
    BraidedCategory (discreteObjectsCategory X) :=
  letI := discreteObjectsCartesianMonoidal hX
  BraidedCategory.ofCartesianMonoidalCategory

/-- Literal printed cohomological dimension `≤ n` (HTT Definition 7.2.2.18) does not depend on the
choice of `CartesianMonoidalCategory` and `BraidedCategory` structures on `Disc(X)`. -/
theorem hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (M₁ M₂ : CartesianMonoidalCategory (discreteObjectsCategory X))
    (B₁ : @BraidedCategory _ _ M₁.toMonoidalCategory)
    (B₂ : @BraidedCategory _ _ M₂.toMonoidalCategory)
    (t : X _⦋0⦌) (n : WithBot ℕ) :
    @HasAbelianCohomologicalDimensionLE X hX M₁ B₁ t n ↔
      @HasAbelianCohomologicalDimensionLE X hX M₂ B₂ t n :=
  (@hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE X hX M₁ B₁ t n).trans
    (@hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE X hX M₂ B₂ t n).symm

/-! ### Section 2: Grothendieck's vanishing theorem (HTT Corollary 7.2.4.20) -/

section Vanishing

variable (X : Type u) [TopologicalSpace X]

/-- **HTT Corollary 7.2.4.20 (Grothendieck's vanishing theorem, arbitrary monoidal structure).**
Let `X` be a Noetherian topological space of Krull dimension `≤ n` (`n : WithBot ℕ`, with `⊥`
representing `-1`). Then `Shv(X)` admits a final object, and for every final object `t` and every
Cartesian monoidal + braided structure on `Disc (Shv(X))`, `Shv(X)` has cohomological dimension
`≤ n` in the literal printed sense of HTT Definition 7.2.2.18. -/
theorem grothendieckVanishing_noetherianSpace_forall_monoidal [NoetherianSpace X]
    {n : WithBot ℕ} (hX : topologicalKrullDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ [CartesianMonoidalCategory
          (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
        [BraidedCategory
          (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))],
        ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
          HasAbelianCohomologicalDimensionLE
            (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
            (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t n :=
  ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩,
    fun {_} {_} t ht ↦ hasAbelianCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace X hX t ht⟩

/-- **HTT Corollary 7.2.4.20 (Grothendieck's vanishing theorem, literal printed Definition
7.2.2.18).** Let `X` be a Noetherian topological space of Krull dimension `≤ n` (`n ≥ -1`, with
`⊥ : WithBot ℕ` representing `-1`). Then `Shv(X)` admits a final object, and for every final object
`t` of `Shv(X)`, `Shv(X)` has cohomological dimension `≤ n` in the literal printed sense of HTT
Definition 7.2.2.18 with respect to the canonical chosen-finite-products structure on
`Disc (Shv(X))`. -/
theorem grothendieckVanishing_noetherianSpace [NoetherianSpace X]
    {n : WithBot ℕ} (hX : topologicalKrullDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)) :
    letI := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    letI := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t n := by
  let := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  let := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  exact ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩,
    fun t ht ↦ hasAbelianCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace X hX t ht⟩

/-- **HTT Corollary 7.2.4.20** formulated directly with the Book's ordinal Krull dimension
`krullDim` (HTT Proposition 7.2.4.7). -/
theorem grothendieckVanishing_noetherianSpace_of_krullDim_le [NoetherianSpace X]
    {n : WithBot ℕ} (hX : krullDim X ≤ n.map fun k : ℕ ↦ (k : Ordinal.{u})) :
    letI := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    letI := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t n := by
  refine grothendieckVanishing_noetherianSpace X (n := n) ?_
  cases n with
  | bot =>
    have hEmpty : IsEmpty X := (krullDim_le_bot_iff X).1 hX
    have hEmptyIrred : IsEmpty (IrreducibleCloseds X) :=
      ⟨fun K ↦ let ⟨x, _⟩ := K.isIrreducible.nonempty; hEmpty.false x⟩
    exact le_of_eq (Order.krullDim_eq_bot_iff.2 hEmptyIrred)
  | coe m =>
    exact (krullDim_le_nat_iff_topologicalKrullDim_le X m).1 hX

/-- Unpacked vanishing form of **HTT Corollary 7.2.4.20**: for a Noetherian space `X` of Krull
dimension `≤ n`, every final object `t` of `Shv(X)`, every degree `k > n`, and every abelian group
object `A : CommGrp (Disc (Shv(X)))`, the cohomology group `H^k(Shv(X); A)` is trivial
(`Subsingleton` and every element equals `1`). -/
theorem grothendieckVanishing_noetherianSpace_subsingleton_cohomology [NoetherianSpace X]
    {n : WithBot ℕ} (hX : topologicalKrullDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)) :
    letI := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    letI := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
      ∀ (k : ℕ), n < (k : WithBot ℕ) →
        ∀ (A : CommGrp
          (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))),
          Subsingleton (abelianCohomologySet (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
            t k A) ∧
          letI := abelianCohomologyCommGroup (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
            t k A
          ∀ x : abelianCohomologySet (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t k A,
            x = 1 := by
  let := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  let := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  intro t ht k hk A
  have hDim := (grothendieckVanishing_noetherianSpace X hX).2 t ht
  exact ⟨hDim k hk A, (hasAbelianCohomologicalDimensionLE_iff_eq_one
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))).1 hDim k hk A⟩

/-- **Heyting-space generalization (HTT Corollary 7.2.4.17 + Corollary 7.2.2.30).** Let `X` be a
Heyting space of Heyting dimension `≤ n`. Then `Shv(X)` admits a final object and has literal
cohomological dimension `≤ n` (HTT Definition 7.2.2.18). -/
theorem grothendieckVanishing_heytingSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    letI := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    letI := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t n := by
  let := discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  let := discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
  refine ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩, fun t ht ↦ ?_⟩
  exact hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) ht
    (hX.hasHomotopyDimensionLE_sheavesOfSpace ht)

end Vanishing

/-! ### Section 3: Sharp lower bound at `n = -1` via points of an `∞`-topos -/

section LowerBound

/-- Target evaluation from `EM_0(𝒮)` lands in `0`-truncated objects of `𝒮`. -/
private def emZeroSpacesToTruncatedZero :
    (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}) ⟶
      (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift ((eilenbergMacLaneObjects spaces.{u} 0).ι ≫ arrowEndpoint spaces.{u} 1)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 a.2)).2.1)

private theorem emZeroSpacesToTruncatedZero_comp_ι :
    emZeroSpacesToTruncatedZero.{u} ≫ (truncatedObjects 0 spaces.{u}).ι =
      (eilenbergMacLaneObjects spaces.{u} 0).ι ≫ arrowEndpoint spaces.{u} 1 :=
  Subcomplex.lift_ι _ _

/-- **Lower bound at `n = -1` for any `∞`-topos with a point.** If an `∞`-topos `X` admits a point
`p : 𝒮 ⟶ X` (`InfinityToposPoint X`), then `X` does **not** have cohomological dimension `≤ -1`:
pushing forward the nontrivial discrete abelian group `ℤ` along `p_*` yields an abelian group
object `B : CommGrp (Disc X)` with `H^0(X; B) ≃ ℤ`. -/
theorem not_hasAbelianCohomologicalDimensionLE_bot_of_point {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (p : InfinityToposPoint X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    ¬ HasAbelianCohomologicalDimensionLE X hX t ⊥ := by
  -- Switch to the canonical chosen-finite-products structure on `Disc(X)`.
  rw [hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal hX _
    (discreteObjectsCartesianMonoidal hX) _ (discreteObjectsBraided hX)]
  intro hDim
  let := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects spaces.{u} 0
  let : HasFiniteProducts (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects
      isInfinityTopos_spaces 0
  let : CartesianMonoidalCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : HasFiniteProducts (discreteObjectsCategory spaces.{u}) :=
    isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{u}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{u}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : HasFiniteProducts (discreteObjectsCategory X) :=
    hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let := discreteObjectsCartesianMonoidal hX
  let := discreteObjectsBraided hX
  -- Step 1: `h(EM_0(𝒮)) ⥤ Disc(𝒮)` preserves finite products (since composing with the
  -- fully faithful product-preserving inclusion `Disc(𝒮) ⥤ h𝒮` gives `emTargetFunctor`).
  let T₀ : (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory ⥤
      discreteObjectsCategory spaces.{u} :=
    mapHomotopyCategory emZeroSpacesToTruncatedZero.{u}
  have hT₀_comp : T₀ ⋙ discreteObjectsInclusion spaces.{u} =
      ToposCohomologyGroups.emTargetFunctor spaces.{u} 0 := by
    have hcomp := (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp emZeroSpacesToTruncatedZero.{u} (truncatedObjects 0 spaces.{u}).ι)).symm
    exact hcomp.trans (congrArg mapHomotopyCategory emZeroSpacesToTruncatedZero_comp_ι)
  have hPresT₀ : PreservesFiniteProducts T₀ := by
    have hPresComp : PreservesFiniteProducts (T₀ ⋙ discreteObjectsInclusion spaces.{u}) := by
      rw [hT₀_comp]
      exact ToposCohomologyGroups.preservesFiniteProducts_emTargetFunctor isInfinityTopos_spaces 0
    have hPresIncl : PreservesFiniteProducts (discreteObjectsInclusion spaces.{u}) :=
      preservesFiniteProducts_discreteObjectsInclusion
        isInfinityTopos_spaces.connectivityAmbient.admitsFiniteColimits_op
    obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι
      (truncatedObjectProperty 0 spaces.{u})).ordinary
    have : (discreteObjectsInclusion spaces.{u}).Full := hFF.full
    have : (discreteObjectsInclusion spaces.{u}).Faithful := hFF.faithful
    refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
    exact preservesLimit_of_reflects_of_preserves T₀ (discreteObjectsInclusion spaces.{u})
  -- Step 2: `p_*` restricts to a right adjoint `F : Disc(𝒮) ⥤ Disc(X)`, hence preserves products.
  let fInv0 := truncatedObjectsMap p.inverseImage 0 (p.isTruncatedObject_inverseImage 0)
  let fPush0 := truncatedObjectsMap p.pushforward 0 (p.isTruncatedObject_pushforward 0)
  have hadj0 : IsQuasicategoryLeftAdjoint fInv0 fPush0 :=
    p.adjunction.restrict_fullSubcategories (truncatedObjectsMap_ι _ _ _)
      (truncatedObjectsMap_ι _ _ _)
  obtain ⟨adj0⟩ := hadj0.nonempty_adjunction
  let F : discreteObjectsCategory spaces.{u} ⥤ discreteObjectsCategory X :=
    mapHomotopyCategory fPush0
  have : F.IsRightAdjoint := adj0.isRightAdjoint
  have hPresF : PreservesFiniteProducts F := inferInstance
  -- Step 3: Push forward `ℤ` from `CommGrp (h(EM_0(𝒮)))` to `B : CommGrp (Disc X)`.
  let G : (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory ⥤
      discreteObjectsCategory X := T₀ ⋙ F
  have : PreservesFiniteProducts G := inferInstance
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  let : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  let A : Type u := ULift.{u} (Multiplicative ℤ)
  obtain ⟨K, hK⟩ := ToposCohomologyGroups.discreteCommGrpToEMZero A
  let B : CommGrp (discreteObjectsCategory X) := G.mapCommGrp.obj K
  -- Step 4: By `hDim`, `H^0(X; B)` is a `Subsingleton`.
  have hSubH0 : Subsingleton (abelianCohomologySet hX t 0 B) :=
    hDim 0 (WithBot.bot_lt_coe 0) B
  -- Identify `H^0(X; B)` with `Hom_{hX}(t, p_*(discreteKan A))`.
  obtain ⟨eZero⟩ := nonempty_abelianCohomologySetFunctor_zero_iso hX t
  let e1 : abelianCohomologySet hX t 0 B ≃ (cohomologyZeroFunctor t).obj B.X :=
    (eZero.app B).toEquiv
  let e2 : (cohomologyZeroFunctor t).obj B.X ≃
      (HomotopyCategory.mk t ⟶ (discreteObjectsInclusion X).obj B.X) :=
    ((piZeroMappingFunctorIso t _ _ _).app B.X).toEquiv
  -- Compute `(discreteObjectsInclusion X).obj B.X`.
  have hBX : (discreteObjectsInclusion X).obj B.X =
      (mapHomotopyCategory p.pushforward).obj
        (HomotopyCategory.mk (spaces.ofKan (discreteKan A))) := by
    have hComp : (T₀ ⋙ F) ⋙ discreteObjectsInclusion X =
        ToposCohomologyGroups.emTargetFunctor spaces.{u} 0 ⋙
          mapHomotopyCategory p.pushforward := by
      rw [Functor.assoc]
      have hFIncl : F ⋙ discreteObjectsInclusion X =
          discreteObjectsInclusion spaces.{u} ⋙ mapHomotopyCategory p.pushforward := by
        have h1 := (congrArg Cat.Hom.toFunctor
          (hoFunctor.map_comp fPush0 (truncatedObjects 0 X).ι)).symm
        have h2 := (congrArg Cat.Hom.toFunctor
          (hoFunctor.map_comp (truncatedObjects 0 spaces.{u}).ι p.pushforward)).symm
        exact h1.trans ((congrArg mapHomotopyCategory (truncatedObjectsMap_ι _ _ _)).trans h2.symm)
      rw [hFIncl, ← Functor.assoc, hT₀_comp]
    have hObj := congrArg (fun H ↦ H.obj K.X) hComp
    have hEm : (ToposCohomologyGroups.emTargetFunctor spaces.{u} 0).obj K.X =
        HomotopyCategory.mk (spaces.ofKan (discreteKan A)) := by
      exact congrArg HomotopyCategory.mk hK
    exact hObj.trans (congrArg (mapHomotopyCategory p.pushforward).obj hEm)
  -- Step 5: Apply the adjunction `p^* ⊣ p_*` on homotopy categories to get `Subsingleton A`.
  obtain ⟨adjP⟩ := p.adjunction.nonempty_adjunction
  have hSubHom : Subsingleton (HomotopyCategory.mk t ⟶
      (mapHomotopyCategory p.pushforward).obj
        (HomotopyCategory.mk (spaces.ofKan (discreteKan A)))) := by
    rw [← hBX]
    exact (e1.trans e2).symm.subsingleton
  have hSubAdj : Subsingleton (HomotopyCategory.mk (p.inverseImage.app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan A))) :=
    (adjP.homEquiv (HomotopyCategory.mk t)
      (HomotopyCategory.mk (spaces.ofKan (discreteKan A)))).subsingleton
  have ht' : IsFinal spaces.{u} (p.inverseImage.app (op ⦋0⦌) t) := p.leftExact.isFinal_image ht
  have hSubCoh : Subsingleton (ToposCohomologyGroups.cohomologySet
      (p.inverseImage.app (op ⦋0⦌) t) (spaces.ofKan (discreteKan A))) := by
    have e3 := ToposCohomologyGroups.cohomologySetEquivHom
      (p.inverseImage.app (op ⦋0⦌) t) (spaces.ofKan (discreteKan A))
    exact e3.subsingleton
  have hSubA : Subsingleton A :=
    (ToposCohomologyGroups.cohomologySet_spaces_discreteKan_equiv A ht').symm.subsingleton
  have hne : (⟨Multiplicative.ofAdd (0 : ℤ)⟩ : A) ≠ ⟨Multiplicative.ofAdd (1 : ℤ)⟩ := by
    intro heq
    exact zero_ne_one (congrArg (fun x : A ↦ Multiplicative.toAdd x.down) heq)
  exact hne (Subsingleton.elim _ _)

/-- **Lower bound at `n = -1` for any nonempty topological space.** If `X` is nonempty, then
`Shv(X)` does **not** have literal cohomological dimension `≤ -1`. -/
theorem not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace
    {X : Type u} [TopologicalSpace X] [Nonempty X]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    [BraidedCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) :
    ¬ HasAbelianCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t ⊥ :=
  not_hasAbelianCohomologicalDimensionLE_bot_of_point
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X))
    (pointOfSpace (ULift.up (Classical.arbitrary X))) ht

/-- **Exact characterization of cohomological dimension `≤ -1` for `Shv(X)`.** For any topological
space `X` and final object `t` of `Shv(X)`, `Shv(X)` has literal cohomological dimension `≤ -1`
if and only if `X` is empty. -/
theorem hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace_iff_isEmpty
    {X : Type u} [TopologicalSpace X]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    [BraidedCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) :
    HasAbelianCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t ⊥ ↔ IsEmpty X := by
  constructor
  · intro h
    by_contra hne
    have : Nonempty X := not_isEmpty_iff.1 hne
    exact not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace ht h
  · intro hEmpty
    exact hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) ht
      (hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht)

/-- **Local rings have exact literal cohomological dimension `0`.** For any commutative local ring
`R`, `Shv(Spec R)` admits a final object `t`, has literal cohomological dimension `≤ 0`, and does
**not** have literal cohomological dimension `≤ -1`. In particular, for a discrete valuation ring
`R`, `Spec R` has Krull dimension `1` while `Shv(Spec R)` has exact literal cohomological
dimension `0`. -/
theorem exact_zero_abelianCohomologicalDimension_primeSpectrum_of_isLocalRing
    (R : Type u) [CommRing R] [IsLocalRing R] :
    letI := discreteObjectsCartesianMonoidal
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)))
    letI := discreteObjectsBraided
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)))
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t →
        HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R))) t
          ((0 : ℕ) : WithBot ℕ) ∧
        ¬ HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R))) t ⊥ := by
  let := discreteObjectsCartesianMonoidal
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)))
  let := discreteObjectsBraided
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)))
  have : Nonempty (PrimeSpectrum R) := ⟨IsLocalRing.closedPoint R⟩
  refine ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R))) ht
      (hasHomotopyDimensionLE_zero_sheavesOfSpace_primeSpectrum R ht)
  · exact not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace ht

end LowerBound

end

end NoetherianCohomologicalDimension

/-- Dot-notation companion for Heyting spaces: if `X` is a Heyting space of Heyting dimension
`≤ n`, then `Shv(X)` has literal cohomological dimension `≤ n` (HTT Definition 7.2.2.18) for any
final object `t` and any Cartesian monoidal + braided structure on `Disc (Shv(X))`. -/
theorem HasHeytingDimLE.hasAbelianCohomologicalDimensionLE_sheavesOfSpace
    {X : Type u} [TopologicalSpace X] [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u}))
    [CartesianMonoidalCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    [BraidedCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) :
    HasAbelianCohomologicalDimensionLE
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) t n :=
  hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)) ht
    (hX.hasHomotopyDimensionLE_sheavesOfSpace ht)

end HigherToposTheory
