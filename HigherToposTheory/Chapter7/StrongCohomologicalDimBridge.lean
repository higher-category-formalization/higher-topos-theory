module

public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.SpacesVsSetSheaves
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.CohomologicalDimension
public import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
public import HigherToposTheory.Chapter7.ToposCohomologyGroups
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Chapter6.KanEilenbergMacLaneDelooping
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SpacesZeroTruncation
import HigherToposTheory.Chapter7.ClassicalProperBaseChangeBridge
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.GroupNerves
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Bridging strong low-degree cohomological dimension to `EM_n` and Definition 7.2.2.18 (HTT Remark 7.2.2.19)

This module bridges
[HTT Remark 7.2.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748) (April 9, 2017,
printed p. 730) — formalized via `k`-gerbe vanishing
(`LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE`) — to the mounted
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (`EM_n`) and
[HTT Definition 7.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748)
(`AbelianSheafCohomology.HasAbelianCohomologicalDimensionLE`) APIs, and establishes a concrete
`∞`-topos and classifying-space separation between abelian and nonabelian degree-1 cohomology
using the perfect alternating group `A₅`.

## Main results

1. **Exact `7.2.2.12` (`EM_n`) decomposition of pointed Eilenberg–MacLane vanishing**:
   - `hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE`: identifies
     `LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE` with
     `ToposCohomologyGroups.HasStrongCohomologicalDimLE` at every `n : ℕ`.
   - `exists_emZeroTarget_iso`, `exists_emOneTarget_iso`: essential-image target comparisons for
     `eilenbergMacLaneZeroInverse` and `eilenbergMacLaneOneInverse` (Proposition 7.2.2.12(1)–(2)).
   - `hasPointedEMVanishingLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le`,
     `toposStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le`: for `n ≥ 1`,
     pointed Eilenberg–MacLane vanishing above degree `n` is unconditionally equivalent to literal
     Definition 7.2.2.18 (`HasAbelianCohomologicalDimensionLE`).
   - `hasPointedEMVanishingLE_zero_iff`,
     `hasPointedEMVanishingLE_zero_iff_nonabelianH1_and_abelianZero`,
     `toposStrongCohomologicalDimLE_bot_iff`: exact degree-`0` and degree-`(-1)` decompositions in
     terms of `nonabelianCohomologyOneFunctor`, `pointedSetCohomologyZeroFunctor`, and
     `HasAbelianCohomologicalDimensionLE`.
2. **Unconditional bridge from Remark 7.2.2.19 (`HasStrongCohomologicalDimLE`) to Definition 7.2.2.18**:
   - `hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE`: every `∞`-topos with
     strong cohomological dimension `≤ n` (`n : ℕ`) has literal abelian cohomological dimension
     `≤ n`, together with bridges to `HasCohomologicalDimensionLE`,
     `ToposCohomologyGroups.HasCohomologicalDimLE`, `ToposCohomologyGroups.HasStrongCohomologicalDimLE`,
     and (at `n = 0`) vanishing of `nonabelianCohomologyOneFunctor` for every sheaf of groups
     `G : Grp (Disc X)`.
   - `hasStrongCohomologicalDimLE_iff_of_isFinal`: final-object invariance.
   - `hasStrongCohomologicalDimLE_zero_iff`, `hasStrongCohomologicalDimLE_one_iff`,
     `hasStrongCohomologicalDimLE_zero_iff_gerbes`: exact low-degree gerbe-layer decompositions.
   - Under `GerbeObstructionClasses X t`:
     - `hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le` (`n ≥ 2`),
     - `hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses` (`n = 1`),
     - `hasStrongCohomologicalDimLE_zero_iff_of_gerbeObstructionClasses` (`n = 0`),
     - `hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le_of_gerbeObstructionClasses`.
3. **Concrete simplicial and slice `∞`-topos low-degree (`n = 0, 1`) separation via `B A₅`**:
   - `classifyingSpace Γ := spaces.ofKan (classifyingKan Γ)` (using `nerve (SingleObj Γ)`) is a
     `1`-gerbe in `spaces` (`isGerbe_one_classifyingSpace`).
   - `classifyingSpaceHomEquivNonabelianH1`, `classifyingSpaceCohomologySetEquivNonabelianH1`,
     `classifyingSpaceCohomologySetEquivHomOfCommGroup`: canonical identification
     `π₀ Map_{spaces}(B Γ, B G) ≃ NonabelianH1 Γ G` (and `Γ →* A` when `A` is abelian).
   - `subsingleton_cohomologySet_classifyingSpace_alternatingFive_of_commGroup` vs.
     `not_subsingleton_cohomologySet_classifyingSpace_alternatingFive_self`: constant-coefficient
     abelian `H¹(B A₅; A) = 0` for every abelian group `A`, while nonabelian `H¹(B A₅; A₅)` is
     nontrivial.
   - In the genuine slice `∞`-topos `spaces_{/B A₅}` (with geometric morphism
     `sliceGeometricMorphism Γ : spaces_{/B Γ} → spaces` from HTT Proposition 6.3.5.1):
     - the universal `A₅`-torsor `Δ[0] ⟶ B A₅` is a `0`-gerbe with no global section
       (`isGerbe_zero_overcategoryVertex_classifyingSpaceBasepoint`,
       `not_nonempty_edge_overcategoryVertex_alternatingFiveBasepoint`), witnessing
       `not_hasStrongCohomologicalDimLE_zero_slice_alternatingFive`;
     - pulling back the pointed degree-`1` Eilenberg–MacLane object `Δ[0] ⟶ B G` along
       `(sliceGeometricMorphism Γ).inverseImage` yields the edge `constClassifyingEMOneEdge Γ G`
       (defining a genuine degree-`1` Eilenberg–MacLane object in `spaces_{/B Γ}` via
       `arrowVertexOfEdge`, `isEilenbergMacLaneObject_one_constClassifyingEMOne`) whose cohomology
       set is canonically `NonabelianH1 Γ G` (`sliceConstClassifyingCohomologySetEquivNonabelianH1`),
       giving trivial `H¹` for every constant abelian group `A`
       (`subsingleton_slice_alternatingFive_constClassifyingEMOne_of_commGroup`) and nontrivial
       `H¹` for `A₅` (`not_subsingleton_slice_alternatingFive_constClassifyingEMOne_self`),
       directly refuting `HasPointedEMVanishingLE _ t 0` and
       `ToposCohomologyGroups.HasStrongCohomologicalDimLE _ t 0`.

## Scope boundary

This module keeps `docs/ledger.csv` row `7.2.2.19` as `planned`: while the unconditional bridge
from `HasStrongCohomologicalDimLE` to `7.2.2.12` and `7.2.2.18` is proved here (and exact
equivalence for `n ≥ 2` holds under `GerbeObstructionClasses`), the general sheaf-theoretic
nonabelian band/gerbe classification on an arbitrary `∞`-topos and unconditional discharge of
`GerbeObstructionClasses` (Corollary 7.2.2.27 / Theorem 7.2.2.29) remain outside this leaf module.
Also note that the `A₅` separation is for constant (trivial-action) coefficients over `B A₅`; over
all local systems of abelian groups, `H¹(B A₅; I) ≠ 0` for the augmentation module `I`, so
`spaces_{/B A₅}` does not have abelian cohomological dimension `≤ 0`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.ToposCohomologyGroups
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_endpoint_one
    exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.StrongCohomologicalDimBridge

noncomputable section

/-! ### Section 1: Exact `7.2.2.12` (`EM_n`) characterizations of pointed EM vanishing -/

section PointedEMComparison

/-- In any quasicategory `C` with final vertex `t`, `LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE`
coincides with `ToposCohomologyGroups.HasStrongCohomologicalDimLE` at every `n : ℕ`. -/
theorem hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE {C : SSet.{u}}
    [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) (n : ℕ) :
    LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE C t n ↔
      ToposCohomologyGroups.HasStrongCohomologicalDimLE C t (n : WithBot ℕ) := by
  constructor
  · intro h k hk p hp
    have hnk : n < k := WithBot.coe_lt_coe.1 hk
    have hsrc : IsFinal C (emSource p) := (isEilenbergMacLaneObject_iff.1 hp).1
    have hgerbe : IsGerbe k (emTarget p) :=
      ⟨(isEilenbergMacLaneObject_iff.1 hp).2.1, (isEilenbergMacLaneObject_iff.1 hp).2.2⟩
    let eFinal : HomotopyCategory.mk t ≅ HomotopyCategory.mk (emSource p) :=
      (isTerminalOfIsFinal ht).uniqueUpToIso (isTerminalOfIsFinal hsrc)
    obtain ⟨q, -⟩ := exists_edge_of_homotopyCategory_hom (eFinal.hom ≫ homMk (evaluatedEdge p))
    have hqEM : IsEilenbergMacLaneObject k (arrowVertexOfEdge q) :=
      (isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe q).2 ⟨ht, hgerbe⟩
    have hSub : Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emTarget p)) :=
      h k hnk (emTarget p) q hqEM
    exact (cohomologySetEquivHom t (emTarget p)).subsingleton
  · intro h k hnk x p hp
    have hSub : Subsingleton (emCohomologySet t (arrowVertexOfEdge p)) :=
      h k (WithBot.coe_lt_coe.2 hnk) (arrowVertexOfEdge p) hp
    have hEq : emTarget (arrowVertexOfEdge p) = x := arrowVertexOfEdge_endpoint_one p
    have hSubX : Subsingleton (cohomologySet t x) := hEq ▸ hSub
    exact (cohomologySetEquivHom t x).symm.subsingleton

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

/-- Essential-image target comparison for Proposition 7.2.2.12(1): every degree-`0`
Eilenberg–MacLane object `p` of `X` has target isomorphic in `hX` to the classifying target of
some pointed discrete object `E : PointedObjectCategory (Disc X)` under
`eilenbergMacLaneZeroInverse hX`. -/
theorem exists_emZeroTarget_iso
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hp : IsEilenbergMacLaneObject 0 p) :
    letI := hX.connectivityAmbient.quasicategory
    ∃ E : PointedObjectCategory (discreteObjectsCategory X),
      Nonempty (HomotopyCategory.mk (emTarget p) ≅
        HomotopyCategory.mk (classifyingTargetObj (eilenbergMacLaneZeroInverse hX) E)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 0
  let p' : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}) _⦋0⦌ :=
    ⟨p, mem_eilenbergMacLaneObjects_iff.2 hp⟩
  let π := eilenbergMacLaneZeroToNerve hX.connectivityAmbient
  let E : PointedObjectCategory (discreteObjectsCategory X) := nerveEquiv (π.app (op ⦋0⦌) p')
  have hE : π.app (op ⦋0⦌) p' = nerveVertex E := ComposableArrows.ext₀ rfl
  obtain ⟨e⟩ := (areHomotopic_comp_eilenbergMacLaneZeroInverse hX).symm.nonempty_iso_app p'
  have hObj : (eilenbergMacLaneZeroInverse hX).app (op ⦋0⦌) (π.app (op ⦋0⦌) p') =
      (eilenbergMacLaneZeroInverse hX).app (op ⦋0⦌) (nerveVertex E) := by
    rw [hE]
  let e' : HomotopyCategory.mk p' ≅
      HomotopyCategory.mk ((eilenbergMacLaneZeroInverse hX).app (op ⦋0⦌) (nerveVertex E)) :=
    e ≪≫ eqToIso (congrArg HomotopyCategory.mk hObj)
  exact ⟨E, ⟨(emTargetFunctor X 0).mapIso e'⟩⟩

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]

/-- Essential-image target comparison for Proposition 7.2.2.12(2): every degree-`1`
Eilenberg–MacLane object `p` of `X` has target isomorphic in `hX` to the classifying target of
some group object `G : Grp (Disc X)` under `eilenbergMacLaneOneInverse hX`. -/
theorem exists_emOneTarget_iso
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hp : IsEilenbergMacLaneObject 1 p) :
    letI := hX.connectivityAmbient.quasicategory
    ∃ G : Grp (discreteObjectsCategory X),
      Nonempty (HomotopyCategory.mk (emTarget p) ≅
        HomotopyCategory.mk (classifyingTargetObj (eilenbergMacLaneOneInverse hX) G)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  let p' : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) _⦋0⦌ :=
    ⟨p, mem_eilenbergMacLaneObjects_iff.2 hp⟩
  let π := eilenbergMacLaneOneToGrp hX.connectivityAmbient
  let G : Grp (discreteObjectsCategory X) := nerveEquiv (π.app (op ⦋0⦌) p')
  have hG : π.app (op ⦋0⦌) p' = nerveVertex G := ComposableArrows.ext₀ rfl
  obtain ⟨e⟩ := (areHomotopic_comp_eilenbergMacLaneOneInverse hX).symm.nonempty_iso_app p'
  have hObj : (eilenbergMacLaneOneInverse hX).app (op ⦋0⦌) (π.app (op ⦋0⦌) p') =
      (eilenbergMacLaneOneInverse hX).app (op ⦋0⦌) (nerveVertex G) := by
    rw [hG]
  let e' : HomotopyCategory.mk p' ≅
      HomotopyCategory.mk ((eilenbergMacLaneOneInverse hX).app (op ⦋0⦌) (nerveVertex G)) :=
    e ≪≫ eqToIso (congrArg HomotopyCategory.mk hObj)
  exact ⟨G, ⟨(emTargetFunctor X 1).mapIso e'⟩⟩

variable [BraidedCategory (discreteObjectsCategory X)]

/-- **Degree `n ≥ 1` equivalence.** For `n ≥ 1`, `ToposCohomologyGroups.HasStrongCohomologicalDimLE`
(all-EM vanishing in degrees `k > n`) coincides unconditionally with literal Definition 7.2.2.18
(`HasAbelianCohomologicalDimensionLE`). -/
theorem toposStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le
    {t : X _⦋0⦌} {n : ℕ} (hn : 1 ≤ n) :
    ToposCohomologyGroups.HasStrongCohomologicalDimLE X t (n : WithBot ℕ) ↔
      HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  rw [hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE,
    hasCohomologicalDimensionLE_iff_of_one_le hn]
  constructor
  · intro h k hnk p hp
    have hSub : Subsingleton (emCohomologySet t p) := h k (WithBot.coe_lt_coe.2 hnk) p hp
    exact (cohomologySetEquivHom t (emTarget p)).symm.subsingleton
  · intro h k hk p hp
    have hSub : Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emTarget p)) :=
      h k (WithBot.coe_lt_coe.1 hk) p hp
    exact (cohomologySetEquivHom t (emTarget p)).subsingleton

/-- **Degree `n ≥ 1` equivalence for `HasPointedEMVanishingLE`.** For `n ≥ 1`, pointed
Eilenberg–MacLane vanishing above degree `n` coincides unconditionally with literal Definition
7.2.2.18 (`HasAbelianCohomologicalDimensionLE`). -/
theorem hasPointedEMVanishingLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (hn : 1 ≤ n) :
    LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE X t n ↔
      HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) :=
  let := hX.connectivityAmbient.quasicategory
  (hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE ht n).trans
    (toposStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le hX hn)

/-- **Exact degree-`0` decomposition via Proposition 7.2.2.12(2) and Definition 7.2.2.18.**
An `∞`-topos satisfies all-EM vanishing above degree `0` if and only if nonabelian `H¹(X; G)`
vanishes for every sheaf of groups `G : Grp (Disc X)` AND `X` has abelian cohomological dimension
`≤ 1` (vanishing of `H^k(X; A)` for all `k ≥ 2`). -/
theorem toposStrongCohomologicalDimLE_zero_iff {t : X _⦋0⦌} :
    ToposCohomologyGroups.HasStrongCohomologicalDimLE X t ((0 : ℕ) : WithBot ℕ) ↔
      (∀ G : Grp (discreteObjectsCategory X),
        Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · intro h
    refine ⟨fun G ↦ ?_, ?_⟩
    · let pG := (eilenbergMacLaneOneInverse hX ≫ (eilenbergMacLaneObjects X 1).ι).app
        (op ⦋0⦌) (nerveVertex G)
      have hpG : IsEilenbergMacLaneObject 1 pG :=
        mem_eilenbergMacLaneObjects_iff.1
          ((eilenbergMacLaneOneInverse hX).app (op ⦋0⦌) (nerveVertex G)).2
      exact h 1 (WithBot.coe_lt_coe.2 (by decide : 0 < 1)) pG hpG
    · exact (toposStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le
        hX (le_refl 1)).1 (h.mono (WithBot.coe_le_coe.2 (Nat.zero_le 1)))
  · rintro ⟨h1, hge2⟩ k hk p hp
    have hkPos : 0 < k := WithBot.coe_lt_coe.1 hk
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkPos) with rfl | hk2
    · obtain ⟨G, ⟨e⟩⟩ := exists_emOneTarget_iso hX hp
      have hSubG : Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G) := h1 G
      have hEquiv : emCohomologySet t p ≃ (nonabelianCohomologyOneFunctor hX t).obj G :=
        (cohomologySetEquivHom t (emTarget p)).trans
          ((Iso.homCongr (Iso.refl _) e).trans
            (cohomologySetEquivHom t (classifyingTargetObj (eilenbergMacLaneOneInverse hX) G)).symm)
      exact hEquiv.subsingleton
    · exact ((toposStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_one_le
        hX (le_refl 1)).2 hge2) k (WithBot.coe_lt_coe.2 hk2) p hp

/-- **Exact degree-`0` characterization of `HasPointedEMVanishingLE`.** -/
theorem hasPointedEMVanishingLE_zero_iff {t : X _⦋0⦌} (ht : IsFinal X t) :
    LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE X t 0 ↔
      (∀ G : Grp (discreteObjectsCategory X),
        Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) :=
  let := hX.connectivityAmbient.quasicategory
  (hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE ht 0).trans
    (toposStrongCohomologicalDimLE_zero_iff hX)

/-- Variant of `hasPointedEMVanishingLE_zero_iff` pairing nonabelian `H¹` vanishing with literal
abelian cohomological dimension `≤ 0`. -/
theorem hasPointedEMVanishingLE_zero_iff_nonabelianH1_and_abelianZero {t : X _⦋0⦌}
    (ht : IsFinal X t) :
    LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE X t 0 ↔
      (∀ G : Grp (discreteObjectsCategory X),
        Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · intro h
    have hTop := (hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE ht 0).1 h
    exact ⟨((toposStrongCohomologicalDimLE_zero_iff hX).1 hTop).1,
      (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE hX 0).2
        (hTop.hasCohomologicalDimLE hX)⟩
  · rintro ⟨h1, hAb0⟩
    exact (hasPointedEMVanishingLE_zero_iff hX ht).2
      ⟨h1, HasAbelianCohomologicalDimensionLE.mono hX hAb0 (WithBot.coe_le_coe.2 (Nat.zero_le 1))⟩

/-- **Exact degree-`(-1)` (`⊥`) decomposition via Proposition 7.2.2.12(1)–(2) and Definition
7.2.2.18.** All-degree Eilenberg–MacLane vanishing splits into degree-`0` pointed-set vanishing,
degree-`1` nonabelian group vanishing, and abelian cohomological dimension `≤ 1`. -/
theorem toposStrongCohomologicalDimLE_bot_iff {t : X _⦋0⦌} (ht : IsFinal X t) :
    ToposCohomologyGroups.HasStrongCohomologicalDimLE X t ⊥ ↔
      (∀ E : PointedObjectCategory (discreteObjectsCategory X),
        Subsingleton ((pointedSetCohomologyZeroFunctor hX t ht).obj E)) ∧
      (∀ G : Grp (discreteObjectsCategory X),
        Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · intro h
    refine ⟨fun E ↦ ?_, (toposStrongCohomologicalDimLE_zero_iff hX).1 (h.mono bot_le)⟩
    let pE := (eilenbergMacLaneZeroInverse hX ≫ (eilenbergMacLaneObjects X 0).ι).app
      (op ⦋0⦌) (nerveVertex E)
    have hpE : IsEilenbergMacLaneObject 0 pE :=
      mem_eilenbergMacLaneObjects_iff.1
        ((eilenbergMacLaneZeroInverse hX).app (op ⦋0⦌) (nerveVertex E)).2
    exact h 0 (WithBot.bot_lt_coe 0) pE hpE
  · rintro ⟨h0, h1, hge2⟩ k _ p hp
    cases k with
    | zero =>
      obtain ⟨E, ⟨e⟩⟩ := exists_emZeroTarget_iso hX hp
      have hSubE : Subsingleton ((pointedSetCohomologyZeroFunctor hX t ht).obj E) := h0 E
      have hEquiv : emCohomologySet t p ≃ (pointedSetCohomologyZeroFunctor hX t ht).obj E :=
        (cohomologySetEquivHom t (emTarget p)).trans
          ((Iso.homCongr (Iso.refl _) e).trans
            (cohomologySetEquivHom t (classifyingTargetObj (eilenbergMacLaneZeroInverse hX) E)).symm)
      exact hEquiv.subsingleton
    | succ k' =>
      exact ((toposStrongCohomologicalDimLE_zero_iff hX).2 ⟨h1, hge2⟩)
        (k' + 1) (WithBot.coe_lt_coe.2 (Nat.succ_pos k')) p hp

end PointedEMComparison

/-! ### Section 2: Bridging Remark 7.2.2.19 (`HasStrongCohomologicalDimLE`) to `7.2.2.12` and `7.2.2.18` -/

section StrongToAbelianBridge

/-- Final-object invariance of `LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE`. -/
theorem hasStrongCohomologicalDimLE_iff_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {t₁ t₂ : C _⦋0⦌} (ht₁ : IsFinal C t₁) (ht₂ : IsFinal C t₂) (n : ℕ) :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t₁ n ↔
      LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t₂ n := by
  let e := (isTerminalOfIsFinal ht₁).uniqueUpToIso (isTerminalOfIsFinal ht₂)
  constructor
  · intro h k hnk x hx
    obtain ⟨s⟩ := h k hnk x hx
    obtain ⟨s', -⟩ := exists_edge_of_homotopyCategory_hom (e.inv ≫ homMk s)
    exact ⟨s'⟩
  · intro h k hnk x hx
    obtain ⟨s⟩ := h k hnk x hx
    obtain ⟨s', -⟩ := exists_edge_of_homotopyCategory_hom (e.hom ≫ homMk s)
    exact ⟨s'⟩

/-- Low-degree (`n = 0`) gerbe-layer decomposition of `HasStrongCohomologicalDimLE`. -/
theorem hasStrongCohomologicalDimLE_zero_iff {C : SSet.{u}} {t : C _⦋0⦌} :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 0 ↔
      (∀ x : C _⦋0⦌, IsGerbe 0 x → Nonempty (Edge t x)) ∧
      LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 1 := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ h 0 (Nat.le_refl 0) x hx, h.mono (Nat.zero_le 1)⟩
  · rintro ⟨h0, h1⟩ k _ x hx
    cases k with
    | zero => exact h0 x hx
    | succ k' => exact h1 (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) x hx

/-- Low-degree (`n = 1`) gerbe-layer decomposition of `HasStrongCohomologicalDimLE`. -/
theorem hasStrongCohomologicalDimLE_one_iff {C : SSet.{u}} {t : C _⦋0⦌} :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 1 ↔
      (∀ x : C _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 2 := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ h 1 (Nat.le_refl 1) x hx, h.mono (by decide : 1 ≤ 2)⟩
  · rintro ⟨h1, h2⟩ k hk x hx
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · exact h1 x hx
    · exact h2 k hk2 x hx

/-- Full low-degree (`0`-gerbes, `1`-gerbes, and `k ≥ 2`) decomposition of
`HasStrongCohomologicalDimLE C t 0`. -/
theorem hasStrongCohomologicalDimLE_zero_iff_gerbes {C : SSet.{u}} {t : C _⦋0⦌} :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 0 ↔
      (∀ x : C _⦋0⦌, IsGerbe 0 x → Nonempty (Edge t x)) ∧
      (∀ x : C _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE C t 2 := by
  rw [hasStrongCohomologicalDimLE_zero_iff, hasStrongCohomologicalDimLE_one_iff]

variable {X : SSet.{u + 1}}

/-- Remark 7.2.2.19 `HasStrongCohomologicalDimLE` implies `ToposCohomologyGroups.HasStrongCohomologicalDimLE`
(all-EM cohomology vanishing in degrees `k > n`). -/
theorem toposStrongCohomologicalDimLE_of_hasStrongCohomologicalDimLE
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ}
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n) :
    ToposCohomologyGroups.HasStrongCohomologicalDimLE X t (n : WithBot ℕ) :=
  let := hX.connectivityAmbient.quasicategory
  (hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE ht n).1
    (h.hasPointedEMVanishingLE hX ht)

/-- Remark 7.2.2.19 `HasStrongCohomologicalDimLE` implies `ToposCohomologyGroups.HasCohomologicalDimLE`. -/
theorem hasCohomologicalDimLE_of_hasStrongCohomologicalDimLE
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ}
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n) :
    ToposCohomologyGroups.HasCohomologicalDimLE X hX t (n : WithBot ℕ) :=
  (toposStrongCohomologicalDimLE_of_hasStrongCohomologicalDimLE hX ht h).hasCohomologicalDimLE hX

/-- Remark 7.2.2.19 `HasStrongCohomologicalDimLE` implies `HigherToposTheory.HasCohomologicalDimensionLE`. -/
theorem hasCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ}
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n) :
    HasCohomologicalDimensionLE X t (n : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  rw [hasCohomologicalDimensionLE_iff]
  intro k hk p hp
  have hSub : Subsingleton (emCohomologySet t p) :=
    toposStrongCohomologicalDimLE_of_hasStrongCohomologicalDimLE hX ht h k hk p
      hp.isEilenbergMacLaneObject
  exact (cohomologySetEquivHom t (emTarget p)).symm.subsingleton

variable (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-- **Main Bridge Theorem (HTT Remark 7.2.2.19 → Definition 7.2.2.18).**
Every `∞`-topos of strong cohomological dimension `≤ n` (`n : ℕ`, including `n = 0, 1`) has
literal abelian cohomological dimension `≤ n` (`HasAbelianCohomologicalDimensionLE`). -/
theorem hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ}
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n) :
    HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) :=
  (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX (n : WithBot ℕ)).2
    (hasCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht h)

/-- Direct abelian cohomology vanishing `H^k(X; A) = *` for `k > n` from strong cohomological
dimension `≤ n`. -/
theorem subsingleton_abelianCohomologySet_of_hasStrongCohomologicalDimLE
    {t : X _⦋0⦌} (ht : IsFinal X t) {n k : ℕ} (hnk : n < k)
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n)
    (A : CommGrp (discreteObjectsCategory X)) :
    Subsingleton (abelianCohomologySet hX t k A) :=
  hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht h k
    (WithBot.coe_lt_coe.2 hnk) A

/-- Direct group-triviality form (`x = 1` in `H^k(X; A)`) from strong cohomological dimension `≤ n`. -/
theorem abelianCohomology_eq_one_of_hasStrongCohomologicalDimLE
    {t : X _⦋0⦌} (ht : IsFinal X t) {n k : ℕ} (hnk : n < k)
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n)
    (A : CommGrp (discreteObjectsCategory X)) :
    letI := abelianCohomologyCommGroup hX t k A
    ∀ x : abelianCohomologySet hX t k A, x = 1 :=
  (hasAbelianCohomologicalDimensionLE_iff_eq_one hX).1
    (hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht h)
    k (WithBot.coe_lt_coe.2 hnk) A

/-- **Direct Proposition 7.2.2.12(2) nonabelian `H¹` vanishing from strong cohomological dimension
`≤ 0`.** If every `k`-gerbe (`k ≥ 0`) admits a global section, then `H¹(X; G) = *` for every sheaf
of (possibly nonabelian) groups `G : Grp (Disc X)`. -/
theorem subsingleton_nonabelianCohomologyOne_of_hasStrongCohomologicalDimLE_zero
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (h : LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 0)
    (G : Grp (discreteObjectsCategory X)) :
    Subsingleton ((nonabelianCohomologyOneFunctor hX t).obj G) :=
  ((toposStrongCohomologicalDimLE_zero_iff hX).1
    (toposStrongCohomologicalDimLE_of_hasStrongCohomologicalDimLE hX ht h)).1 G

/-- **Exact equivalence for `n ≥ 2` under `GerbeObstructionClasses` (HTT Remark 7.2.2.19 vs
Definition 7.2.2.18).** For `n ≥ 2`, assuming the `k`-gerbe obstruction classes of Corollary
7.2.2.27 (`GerbeObstructionClasses X t`), strong cohomological dimension `≤ n` is equivalent to
literal abelian cohomological dimension `≤ n`. -/
theorem hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t) :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t n ↔
      HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) := by
  let := hX.connectivityAmbient.quasicategory
  refine ⟨hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht, fun hAb ↦ ?_⟩
  have hCoh : HasCohomologicalDimensionLE X t (n : WithBot ℕ) :=
    (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX _).1 hAb
  have hAllEM := (hasCohomologicalDimensionLE_iff_of_one_le (by omega : 1 ≤ n)).1 hCoh
  intro k hnk x hx
  obtain ⟨p, c, hpEM, hiff⟩ := hG k (by omega : 2 ≤ k) x hx
  have hSub : Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emTarget p)) :=
    hAllEM (k + 1) (by omega : n < k + 1) p hpEM
  have hsrc : IsFinal X (emSource p) := (isEilenbergMacLaneObject_iff.1 hpEM).1
  let e : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emSource p) :=
    ((isTerminalOfIsFinal ht).uniqueUpToIso (isTerminalOfIsFinal hsrc)).hom
  have hNonempty : Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) :=
    hiff.2 ⟨e, hSub.elim _ _⟩
  obtain ⟨φ⟩ := hNonempty
  obtain ⟨s, -⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨s⟩

/-- **Exact `n = 1` characterization under `GerbeObstructionClasses` (HTT Remark 7.2.2.19).**
Strong cohomological dimension `≤ 1` is equivalent to vanishing of all `1`-gerbes together with
abelian cohomological dimension `≤ 1` (and even with abelian cohomological dimension `≤ 2`, since
vanishing of all `1`-gerbes already forces `H²(X; A) = 0`). -/
theorem hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses
    {t : X _⦋0⦌} (ht : IsFinal X t) (hG : GerbeObstructionClasses X t) :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 1 ↔
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) := by
  constructor
  · intro h
    exact ⟨(hasStrongCohomologicalDimLE_one_iff.1 h).1,
      hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht h⟩
  · rintro ⟨h1, hAb1⟩
    exact hasStrongCohomologicalDimLE_one_iff.2
      ⟨h1, (hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le
        hX ht (le_refl 2) hG).2
          (HasAbelianCohomologicalDimensionLE.mono hX hAb1 (WithBot.coe_le_coe.2 (by decide : 1 ≤ 2)))⟩

/-- Variant of `hasStrongCohomologicalDimLE_one_iff_of_gerbeObstructionClasses` requiring only
abelian cohomological dimension `≤ 2` alongside `1`-gerbe vanishing. -/
theorem hasStrongCohomologicalDimLE_one_iff_gerbe1_and_abelianTwo
    {t : X _⦋0⦌} (ht : IsFinal X t) (hG : GerbeObstructionClasses X t) :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 1 ↔
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((2 : ℕ) : WithBot ℕ) := by
  rw [hasStrongCohomologicalDimLE_one_iff,
    hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le
      hX ht (le_refl 2) hG]

/-- **Exact `n = 0` characterization under `GerbeObstructionClasses` (HTT Remark 7.2.2.19).**
Strong cohomological dimension `≤ 0` is equivalent to vanishing of all `0`-gerbes and `1`-gerbes
together with abelian cohomological dimension `≤ 0` (or `≤ 2`). -/
theorem hasStrongCohomologicalDimLE_zero_iff_of_gerbeObstructionClasses
    {t : X _⦋0⦌} (ht : IsFinal X t) (hG : GerbeObstructionClasses X t) :
    LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE X t 0 ↔
      (∀ x : X _⦋0⦌, IsGerbe 0 x → Nonempty (Edge t x)) ∧
      (∀ x : X _⦋0⦌, IsGerbe 1 x → Nonempty (Edge t x)) ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) := by
  constructor
  · intro h
    have ⟨h0, h1, _⟩ := hasStrongCohomologicalDimLE_zero_iff_gerbes.1 h
    exact ⟨h0, h1, hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE hX ht h⟩
  · rintro ⟨h0, h1, hAb0⟩
    exact hasStrongCohomologicalDimLE_zero_iff_gerbes.2
      ⟨h0, h1, (hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le
        hX ht (le_refl 2) hG).2
          (HasAbelianCohomologicalDimensionLE.mono hX hAb0 (WithBot.coe_le_coe.2 (Nat.zero_le 2)))⟩

/-- **Corollary 7.2.2.30 via Remark 7.2.2.19 and literal Definition 7.2.2.18 (`n ≥ 2`).**
Under finite homotopy dimension and `GerbeObstructionClasses X t`, homotopy dimension `≤ n`
(`n ≥ 2`) is equivalent to literal abelian cohomological dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le_of_gerbeObstructionClasses
    {t : X _⦋0⦌} (ht : IsFinal X t) (hfin : HasFiniteHomotopyDimension X t)
    {n : ℕ} (hn : 2 ≤ n) (hG : GerbeObstructionClasses X t) :
    HasHomotopyDimensionLE X t n ↔ HasAbelianCohomologicalDimensionLE X hX t (n : WithBot ℕ) :=
  (hasHomotopyDimensionLE_iff_hasStrongCohomologicalDimLE_of_hasFiniteHomotopyDimension
    hX ht hfin n).trans
    (hasStrongCohomologicalDimLE_iff_hasAbelianCohomologicalDimensionLE_of_two_le hX ht hn hG)

end StrongToAbelianBridge

/-! ### Section 3: Concrete simplicial & slice `∞`-topos low-degree (`n = 0, 1`) separation via `B A₅` -/

section ClassifyingSpaceSeparation

/-- The classifying Kan complex `B Γ = N(SingleObj Γ)` in `KanCat.{u}`. -/
abbrev classifyingKan (Γ : Type u) [Group Γ] : KanCat.{u} :=
  HigherToposTheory.SpacesVsSetSheaves.classifyingSpace Γ

/-- The classifying space `B Γ` as an object of `spaces.{u}`. -/
abbrev classifyingSpace (Γ : Type u) [Group Γ] : spaces.{u} _⦋0⦌ :=
  spaces.ofKan (classifyingKan Γ)

private theorem range_stdSimplex_map_le_boundary {k m : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌)
    (hmiss : ∃ r : Fin (m + 1), ∀ a : Fin (k + 1), u.toOrderHom a ≠ r) :
    Subcomplex.range (stdSimplex.map u : (Δ[k] : SSet.{u}) ⟶ Δ[m]) ≤ ∂Δ[m] := by
  rintro ⟨⟨n⟩⟩ x ⟨y, rfl⟩
  rw [SSet.mem_boundary_iff_notMem_range]
  obtain ⟨r, hr⟩ := hmiss
  refine ⟨r, ?_⟩
  rintro ⟨a, ha⟩
  exact hr (stdSimplex.asOrderHom y a) ha

private theorem yonedaEquiv_stdSimplex_map_comp_apply {Γ : Type u} [Group Γ] {k m : ℕ}
    (u : ⦋k⦌ ⟶ ⦋m⦌) (f : (Δ[m] : SSet.{u}) ⟶ nerve (SingleObj Γ)) (a b : Fin (k + 1))
    (hab : a ≤ b) :
    (SSet.yonedaEquiv (stdSimplex.map u ≫ f)).map (homOfLE hab) =
      (SSet.yonedaEquiv f).map (homOfLE (u.toOrderHom.monotone hab)) := by
  have h1 : SSet.yonedaEquiv (stdSimplex.map u ≫ f) =
      (nerve (SingleObj Γ)).map u.op (SSet.yonedaEquiv f) := by
    rw [SSet.yonedaEquiv_comp]
    have hnat := ConcreteCategory.congr_hom (f.naturality u.op) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat
  rw [h1]
  rfl

/-- Every classifying space `B Γ` is `1`-truncated in `spaces.{u}` (all `∂Δ[m] ⟶ N(SingleObj Γ)`
extend to `Δ[m]` for `m ≥ 3` since the nerve is 2-coskeletal). -/
theorem isTruncatedObject_one_classifyingSpace (Γ : Type u) [Group Γ] :
    IsTruncatedObject (1 : ℤ) (classifyingSpace Γ) := by
  let : (nerve (SingleObj Γ)).KanComplex :=
    HigherToposTheory.SpacesVsSetSheaves.kanComplex_nerve_singleObj Γ
  change IsTruncatedObject (1 : ℤ) (spaces.ofKan (KanCat.of (nerve (SingleObj Γ))))
  rw [isTruncatedObject_spaces_iff, isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm f
  have hm3 : 3 ≤ m := by omega
  let edgeMap {i j : Fin (m + 1)} (hij : i ≤ j) : (Δ[1] : SSet.{u}) ⟶ ∂Δ[m] :=
    Subcomplex.lift (stdSimplex.map (SimplexCategory.mkOfLe i j hij))
      (range_stdSimplex_map_le_boundary _ (by
        have hcard : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j := by
          by_contra h
          push Not at h
          have hle : Fintype.card (Fin (m + 1)) ≤ 2 := by
            have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j} := by
              intro k _
              by_cases h1 : k = i
              · simp [h1]
              · simp [h k h1]
            calc Fintype.card (Fin (m + 1)) = (Finset.univ : Finset (Fin (m + 1))).card := rfl
              _ ≤ ({i, j} : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          simp only [Fintype.card_fin] at hle
          omega
        obtain ⟨k, hki, hkj⟩ := hcard
        exact ⟨k, fun a ha ↦ by fin_cases a <;> [exact hki ha.symm; exact hkj ha.symm]⟩))
  let triMap {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l) : (Δ[2] : SSet.{u}) ⟶ ∂Δ[m] :=
    Subcomplex.lift
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![i, j, l], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [le_trans hij hjl]⟩))
      (range_stdSimplex_map_le_boundary _ (by
        have hcard : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j ∧ k ≠ l := by
          by_contra h
          push Not at h
          have hle : Fintype.card (Fin (m + 1)) ≤ 3 := by
            have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j, l} := by
              intro k _
              by_cases h1 : k = i
              · simp [h1]
              · by_cases h2 : k = j
                · simp [h2]
                · simp [h k h1 h2]
            calc Fintype.card (Fin (m + 1)) = (Finset.univ : Finset (Fin (m + 1))).card := rfl
              _ ≤ ({i, j, l} : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
              _ ≤ 3 := Finset.card_le_three
          simp only [Fintype.card_fin] at hle
          omega
        obtain ⟨k, hki, hkj, hkl⟩ := hcard
        exact ⟨k, fun a ha ↦ by
          fin_cases a
          · exact hki ha.symm
          · exact hkj ha.symm
          · exact hkl ha.symm⟩))
  let α {i j : Fin (m + 1)} (hij : i ≤ j) : SingleObj.star Γ ⟶ SingleObj.star Γ :=
    (SSet.yonedaEquiv (edgeMap hij ≫ f)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hα_comp {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
      α hij ≫ α hjl = α (le_trans hij hjl) := by
    let τ : (nerve (SingleObj Γ)) _⦋2⦌ := SSet.yonedaEquiv (triMap hij hjl ≫ f)
    have hface (u : ⦋1⦌ ⟶ ⦋2⦌) (a b : Fin (m + 1)) (hab : a ≤ b)
        (hu : stdSimplex.map u ≫ triMap hij hjl = edgeMap hab) :
        τ.map (homOfLE (u.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1))) = α hab := by
      have h1 : stdSimplex.map u ≫ triMap hij hjl ≫ f = edgeMap hab ≫ f := by
        rw [← Category.assoc, hu]
      have h2 := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj Γ) ↦
        (SSet.yonedaEquiv q).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h1
      exact (yonedaEquiv_stdSimplex_map_comp_apply u (triMap hij hjl ≫ f) 0 1 (by decide)).symm.trans h2
    have h01 : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = α hij :=
      hface (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) i j hij (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    have h12 : τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = α hjl :=
      hface (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)) j l hjl (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    have h02 : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = α (le_trans hij hjl) :=
      hface (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) i l (le_trans hij hjl) (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    rw [← h01, ← h12, ← h02, ← τ.map_comp]
    rfl
  have hα_id (i : Fin (m + 1)) : α (le_refl i) = 𝟙 (SingleObj.star Γ) := by
    have h := hα_comp (le_refl i) (le_refl i)
    let g : Γ := α (le_refl i)
    have hmul : g * g = g := h
    have hinv := congrArg (g⁻¹ * ·) hmul
    change g = 1
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hinv
  let σ : (nerve (SingleObj Γ)) _⦋m⦌ :=
    { obj := fun _ ↦ SingleObj.star Γ
      map := fun {i j} hij ↦ α (leOfHom hij)
      map_id := fun i ↦ hα_id i
      map_comp := fun {i j l} hij hjl ↦ (hα_comp (leOfHom hij) (leOfHom hjl)).symm }
  refine ⟨SSet.yonedaEquiv.symm σ, ?_⟩
  apply SSet.hom_ext
  intro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b hab ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let u : ⦋1⦌ ⟶ ⦋k⦌ := SimplexCategory.mkOfLe a b (leOfHom hab)
  have hsab : stdSimplex.asOrderHom s.val a ≤ stdSimplex.asOrderHom s.val b :=
    (stdSimplex.asOrderHom s.val).monotone (leOfHom hab)
  have hEdge : stdSimplex.map u ≫ SSet.yonedaEquiv.symm s = edgeMap hsab := by
    apply (cancel_mono (boundary m).ι).1
    rw [Subcomplex.lift_ι, Category.assoc]
    have hι : SSet.yonedaEquiv.symm s ≫ (boundary m).ι =
        stdSimplex.map (stdSimplex.objEquiv s.val) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
      apply stdSimplex.objEquiv.injective
      exact (Equiv.apply_symm_apply _ _).symm
    rw [hι, ← stdSimplex.map_comp]
    congr 1; ext x; fin_cases x <;> rfl
  have hR : (f.app (op ⦋k⦌) s).map hab = α hsab := by
    have h1 : stdSimplex.map u ≫ SSet.yonedaEquiv.symm s ≫ f = edgeMap hsab ≫ f := by
      rw [← Category.assoc, hEdge]
    have h2 := congrArg (fun q : (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj Γ) ↦
      (SSet.yonedaEquiv q).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h1
    have h3 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ f) = f.app (op ⦋k⦌) s := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h4 := yonedaEquiv_stdSimplex_map_comp_apply u (SSet.yonedaEquiv.symm s ≫ f) 0 1 (by decide)
    rw [h3] at h4
    exact h4.symm.trans h2
  have hL : (((boundary m).ι ≫ SSet.yonedaEquiv.symm σ).app (op ⦋k⦌) s).map hab = α hsab := by
    rfl
  exact hL.trans hR.symm

/-- Every classifying space `B Γ` is connected (`1`-connective) in `spaces.{u}`, since `B Γ` has
a single vertex and therefore `B Γ ⟶ Δ[0]` is a `0`-truncation onto a final object. -/
theorem isNConnectiveObject_one_classifyingSpace (Γ : Type u) [Group Γ] :
    IsNConnectiveObject 1 (classifyingSpace Γ) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let p : classifyingKan Γ ⟶ KanCat.of (Δ[0] : SSet.{u}) :=
    ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  have hLoc : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) := by
    rw [isLocalizationMorphism_spacesEdgeOfHom_iff]
    refine ⟨(isTruncatedObject_spaces_iff 0 _).1
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_standardPoint).mono (by decide)),
      ?_, ?_⟩
    · intro a b _
      obtain ⟨x, rfl⟩ := π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := π₀.mk_surjective b
      exact congrArg π₀.mk (ComposableArrows.ext₀ rfl)
    · intro c
      obtain ⟨z, rfl⟩ := π₀.mk_surjective c
      let v₀ : (classifyingKan Γ).obj _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star Γ)
      refine ⟨π₀.mk v₀, ?_⟩
      rw [mapπ₀_mk]
      exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
  exact isConnectedObject_iff.1
    ((isInfinityTopos_spaces.isConnectedObject_iff_isFinal hLoc).2 isFinal_standardPoint)

/-- Every classifying space `B Γ` is a `1`-gerbe in `spaces.{u}`. -/
theorem isGerbe_one_classifyingSpace (Γ : Type u) [Group Γ] :
    IsGerbe 1 (classifyingSpace Γ) :=
  ⟨isTruncatedObject_one_classifyingSpace Γ, isNConnectiveObject_one_classifyingSpace Γ⟩

/-- Equivalence between `nerve (SingleObj Γ) ⟶ nerve (SingleObj G)` and group homomorphisms
`Γ →* G` (via `groupNerveFullyFaithful`). -/
private def nerveSingleObjHomEquiv (Γ G : Type u) [Group Γ] [Group G] :
    (nerve (SingleObj Γ) ⟶ nerve (SingleObj G)) ≃ (Γ →* G) :=
  (groupNerveFullyFaithful.homEquiv (X := GrpCat.of Γ) (Y := GrpCat.of G)).symm.trans
    { toFun := fun f ↦ f.hom
      invFun := fun φ ↦ GrpCat.ofHom φ
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Two group homomorphisms `f, g : Γ →* G` induce simplicially homotopic maps `B Γ ⟶ B G` if
and only if they agree up to an inner automorphism of `G` (`UpToInner f g`). -/
theorem nonempty_homotopy_nerveMap_iff_upToInner {Γ G : Type u} [Group Γ] [Group G]
    (f g : Γ →* G) :
    Nonempty (SSet.Homotopy (nerveMap (SingleObj.mapHom Γ G f))
      (nerveMap (SingleObj.mapHom Γ G g))) ↔ UpToInner f g := by
  constructor
  · rintro ⟨H⟩
    let e01 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let e1 : (nerve (SingleObj Γ)) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (SingleObj.star Γ))
    let h : G := (H.h.app (op ⦋1⦌) (e1, e01)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    refine ⟨h, fun x ↦ ?_⟩
    let x1 : (nerve (SingleObj Γ)) _⦋2⦌ :=
      ComposableArrows.mk₂ (X₀ := SingleObj.star Γ) (X₁ := SingleObj.star Γ)
        (X₂ := SingleObj.star Γ) (𝟙 (SingleObj.star Γ))
        (x : SingleObj.star Γ ⟶ SingleObj.star Γ)
    let x2 : (nerve (SingleObj Γ)) _⦋2⦌ :=
      ComposableArrows.mk₂ (X₀ := SingleObj.star Γ) (X₁ := SingleObj.star Γ)
        (X₂ := SingleObj.star Γ) (x : SingleObj.star Γ ⟶ SingleObj.star Γ)
        (𝟙 (SingleObj.star Γ))
    let α1 : (Δ[1] : SSet.{u}) _⦋2⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩)
    let α2 : (Δ[1] : SSet.{u}) _⦋2⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩)
    let p1 : (nerve (SingleObj Γ) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (x1, α1)
    let p2 : (nerve (SingleObj Γ) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (x2, α2)
    let τ1 : (nerve (SingleObj G)) _⦋2⦌ := H.h.app (op ⦋2⦌) p1
    let τ2 : (nerve (SingleObj G)) _⦋2⦌ := H.h.app (op ⦋2⦌) p2
    have hτ1_01 : τ1.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = h := by
      have hnat := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (2 : Fin 3)).op) p1
      have hd : (nerve (SingleObj G)).map (SimplexCategory.δ (2 : Fin 3)).op τ1 =
          H.h.app (op ⦋1⦌) (e1, e01) := by
        refine hnat.symm.trans ?_
        refine congrArg (H.h.app (op ⦋1⦌)) ?_
        refine Prod.ext ?_ ?_
        · change (nerve (SingleObj Γ)).map (SimplexCategory.δ (2 : Fin 3)).op x1 = e1
          refine ComposableArrows.ext₁ rfl rfl ?_
          change 𝟙 (SingleObj.star Γ) = eqToHom rfl ≫ 𝟙 (SingleObj.star Γ) ≫ eqToHom rfl
          simp
        · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      exact congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
        c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hd
    have hτ1_12 : τ1.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = g x := by
      let ex : (nerve (SingleObj Γ)) _⦋1⦌ :=
        ComposableArrows.mk₁ (X₀ := SingleObj.star Γ) (X₁ := SingleObj.star Γ)
          (x : SingleObj.star Γ ⟶ SingleObj.star Γ)
      have hnat := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (0 : Fin 3)).op) p1
      have hd : (nerve (SingleObj G)).map (SimplexCategory.δ (0 : Fin 3)).op τ1 =
          (nerveMap (SingleObj.mapHom Γ G g)).app (op ⦋1⦌) ex := by
        refine hnat.symm.trans (Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) ex))
        refine congrArg (H.h.app (op ⦋1⦌)) ?_
        refine Prod.ext ?_ ?_
        · change (nerve (SingleObj Γ)).map (SimplexCategory.δ (0 : Fin 3)).op x1 = ex
          refine ComposableArrows.ext₁ rfl rfl ?_
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
        · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      exact congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
        c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hd
    have hτ2_01 : τ2.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = f x := by
      let ex : (nerve (SingleObj Γ)) _⦋1⦌ :=
        ComposableArrows.mk₁ (X₀ := SingleObj.star Γ) (X₁ := SingleObj.star Γ)
          (x : SingleObj.star Γ ⟶ SingleObj.star Γ)
      have hnat := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (2 : Fin 3)).op) p2
      have hd : (nerve (SingleObj G)).map (SimplexCategory.δ (2 : Fin 3)).op τ2 =
          (nerveMap (SingleObj.mapHom Γ G f)).app (op ⦋1⦌) ex := by
        refine hnat.symm.trans (Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) ex))
        refine congrArg (H.h.app (op ⦋1⦌)) ?_
        refine Prod.ext ?_ ?_
        · change (nerve (SingleObj Γ)).map (SimplexCategory.δ (2 : Fin 3)).op x2 = ex
          refine ComposableArrows.ext₁ rfl rfl ?_
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
        · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      exact congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
        c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hd
    have hτ2_12 : τ2.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = h := by
      have hnat := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (0 : Fin 3)).op) p2
      have hd : (nerve (SingleObj G)).map (SimplexCategory.δ (0 : Fin 3)).op τ2 =
          H.h.app (op ⦋1⦌) (e1, e01) := by
        refine hnat.symm.trans ?_
        refine congrArg (H.h.app (op ⦋1⦌)) ?_
        refine Prod.ext ?_ ?_
        · change (nerve (SingleObj Γ)).map (SimplexCategory.δ (0 : Fin 3)).op x2 = e1
          refine ComposableArrows.ext₁ rfl rfl ?_
          change 𝟙 (SingleObj.star Γ) = eqToHom rfl ≫ 𝟙 (SingleObj.star Γ) ≫ eqToHom rfl
          simp
        · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      exact congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
        c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hd
    have hdiag : τ1.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        τ2.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
      have hnat1 := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (1 : Fin 3)).op) p1
      have hnat2 := ConcreteCategory.congr_hom
        (H.h.naturality (SimplexCategory.δ (1 : Fin 3)).op) p2
      have hd : (nerve (SingleObj G)).map (SimplexCategory.δ (1 : Fin 3)).op τ1 =
          (nerve (SingleObj G)).map (SimplexCategory.δ (1 : Fin 3)).op τ2 := by
        refine hnat1.symm.trans (Eq.trans ?_ hnat2)
        refine congrArg (H.h.app (op ⦋1⦌)) ?_
        refine Prod.ext ?_ ?_
        · change (nerve (SingleObj Γ)).map (SimplexCategory.δ (1 : Fin 3)).op x1 =
            (nerve (SingleObj Γ)).map (SimplexCategory.δ (1 : Fin 3)).op x2
          refine ComposableArrows.ext₁ rfl rfl ?_
          change (𝟙 (SingleObj.star Γ) ≫ (x : SingleObj.star Γ ⟶ SingleObj.star Γ)) =
            eqToHom rfl ≫ ((x : SingleObj.star Γ ⟶ SingleObj.star Γ) ≫ 𝟙 (SingleObj.star Γ)) ≫
              eqToHom rfl
          simp
        · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      exact congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
        c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hd
    have h1 : τ1.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = g x * h := by
      have hc := τ1.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      rw [hτ1_01, hτ1_12] at hc
      exact hc
    have h2 : τ2.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = h * f x := by
      have hc := τ2.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      rw [hτ2_01, hτ2_12] at hc
      exact hc
    have heq : g x * h = h * f x := h1.symm.trans (hdiag.trans h2)
    exact eq_mul_inv_of_mul_eq heq
  · rintro ⟨h, hh⟩
    let cyl : nerve (SingleObj Γ) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G) :=
      { app := fun n ↦ ↾fun p ↦
          let c := p.1
          let α := (stdSimplex.objEquiv p.2).toOrderHom
          { obj := fun _ ↦ SingleObj.star G
            map := fun {i j} hij ↦
              if α i = 0 then
                if α j = 0 then f (c.map hij) else h * f (c.map hij)
              else g (c.map hij)
            map_id := fun i ↦ by
              by_cases hi : α i = 0
              · simp [hi, c.map_id, SingleObj.id_as_one]
              · simp [hi, c.map_id, SingleObj.id_as_one]
            map_comp := fun {i j k} hij hjk ↦ by
              have hle₁ : α i ≤ α j := α.monotone (leOfHom hij)
              have hle₂ : α j ≤ α k := α.monotone (leOfHom hjk)
              change _ = _ * _
              have hc : c.map (hij ≫ hjk) = (c.map hjk : Γ) * (c.map hij : Γ) := c.map_comp hij hjk
              by_cases hi : α i = 0
              · by_cases hj : α j = 0
                · by_cases hk : α k = 0
                  · simp [hi, hj, hk, hc, map_mul]
                  · simp [hi, hj, hk, hc, map_mul, mul_assoc]
                · have hk : α k ≠ 0 := fun hk0 ↦ hj (le_antisymm (hk0 ▸ hle₂) (Fin.zero_le _))
                  simp only [hi, hj, hk, ↓reduceIte, hc, map_mul, hh]
                  group
              · have hj : α j ≠ 0 := fun hj0 ↦ hi (le_antisymm (hj0 ▸ hle₁) (Fin.zero_le _))
                simp [hi, hj, hc, map_mul] }
        naturality := fun _ _ _ ↦ by
          ext ⟨c, p⟩
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl }
    refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder cyl ?_ ?_⟩
    · apply SSet.hom_ext
      intro n
      ext c
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j hij ↦ ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change (if (0 : Fin 2) = 0 then if (0 : Fin 2) = 0 then f (c.map hij) else h * f (c.map hij)
        else g (c.map hij)) = f (c.map hij)
      simp
    · apply SSet.hom_ext
      intro n
      ext c
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j hij ↦ ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change (if (1 : Fin 2) = 0 then if (1 : Fin 2) = 0 then f (c.map hij) else h * f (c.map hij)
        else g (c.map hij)) = g (c.map hij)
      simp

/-- **Canonical identification of `h(spaces)` morphisms `B Γ ⟶ B G` with `NonabelianH1 Γ G`.** -/
def classifyingSpaceHomEquivNonabelianH1 (Γ G : Type u) [Group Γ] [Group G] :
    (HomotopyCategory.mk (classifyingSpace Γ) ⟶ HomotopyCategory.mk (classifyingSpace G)) ≃
      NonabelianH1 Γ G := by
  let toMap : NonabelianH1 Γ G →
      (HomotopyCategory.mk (classifyingSpace Γ) ⟶ HomotopyCategory.mk (classifyingSpace G)) :=
    Quot.lift (fun φ ↦ homMk (spacesEdgeOfHom (X := classifyingKan Γ) (Y := classifyingKan G)
        (ObjectProperty.homMk (nerveMap (SingleObj.mapHom Γ G φ)))))
      (fun f g h ↦ (homMk_spacesEdgeOfHom_eq_iff_homotopy _ _).2
        ((nonempty_homotopy_nerveMap_iff_upToInner f g).2 h))
  refine (Equiv.ofBijective toMap ⟨?_, ?_⟩).symm
  · intro a b hab
    obtain ⟨f, rfl⟩ := Quot.mk_surjective a
    obtain ⟨g, rfl⟩ := Quot.mk_surjective b
    exact Quot.sound ((nonempty_homotopy_nerveMap_iff_upToInner f g).1
      ((homMk_spacesEdgeOfHom_eq_iff_homotopy _ _).1 hab))
  · intro ψ
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    change Edge (spaces.ofKan (classifyingKan Γ)) (spaces.ofKan (classifyingKan G)) at e
    let f : classifyingKan Γ ⟶ classifyingKan G := spacesHom e
    let φ : Γ →* G := nerveSingleObjHomEquiv Γ G f.hom
    refine ⟨NonabelianH1.mk φ, ?_⟩
    change homMk (spacesEdgeOfHom (ObjectProperty.homMk (nerveMap (SingleObj.mapHom Γ G φ)))) =
      homMk e
    have hf : ObjectProperty.homMk (nerveMap (SingleObj.mapHom Γ G φ)) = f := by
      ext1
      exact (nerveSingleObjHomEquiv Γ G).left_inv f.hom
    rw [hf]
    exact congrArg homMk (spacesEdgeOfHom_spacesHom e)

@[simp]
theorem classifyingSpaceHomEquivNonabelianH1_homMk {Γ G : Type u} [Group Γ] [Group G]
    (φ : Γ →* G) :
    classifyingSpaceHomEquivNonabelianH1 Γ G
      (homMk (spacesEdgeOfHom (X := classifyingKan Γ) (Y := classifyingKan G)
        (ObjectProperty.homMk (nerveMap (SingleObj.mapHom Γ G φ))))) =
      NonabelianH1.mk φ :=
  Equiv.symm_apply_apply _ (NonabelianH1.mk φ)

/-- **Canonical identification `π₀ Map_{spaces}(B Γ, B G) ≃ NonabelianH1 Γ G`.** -/
def classifyingSpaceCohomologySetEquivNonabelianH1 (Γ G : Type u) [Group Γ] [Group G] :
    cohomologySet (classifyingSpace Γ) (classifyingSpace G) ≃ NonabelianH1 Γ G :=
  (cohomologySetEquivHom (classifyingSpace Γ) (classifyingSpace G)).trans
    (classifyingSpaceHomEquivNonabelianH1 Γ G)

/-- For abelian `A`, `π₀ Map_{spaces}(B Γ, B A) ≃ (Γ →* A)` with zero inner-automorphism ambiguity. -/
def classifyingSpaceCohomologySetEquivHomOfCommGroup (Γ A : Type u) [Group Γ] [CommGroup A] :
    cohomologySet (classifyingSpace Γ) (classifyingSpace A) ≃ (Γ →* A) :=
  (classifyingSpaceCohomologySetEquivNonabelianH1 Γ A).trans
    (NonabelianH1.equivHomOfCommGroup Γ A)

/-- **Abelian degree-1 vanishing on `B A₅` (constant coefficients).** For every abelian group `A`,
`π₀ Map_{spaces}(B A₅, B A)` is a singleton (`H¹(B A₅; A) = 0`). -/
theorem subsingleton_cohomologySet_classifyingSpace_alternatingFive_of_commGroup
    (A : Type 0) [CommGroup A] :
    Subsingleton (cohomologySet (classifyingSpace (alternatingGroup (Fin 5)))
      (classifyingSpace A)) := by
  have := subsingleton_nonabelianH1_alternatingFive_of_commGroup A
  exact (classifyingSpaceCohomologySetEquivNonabelianH1 (alternatingGroup (Fin 5)) A).subsingleton

/-- **Nonabelian degree-1 non-vanishing on `B A₅`.** In contrast to every abelian group `A`,
`π₀ Map_{spaces}(B A₅, B A₅)` is nontrivial (`H¹(B A₅; A₅) ≠ *`). -/
theorem not_subsingleton_cohomologySet_classifyingSpace_alternatingFive_self :
    ¬ Subsingleton (cohomologySet (classifyingSpace (alternatingGroup (Fin 5)))
      (classifyingSpace (alternatingGroup (Fin 5)))) := by
  intro hSub
  exact not_subsingleton_nonabelianH1_alternatingFive_self
    (classifyingSpaceCohomologySetEquivNonabelianH1 (alternatingGroup (Fin 5))
      (alternatingGroup (Fin 5))).symm.subsingleton

/-! #### Lifting the `B A₅` separation directly into the slice `∞`-topos `spaces_{/B A₅}` -/

/-- The canonical basepoint edge `Δ[0] ⟶ B Γ` in `spaces.{u}`. -/
@[expose] def classifyingSpaceBasepoint (Γ : Type u) [Group Γ] :
    Edge (spaces.ofKan (letI := LeanFormalizations.Quasicategories.kanComplex_standardPoint;
      KanCat.of (Δ[0] : SSet.{u}))) (classifyingSpace Γ) :=
  letI : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  spacesEdgeOfHom (X := KanCat.of (Δ[0] : SSet.{u})) (Y := classifyingKan Γ)
    (ObjectProperty.homMk (SSet.const (ComposableArrows.mk₀ (SingleObj.star Γ))))

/-- The pointed classifying space `Δ[0] ⟶ B Γ` is a degree-`1` Eilenberg–MacLane object in
`spaces.{u}`. -/
theorem isEilenbergMacLaneObject_one_classifyingSpaceBasepoint (Γ : Type u) [Group Γ] :
    IsEilenbergMacLaneObject 1 (arrowVertexOfEdge (classifyingSpaceBasepoint Γ)) :=
  (isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe _).2
    ⟨isFinal_standardPoint, isGerbe_one_classifyingSpace Γ⟩

/-- In the slice `∞`-topos `spaces_{/B Γ}`, the universal `Γ`-torsor `Δ[0] ⟶ B Γ` is a `0`-gerbe
(`0`-truncated and `0`-connective). -/
theorem isGerbe_zero_overcategoryVertex_classifyingSpaceBasepoint (Γ : Type u) [Group Γ] :
    IsGerbe 0 (overcategoryVertex (classifyingSpaceBasepoint Γ)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  rw [isGerbe_overcategoryVertex_iff isInfinityTopos_spaces]
  refine ⟨?_, ?_⟩
  · have hPt0 : IsTruncatedObject (0 : ℤ) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))) :=
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_standardPoint).mono (by decide)
    exact GerbeCohomologyClassification.isTruncatedMorphism_of_isTruncatedObject_succ
      (by decide : (-1 : ℤ) ≤ 0) hPt0 (isTruncatedObject_one_classifyingSpace Γ)
      (classifyingSpaceBasepoint Γ)
  · change IsNConnective 0 (classifyingSpaceBasepoint Γ)
    rw [isNConnective_zero_iff, isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    intro c
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    refine ⟨π₀.mk (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    dsimp only [classifyingSpaceBasepoint]
    rw [spacesHom_spacesEdgeOfHom]
    let v₀ : (nerve (SingleObj Γ)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star Γ)
    let v' : (nerve (SingleObj Γ)) _⦋0⦌ := v
    change mapπ₀ (SSet.const v₀) (π₀.mk (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk v'
    rw [mapπ₀_mk]
    exact congrArg π₀.mk (ComposableArrows.ext₀ rfl)

/-- For `Γ = A₅`, the universal `A₅`-torsor `Δ[0] ⟶ B A₅` admits no global section in the slice
`∞`-topos `spaces_{/B A₅}`. -/
theorem not_nonempty_edge_overcategoryVertex_alternatingFiveBasepoint :
    ¬ Nonempty (Edge (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
      (overcategoryVertex (classifyingSpaceBasepoint (alternatingGroup (Fin 5))))) := by
  let : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  rw [nonempty_edge_overcategoryVertex_iff_section]
  rintro ⟨s, hs⟩
  let toPt : classifyingKan (alternatingGroup (Fin 5)) ⟶ KanCat.of (Δ[0] : SSet.{0}) :=
    ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  have hsEq : s = homMk (spacesEdgeOfHom toPt) :=
    (isTerminalOfIsFinal isFinal_standardPoint).hom_ext _ _
  have hComp : homMk (spacesEdgeOfHom toPt) ≫
      homMk (classifyingSpaceBasepoint (alternatingGroup (Fin 5))) =
      homMk (spacesEdgeOfHom (X := classifyingKan (alternatingGroup (Fin 5)))
        (Y := classifyingKan (alternatingGroup (Fin 5)))
        (ObjectProperty.homMk (nerveMap (SingleObj.mapHom _ _ (1 : alternatingGroup (Fin 5) →*
          alternatingGroup (Fin 5)))))) := by
    change homMk (spacesEdgeOfHom toPt) ≫
      homMk (spacesEdgeOfHom (X := KanCat.of (Δ[0] : SSet.{0}))
        (Y := classifyingKan (alternatingGroup (Fin 5)))
        (ObjectProperty.homMk (SSet.const (ComposableArrows.mk₀
          (SingleObj.star (alternatingGroup (Fin 5))))))) = _
    rw [← homMk_spacesEdgeOfHom_comp]
    congr 2
  have hId : 𝟙 (HomotopyCategory.mk (classifyingSpace (alternatingGroup (Fin 5)))) =
      homMk (spacesEdgeOfHom (X := classifyingKan (alternatingGroup (Fin 5)))
        (Y := classifyingKan (alternatingGroup (Fin 5)))
        (ObjectProperty.homMk (nerveMap (SingleObj.mapHom _ _ (MonoidHom.id _))))) := by
    rw [← HomotopyCategory.homMk_id,
      ← spacesEdgeOfHom_spacesHom (Edge.id (spaces.ofKan (classifyingKan (alternatingGroup (Fin 5))))),
      spacesHom_id]
    congr 2
  rw [hsEq, hComp, hId] at hs
  have hH1 : NonabelianH1.mk (1 : alternatingGroup (Fin 5) →* alternatingGroup (Fin 5)) =
      NonabelianH1.mk (MonoidHom.id (alternatingGroup (Fin 5))) := by
    have := congrArg (classifyingSpaceHomEquivNonabelianH1 _ _) hs
    simpa only [classifyingSpaceHomEquivNonabelianH1_homMk] using this
  have hIdOne : MonoidHom.id (alternatingGroup (Fin 5)) = 1 :=
    (NonabelianH1.mk_eq_trivial_iff _).1 hH1.symm
  exact not_subsingleton_nonabelianH1_alternatingFive_self ⟨fun a b ↦ by
    obtain ⟨f, rfl⟩ := Quot.mk_surjective a
    obtain ⟨g, rfl⟩ := Quot.mk_surjective b
    have hf : f = 1 := by
      ext x
      have hx : x = 1 := DFunLike.congr_fun hIdOne x
      rw [hx, map_one]; rfl
    have hg : g = 1 := by
      ext x
      have hx : x = 1 := DFunLike.congr_fun hIdOne x
      rw [hx, map_one]; rfl
    rw [hf, hg]⟩

/-- **Failure of strong cohomological dimension `≤ 0` in the slice `∞`-topos `spaces_{/B A₅}`.** -/
theorem not_hasStrongCohomologicalDimLE_zero_slice_alternatingFive :
    ¬ LowDegreeNonabelianCohomologyDim.HasStrongCohomologicalDimLE
      (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
        (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5))))) 0 := by
  intro h
  exact not_nonempty_edge_overcategoryVertex_alternatingFiveBasepoint
    (h 0 (Nat.le_refl 0) _
      (isGerbe_zero_overcategoryVertex_classifyingSpaceBasepoint (alternatingGroup (Fin 5))))

/-- The canonical slice geometric morphism `π : spaces_{/B Γ} → spaces` (HTT Proposition 6.3.5.1),
whose inverse image `π^*` is right adjoint to the slice projection `π_!`. -/
def sliceGeometricMorphism (Γ : Type u) [Group Γ] :
    GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const (classifyingSpace Γ) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      spaces.{u} :=
  (isInfinityTopos_spaces.exists_geometricMorphism_slice (classifyingSpace Γ)).choose

/-- `π_! ⊣ π^*` for `sliceGeometricMorphism Γ`. -/
theorem isQuasicategoryLeftAdjoint_sliceGeometricMorphism (Γ : Type u) [Group Γ] :
    IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const (classifyingSpace Γ) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (sliceGeometricMorphism Γ).inverseImage :=
  (isInfinityTopos_spaces.exists_geometricMorphism_slice (classifyingSpace Γ)).choose_spec.1

/-- The constant degree-`1` Eilenberg–MacLane edge `π^*(Δ[0] ⟶ B G)` in the slice `∞`-topos
`spaces_{/B Γ}`. -/
def constClassifyingEMOneEdge (Γ G : Type u) [Group Γ] [Group G] :
    Edge ((sliceGeometricMorphism Γ).inverseImage.app (op ⦋0⦌)
        (spaces.ofKan (letI := LeanFormalizations.Quasicategories.kanComplex_standardPoint;
          KanCat.of (Δ[0] : SSet.{u}))))
      ((sliceGeometricMorphism Γ).inverseImage.app (op ⦋0⦌) (classifyingSpace G)) :=
  (classifyingSpaceBasepoint G).map (sliceGeometricMorphism Γ).inverseImage

/-- Pulling back `Δ[0] ⟶ B G` along `sliceGeometricMorphism Γ` produces a genuine degree-`1`
Eilenberg–MacLane object in the slice `∞`-topos `spaces_{/B Γ}`. -/
theorem isEilenbergMacLaneObject_one_constClassifyingEMOne (Γ G : Type u) [Group Γ] [Group G] :
    IsEilenbergMacLaneObject 1 (arrowVertexOfEdge (constClassifyingEMOneEdge Γ G)) :=
  ClassicalProperBaseChangeBridge.isEilenbergMacLaneObject_inverseImage
    (sliceGeometricMorphism Γ) 1 (isEilenbergMacLaneObject_one_classifyingSpaceBasepoint G)

/-- **Exact `∞`-topos computation of constant-coefficient `H¹(spaces_{/B Γ}; G)`.**
Via the adjunction `π_! ⊣ π^*` of HTT Proposition 6.3.5.1, global sections of the constant
degree-`1` Eilenberg–MacLane object `π^*(B G)` in `spaces_{/B Γ}` are canonically equivalent to
`NonabelianH1 Γ G`. -/
def sliceConstClassifyingHomEquivNonabelianH1 (Γ G : Type u) [Group Γ] [Group G] :
    (letI := quasicategory_simplicialOvercategory
        (SSet.const (classifyingSpace Γ) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u});
      HomotopyCategory.mk (overcategoryVertex (Edge.id (classifyingSpace Γ))) ⟶
        HomotopyCategory.mk
          ((sliceGeometricMorphism Γ).inverseImage.app (op ⦋0⦌) (classifyingSpace G))) ≃
      NonabelianH1 Γ G := by
  letI := quasicategory_simplicialOvercategory
    (SSet.const (classifyingSpace Γ) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let adj := (isQuasicategoryLeftAdjoint_sliceGeometricMorphism Γ).nonempty_adjunction.some
  let eProj : (mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const (classifyingSpace Γ) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))).obj
          (HomotopyCategory.mk (overcategoryVertex (Edge.id (classifyingSpace Γ)))) ≅
      HomotopyCategory.mk (classifyingSpace Γ) :=
    eqToIso (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id (classifyingSpace Γ))))
  exact (adj.homEquiv (HomotopyCategory.mk (overcategoryVertex (Edge.id (classifyingSpace Γ))))
      (HomotopyCategory.mk (classifyingSpace G))).symm.trans
    ((Iso.homCongr eProj (Iso.refl _)).trans (classifyingSpaceHomEquivNonabelianH1 Γ G))

/-- Mapping-space cohomology set form of `sliceConstClassifyingHomEquivNonabelianH1`:
`H¹(spaces_{/B Γ}; π^*(B G)) ≃ NonabelianH1 Γ G`. -/
def sliceConstClassifyingCohomologySetEquivNonabelianH1 (Γ G : Type u) [Group Γ] [Group G] :
    emCohomologySet (overcategoryVertex (Edge.id (classifyingSpace Γ)))
      (arrowVertexOfEdge (constClassifyingEMOneEdge Γ G)) ≃ NonabelianH1 Γ G := by
  letI := quasicategory_simplicialOvercategory
    (SSet.const (classifyingSpace Γ) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  refine (Equiv.cast (congrArg (cohomologySet _)
    (arrowVertexOfEdge_endpoint_one (constClassifyingEMOneEdge Γ G)))).trans ?_
  exact (cohomologySetEquivHom _ _).trans (sliceConstClassifyingHomEquivNonabelianH1 Γ G)

/-- **Slice `∞`-topos `spaces_{/B A₅}`: constant abelian `H¹` vanishes.** For every abelian group
`A`, the constant degree-`1` Eilenberg–MacLane object `constClassifyingEMOneEdge A₅ A` in
`spaces_{/B A₅}` has trivial cohomology (`Subsingleton`). -/
theorem subsingleton_slice_alternatingFive_constClassifyingEMOne_of_commGroup
    (A : Type 0) [CommGroup A] :
    Subsingleton
      (emCohomologySet (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
        (arrowVertexOfEdge (constClassifyingEMOneEdge (alternatingGroup (Fin 5)) A))) := by
  have := subsingleton_nonabelianH1_alternatingFive_of_commGroup A
  exact (sliceConstClassifyingCohomologySetEquivNonabelianH1
    (alternatingGroup (Fin 5)) A).subsingleton

/-- **Slice `∞`-topos `spaces_{/B A₅}`: constant nonabelian `H¹` is nontrivial.** In contrast to
every abelian group `A`, `constClassifyingEMOneEdge A₅ A₅` has nontrivial cohomology
(`¬ Subsingleton`). -/
theorem not_subsingleton_slice_alternatingFive_constClassifyingEMOne_self :
    ¬ Subsingleton
      (emCohomologySet (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
        (arrowVertexOfEdge (constClassifyingEMOneEdge (alternatingGroup (Fin 5))
          (alternatingGroup (Fin 5))))) := by
  intro hSub
  exact not_subsingleton_nonabelianH1_alternatingFive_self
    (sliceConstClassifyingCohomologySetEquivNonabelianH1 (alternatingGroup (Fin 5))
      (alternatingGroup (Fin 5))).symm.subsingleton

/-- **Direct refutation of `ToposCohomologyGroups.HasStrongCohomologicalDimLE` at `n = 0` in
`spaces_{/B A₅}`**, witnessed by the nonabelian constant `1`-EM object `π^*(B A₅)`. -/
theorem not_toposStrongCohomologicalDimLE_zero_slice_alternatingFive :
    ¬ ToposCohomologyGroups.HasStrongCohomologicalDimLE
      (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
        (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5)))))
      ((0 : ℕ) : WithBot ℕ) := by
  intro h
  exact not_subsingleton_slice_alternatingFive_constClassifyingEMOne_self
    (h 1 (WithBot.coe_lt_coe.2 (by decide : 0 < 1))
      (arrowVertexOfEdge (constClassifyingEMOneEdge (alternatingGroup (Fin 5))
        (alternatingGroup (Fin 5))))
      (isEilenbergMacLaneObject_one_constClassifyingEMOne _ _))

/-- **Direct refutation of `HasPointedEMVanishingLE` at `n = 0` in `spaces_{/B A₅}`**, witnessed
by the nonabelian constant `1`-EM object `π^*(B A₅)`. -/
theorem not_hasPointedEMVanishingLE_zero_slice_alternatingFive :
    ¬ LowDegreeNonabelianCohomologyDim.HasPointedEMVanishingLE
      (simplicialOvercategory (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
        (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (classifyingSpace (alternatingGroup (Fin 5))))) 0 := by
  let := quasicategory_simplicialOvercategory
    (SSet.const (classifyingSpace (alternatingGroup (Fin 5))) :
      (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  intro h
  exact not_toposStrongCohomologicalDimLE_zero_slice_alternatingFive
    ((hasPointedEMVanishingLE_iff_toposStrongCohomologicalDimLE
      (isFinal_overcategoryVertex_id (classifyingSpace (alternatingGroup (Fin 5)))) 0).1 h)

end ClassifyingSpaceSeparation

end

end HigherToposTheory.StrongCohomologicalDimBridge
