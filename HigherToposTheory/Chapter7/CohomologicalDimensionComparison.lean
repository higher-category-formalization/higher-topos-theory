module

public import HigherToposTheory.Chapter7.CohomologicalDimension
public import HigherToposTheory.Chapter7.HomotopyVsCohomologicalDim
public import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation

/-!
# Comparison of cohomological dimension predicates (HTT Corollary 7.2.2.30)

This module bridges the two mounted formulations of cohomological dimension `≤ n` in the Book:

- `HasCohomologicalDimensionLE C t n` (`HigherToposTheory.Chapter7.CohomologicalDimension`,
  HTT Definition 7.2.2.18): `Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk E)` for
  every degree `k > n` and every *abelian* Eilenberg–MacLane object `p : 1 ⟶ E`
  (`IsAbelianEilenbergMacLaneObject k p`).
- `HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE C t n`
  (`HigherToposTheory.Chapter7.HomotopyVsCohomologicalDim`): `π₀ (rightMappingSpace t E)` is
  nonempty and subsingleton for every degree `m > n` and *every* Eilenberg–MacLane object
  `p : 1 ⟶ E` (`IsEilenbergMacLaneObject m p`).

## Main results

1. **Predicate comparison (any quasicategory `C`, any vertex `t`)**:
   - `hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE` (and dot-notation
     alias `HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE.hasCohomologicalDimensionLE`):
     the unconditional one-way implication `HasEilenbergMacLaneCohomologicalDimLE C t n →
     HasCohomologicalDimensionLE C t n` for arbitrary `n : WithBot ℕ`.
   - `hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE` (and dot-notation
     alias `HasCohomologicalDimensionLE.hasEilenbergMacLaneCohomologicalDimLE`): full logical
     equivalence `HasCohomologicalDimensionLE C t n ↔ HasEilenbergMacLaneCohomologicalDimLE C t n`
     for every `n : ℕ` with `1 ≤ n` (without needing `IsFinal C t`, using
     `IsEilenbergMacLaneObject.nonempty_hom`).
   - `isFinal_of_isLoopObject` and `hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le`:
     in any quasicategory where every Eilenberg–MacLane object of degree `k ≥ 2` has final target,
     every abelian Eilenberg–MacLane object (in all degrees `k ≥ 0`) has final target, so
     `HasCohomologicalDimensionLE C t ⊥` (and hence `HasCohomologicalDimensionLE C t 0`) holds
     automatically. Together with `Examples/CohomologicalDimensionComparison.lean`, this witnesses
     strict separation from `HasEilenbergMacLaneCohomologicalDimLE` at both `n = 0` and `n = ⊥`.

2. **Direct canonical HTT Corollary 7.2.2.30 converse & equivalence wrappers**:
   - `IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_truncatedSections`
     and `IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_truncatedSections`:
     direct canonical `HasHomotopyDimensionLE X t n ↔ HasCohomologicalDimensionLE X t n` under
     `HasFiniteHomotopyDimension X t`, parameterized by the reverse implication of HTT Theorem
     7.2.2.29 (`HasCohomologicalDimensionLE X t n → HasTruncatedConnectiveGlobalSections X t n`).
   - `IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses`
     and
     `IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_gerbeObstructionClasses`:
     for `n : ℕ` with `2 ≤ n`, discharges the Theorem 7.2.2.29 input via
     `GerbesCohomologicalDimension` under `GerbeObstructionClasses X t`, yielding
     `HasHomotopyDimensionLE X t n ↔ HasCohomologicalDimensionLE X t n` directly for the canonical
     cohomological dimension predicate of HTT Definition 7.2.2.18 (April 9, 2017, printed p. 736 /
     PDF p. 754).

## Attribution

The API comparison strategy (`hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE`
at `1 ≤ n` via `hasCohomologicalDimensionLE_iff_of_one_le`,
`hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory`, and
`IsEilenbergMacLaneObject.nonempty_hom`; the one-way arbitrary-`WithBot ℕ` implication
`hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE` avoiding an invalid iff at
`n = 0` or `⊥`; and the direct canonical Corollary 7.2.2.30 converse wrapper through
`GerbesCohomologicalDimension` and `hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections`)
follows the post-mount receiver design posted by Keima Akasaka (`@Yonoha`) in Hub `#3922`
(https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3922#issuecomment-8029781710).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open HigherToposTheory.HomotopyVsCohomologicalDim (HasEilenbergMacLaneCohomologicalDimLE
  HasTruncatedConnectiveGlobalSections)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Predicate comparison between canonical and Eilenberg–MacLane cohomological dimension -/

/-- The older Eilenberg–MacLane cohomological dimension predicate implies the canonical abelian
cohomological dimension predicate at every bound `n : WithBot ℕ`, in any quasicategory `C` and for
any vertex `t` (no finality assumption on `t` is needed).

The converse fails in general at `n = 0` and `n = ⊥` (see
`Examples/CohomologicalDimensionComparison.lean`); for `1 ≤ n` it holds unconditionally
(`hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE`). -/
theorem hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE
    [C.Quasicategory] {t : C _⦋0⦌} {n : WithBot ℕ}
    (h : HasEilenbergMacLaneCohomologicalDimLE C t n) :
    HasCohomologicalDimensionLE C t n := by
  have hEM :=
    HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory.1 h
  exact hasCohomologicalDimensionLE_iff.2 fun k hk p hp ↦
    (hEM k hk p hp.isEilenbergMacLaneObject).2

/-- Dot-notation projection of
`hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE`. -/
theorem HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE.hasCohomologicalDimensionLE
    [C.Quasicategory] {t : C _⦋0⦌} {n : WithBot ℕ}
    (h : HasEilenbergMacLaneCohomologicalDimLE C t n) :
    HasCohomologicalDimensionLE C t n :=
  hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE h

/-- **Canonical-vs-EM cohomological dimension equivalence for `n ≥ 1`.** In any quasicategory `C`
and for any vertex `t : C _⦋0⦌`, if `1 ≤ n` then `HasCohomologicalDimensionLE C t n` is equivalent
to `HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE C t n`.

No finality assumption on `t` is needed: for `k > n ≥ 1` we have `k ≥ 2`, so every
Eilenberg–MacLane object of degree `k` is abelian (`hasCohomologicalDimensionLE_iff_of_one_le`),
and `IsEilenbergMacLaneObject.nonempty_hom` supplies the existence of a morphism `t ⟶ E` through
the base point. -/
theorem hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE
    [C.Quasicategory] {t : C _⦋0⦌} {n : ℕ} (hn : 1 ≤ n) :
    HasCohomologicalDimensionLE C t n ↔ HasEilenbergMacLaneCohomologicalDimLE C t n := by
  rw [hasCohomologicalDimensionLE_iff_of_one_le hn,
    HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory]
  refine forall_congr' fun k ↦ ⟨fun h hk p hp ↦ ?_, fun h hk p hp ↦ ?_⟩
  · exact ⟨hp.nonempty_hom t, h (WithBot.coe_lt_coe.1 hk) p hp⟩
  · exact (h (WithBot.coe_lt_coe.2 hk) p hp).2

/-- Dot-notation projection of
`hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE` for `1 ≤ n`. -/
theorem HasCohomologicalDimensionLE.hasEilenbergMacLaneCohomologicalDimLE
    [C.Quasicategory] {t : C _⦋0⦌} {n : ℕ} (hn : 1 ≤ n)
    (h : HasCohomologicalDimensionLE C t n) :
    HasEilenbergMacLaneCohomologicalDimLE C t n :=
  (hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE hn).1 h

/-! ### Loop-object finality criterion for low-degree separation -/

/-- A loop object of a pointed morphism `p : s ⟶ E` whose source and target are both final is
itself final. -/
theorem isFinal_of_isLoopObject [C.Quasicategory]
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {x : C _⦋0⦌}
    (h₀ : IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p))
    (h₁ : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p))
    (hl : IsLoopObject p x) :
    IsFinal C x := by
  obtain ⟨q, q', S, hS, hsq⟩ := isLoopObject_iff.1 hl
  have ht₀ : IsTruncatedObject (-2) ((arrowEndpoint C 0).app (op ⦋0⦌) p) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 h₀
  have ht₁ : IsTruncatedObject (-2) ((arrowEndpoint C 1).app (op ⦋0⦌) p) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 h₁
  have hp : IsTruncatedMorphism (-2) (evaluatedEdge p) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism ht₁ (evaluatedEdge p)).1 ht₀
  have hq : IsTruncatedMorphism (-2) q :=
    hS.isTruncatedMorphism_left hsq hp
  exact (isTruncatedObject_neg_two_iff_isFinal x).1
    ((isTruncatedObject_source_iff_isTruncatedMorphism ht₀ q).2 hq)

/-- If every Eilenberg–MacLane object of degree `k ≥ 2` in a quasicategory `C` has final target,
then every abelian Eilenberg–MacLane object (including degrees `0` and `1`) also has final target,
so `HasCohomologicalDimensionLE C t ⊥` (and hence `HasCohomologicalDimensionLE C t n` for every
`n : WithBot ℕ`) holds for every vertex `t`. -/
theorem hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le
    [C.Quasicategory] {t : C _⦋0⦌}
    (h₂ : ∀ k : ℕ, 2 ≤ k → ∀ p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      IsEilenbergMacLaneObject k p → IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p)) :
    HasCohomologicalDimensionLE C t ⊥ := by
  rw [hasCohomologicalDimensionLE_iff]
  intro k _ p hp
  have hfin : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p) := by
    match k with
    | 0 =>
      obtain ⟨-, p₁, p₂, hp₁, hp₂, hl₁, hl₂⟩ := isAbelianEilenbergMacLaneObject_zero_iff.1 hp
      have hE₂ : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p₂) := h₂ 2 le_rfl p₂ hp₂
      have hE₁ : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p₁) :=
        isFinal_of_isLoopObject (isEilenbergMacLaneObject_iff.1 hp₂).1 hE₂ hl₂
      exact isFinal_of_isLoopObject (isEilenbergMacLaneObject_iff.1 hp₁).1 hE₁ hl₁
    | 1 =>
      obtain ⟨-, p₂, hp₂, hl₂⟩ := isAbelianEilenbergMacLaneObject_one_iff.1 hp
      have hE₂ : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) p₂) := h₂ 2 le_rfl p₂ hp₂
      exact isFinal_of_isLoopObject (isEilenbergMacLaneObject_iff.1 hp₂).1 hE₂ hl₂
    | m + 2 =>
      exact h₂ (m + 2) (by omega) p hp.isEilenbergMacLaneObject
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory
  exact ⟨fun f g ↦ hT.hom_ext f g⟩

/-! ### Direct canonical HTT Corollary 7.2.2.30 converse & equivalence wrappers -/

section InfinityTopos

variable {X : SSet.{u + 1}} {t : X _⦋0⦌}

/-- **HTT Corollary 7.2.2.30 (converse, canonical form, parameterized by Theorem 7.2.2.29).** Let
`X` be an `∞`-topos of finite homotopy dimension with final object `t`. Given the reverse
implication of HTT Theorem 7.2.2.29 (`HasCohomologicalDimensionLE X t n →
HasTruncatedConnectiveGlobalSections X t n`), if `X` has canonical cohomological dimension `≤ n`,
then `X` has homotopy dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_truncatedSections
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : WithBot ℕ}
    (hFin : HasFiniteHomotopyDimension X t)
    (h72229 : HasCohomologicalDimensionLE X t n →
      HasTruncatedConnectiveGlobalSections X t n)
    (hCoh : HasCohomologicalDimensionLE X t n) :
    HasHomotopyDimensionLE X t n :=
  HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections
    hX ht (h72229 hCoh) hFin

/-- **HTT Corollary 7.2.2.30 (equivalence, canonical form, parameterized by Theorem 7.2.2.29).**
Let `X` be an `∞`-topos of finite homotopy dimension with final object `t`. Given the reverse
implication of HTT Theorem 7.2.2.29 for canonical cohomological dimension, `X` has homotopy
dimension `≤ n` if and only if `X` has canonical cohomological dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_truncatedSections
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : WithBot ℕ}
    (hFin : HasFiniteHomotopyDimension X t)
    (h72229 : HasCohomologicalDimensionLE X t n →
      HasTruncatedConnectiveGlobalSections X t n) :
    HasHomotopyDimensionLE X t n ↔ HasCohomologicalDimensionLE X t n :=
  ⟨hX.hasCohomologicalDimensionLE ht,
    hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_truncatedSections ht hFin h72229⟩

/-- **HTT Corollary 7.2.2.30 (converse, canonical form, assuming `GerbeObstructionClasses`).** Let
`X` be an `∞`-topos of finite homotopy dimension with final object `t`, and let `n ≥ 2`. Assuming
`GerbeObstructionClasses X t` (HTT Corollary 7.2.2.27 with Remark 7.2.2.28), if `X` has canonical
cohomological dimension `≤ n` (`HasCohomologicalDimensionLE X t n`, HTT Definition 7.2.2.18), then
`X` has homotopy dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t) (hG : GerbeObstructionClasses X t)
    (hCoh : HasCohomologicalDimensionLE X t n) :
    HasHomotopyDimensionLE X t n :=
  hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_truncatedSections ht hFin
    (hX.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE ht hn hG) hCoh

/-- **HTT Corollary 7.2.2.30 (equivalence for `n ≥ 2`, canonical form, assuming
`GerbeObstructionClasses`).** Let `X` be an `∞`-topos of finite homotopy dimension with final
object `t`, and let `n ≥ 2`. Assuming `GerbeObstructionClasses X t`, `X` has homotopy dimension
`≤ n` if and only if `X` has canonical cohomological dimension `≤ n` (`HasCohomologicalDimensionLE`,
HTT Definition 7.2.2.18). -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_gerbeObstructionClasses
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t) (hG : GerbeObstructionClasses X t) :
    HasHomotopyDimensionLE X t n ↔ HasCohomologicalDimensionLE X t n :=
  ⟨hX.hasCohomologicalDimensionLE ht,
    hX.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses
      ht hn hFin hG⟩

end InfinityTopos

end

end HigherToposTheory
