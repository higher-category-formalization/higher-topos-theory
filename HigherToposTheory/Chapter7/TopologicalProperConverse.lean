module

public import HigherToposTheory.Chapter7.TopologicalProperMaps
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Zorn

/-!
# Corrected point-set converse for proper topological maps (HTT Remark 7.3.1.17 / Hub #3240)

HTT Remark 7.3.1.17 (April 9, 2017 PDF p. 773, printed p. 755) asserts without separation or
sobriety hypotheses that if `p_* : Shv(X) → Shv(Y)` is a proper geometric morphism, then
`p : X → Y` is a proper (universally closed) map of topological spaces. Hub issue `#3240`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240>)
refutes the printed unconditional assertion (and `docs/ledger.csv` preserves row `7.3.1.17` as
`refuted`).

This module formalizes the **corrected point-set converse** and the **sharp boundary witnesses**
from Hub `#3240`:

1. **Point-set converse receiver** (`FilteredClosedImage`, `ClosedFrobenius`, `GenericClosed`,
   `exists_minimal_closed`, `irreducible_of_minimal_image_closure`, `closed_of_filtered_frobenius`,
   `compact_fiber_of_closed_filtered`, `closed_and_compact_fibers`): if `p : X → Y` is continuous
   from a quasi-sober space `X` (`GenericClosed X` / `QuasiSober X`) to a `T₀` space `Y` and
   satisfies the two closed-set laws `FilteredClosedImage p` and `ClosedFrobenius p`, then `p` is
   closed and has compact point fibers.
2. **Bridge to HTT Definition 7.3.1.14 / Remark 7.3.1.15** (`isProperMap_of_filtered_frobenius`,
   `isUniversallyClosed_of_filtered_frobenius`, `isUniversallyClosed_of_quasiSober`, and the
   exact characterizations `isProperMap_iff_filtered_frobenius` and
   `isUniversallyClosed_iff_filtered_frobenius`): combining the receiver with
   `HigherToposTheory.TopologicalProperMaps.isUniversallyClosed_iff_isClosedMap_and_compact_fibers`
   yields universal closedness (`IsUniversallyClosed`) and Mathlib properness (`IsProperMap`),
   and proves that both closed-set laws are also necessary for every proper map without separation
   or sobriety hypotheses.
3. **Open-lattice right adjoint reformulation** (`openRightAdjoint`,
   `subset_openRightAdjoint_iff`, `filteredClosedImage_iff_openRightAdjoint_sUnion`,
   `closedFrobenius_iff_openRightAdjoint_union`): translates `FilteredClosedImage` and
   `ClosedFrobenius` into preservation of nonempty directed open unions and the dual Frobenius
   identity `r(U ∪ p⁻¹ V) = r(U) ∪ V` for `r(U) = (closure (p '' Uᶜ))ᶜ`.
4. **Open-site bijection boundary** (`filteredClosedImage_of_bijective_opensComap`,
   `closedFrobenius_of_bijective_opensComap`, `isClosedMap_iff_surjective_of_bijective_opensComap`,
   `isUniversallyClosed_iff_surjective_of_bijective_opensComap`): any continuous map whose open
   preimage map `Opens.comap` is bijective automatically satisfies both closed-set laws, and is
   universally closed if and only if it is surjective.
5. **Sharpness counterexamples** (`IndiscreteTwo`, `indiscretePointMap`,
   `CofiniteNatSobrification`, `cofiniteSobrificationInclusion`): concrete witnesses showing that
   neither `T0Space Y` nor `GenericClosed X` can be omitted from the corrected converse, even when
   `Opens.comap` is bijective (hence both `FilteredClosedImage` and `ClosedFrobenius` hold). Moreover,
   `CofiniteNatSobrification` is sober (`QuasiSober` and `T0Space`) with a non-locally-closed
   generic point, demonstrating that the quasi-sober + `T₀` converse applies strictly beyond spaces
   whose points are locally closed.

## Scope Honesty

The printed unconditional statement of HTT Remark 7.3.1.17 remains **refuted**. This module proves
only the point-set converse from `FilteredClosedImage p` and `ClosedFrobenius p` (together with
its necessity, open-lattice reformulation, and sharp boundary counterexamples). Deriving
`FilteredClosedImage p` and `ClosedFrobenius p` from toposic properness of
`p_* : Shv(X) → Shv(Y)` (via Martini–Wolf internal compactness and closed-subspace proper base
change) remains a separate higher-to-topological receiver.

## Attribution

Adapted from `@Yonoha` (Keima Akasaka) on Hub issue `#3240`:
- Erratum and indiscrete/cofinite counterexamples:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240>
- `T₀` cofinite counterexample replay (`CofiniteNatSobrification`,
  `cofiniteSobrificationInclusion`):
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240#issuecomment-7940024046>
- Open-site bijection boundary criterion (`isClosedMap_iff_surjective_of_bijective_opensComap`,
  `isUniversallyClosed_iff_surjective_of_bijective_opensComap`):
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240#issuecomment-7945409154>
- Mathematical proof of the quasi-sober + `T₀` converse and open-lattice right-adjoint laws:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240#issuecomment-8028749686>
- Native Lean 4.36.0 point-set receiver (`FilteredClosedImage`, `ClosedFrobenius`, `GenericClosed`,
  `exists_minimal_closed`, `irreducible_of_minimal_image_closure`, `closed_of_filtered_frobenius`,
  `compact_fiber_of_closed_filtered`, `closed_and_compact_fibers`):
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3240#issuecomment-8028784364>
-/

public section

open Set Topology CategoryTheory
open HigherToposTheory.TopologicalProperMaps

universe u v

namespace HigherToposTheory.TopologicalProperConverse

section PointSetReceiver

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Point-set complement form of preservation of nonempty directed joins on opens
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
@[expose]
def FilteredClosedImage (p : X → Y) : Prop :=
  ∀ S : Set (Set X), S.Nonempty →
    (∀ A ∈ S, ∀ B ∈ S, ∃ D ∈ S, D ⊆ A ∧ D ⊆ B) →
    (∀ D ∈ S, IsClosed D) →
    ∀ y : Y, (∀ D ∈ S, y ∈ closure (p '' D)) →
      y ∈ closure (p '' ⋂₀ S)

/-- Point-set complement form of the dual Frobenius law on opens
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
@[expose]
def ClosedFrobenius (p : X → Y) : Prop :=
  ∀ D : Set X, IsClosed D → ∀ V : Set Y, IsOpen V →
    closure (p '' (D ∩ (p ⁻¹' V)ᶜ)) = closure (p '' D) ∩ Vᶜ

/-- Unbundled generic-point condition equivalent to Mathlib's `QuasiSober X`
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
@[expose]
def GenericClosed (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsIrreducible D → IsClosed D → ∃ x : X, closure ({x} : Set X) = D

/-- `GenericClosed X` is equivalent to Mathlib's `QuasiSober X`. -/
theorem genericClosed_iff_quasiSober : GenericClosed X ↔ QuasiSober X :=
  ⟨fun h ↦ ⟨fun hI hC ↦ h _ hI hC⟩, fun h _ hI hC ↦ h.sober hI hC⟩

/-- Every `QuasiSober` space satisfies `GenericClosed`. -/
theorem genericClosed_of_quasiSober [QuasiSober X] : GenericClosed X :=
  genericClosed_iff_quasiSober.2 ‹QuasiSober X›

/-- Minimal closed witness inside `C` whose image closure still contains `y`
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
theorem exists_minimal_closed {p : X → Y} (hFilt : FilteredClosedImage p)
    (C : Set X) (hc : IsClosed C) (y : Y) (hy : y ∈ closure (p '' C)) :
    ∃ D : Set X, IsClosed D ∧ D ⊆ C ∧ y ∈ closure (p '' D) ∧
      ∀ E : Set X, IsClosed E → E ⊆ D → y ∈ closure (p '' E) → D ⊆ E := by
  classical
  let S : Set (Set X) := {D | IsClosed D ∧ D ⊆ C ∧ y ∈ closure (p '' D)}
  obtain ⟨D, hD⟩ := zorn_superset S (fun T hTS hch ↦ by
    by_cases hT : T.Nonempty
    · let E := ⋂₀ T
      have hE : E ∈ S := by
        refine ⟨isClosed_sInter (fun A hA ↦ (hTS hA).1), ?_, ?_⟩
        · obtain ⟨A, hA⟩ := hT
          exact (sInter_subset_of_mem hA).trans (hTS hA).2.1
        · apply hFilt T hT
          · intro A hA B hB
            rcases hch.total hA hB with hab | hba
            · exact ⟨A, hA, Subset.rfl, hab⟩
            · exact ⟨B, hB, hba, Subset.rfl⟩
          · exact fun A hA ↦ (hTS hA).1
          · exact fun A hA ↦ (hTS hA).2.2
      exact ⟨E, hE, fun A hA ↦ sInter_subset_of_mem hA⟩
    · refine ⟨C, ⟨hc, Subset.rfl, hy⟩, fun A hA ↦ ?_⟩
      exact False.elim (hT ⟨A, hA⟩))
  refine ⟨D, hD.1.1, hD.1.2.1, hD.1.2.2, fun E hE he hey ↦ ?_⟩
  exact hD.2 ⟨hE, he.trans hD.1.2.1, hey⟩ he

/-- Any minimal closed subset whose image closure contains `y` is irreducible
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
theorem irreducible_of_minimal_image_closure {p : X → Y} {D : Set X} {y : Y}
    (hd : IsClosed D) (hy : y ∈ closure (p '' D))
    (hmin : ∀ E : Set X, IsClosed E → E ⊆ D → y ∈ closure (p '' E) → D ⊆ E) :
    IsIrreducible D := by
  classical
  refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, image_empty, closure_empty] at hy
    exact hy
  · intro A B ha hb hab
    have hsplit : D = (D ∩ A) ∪ (D ∩ B) := by
      ext x
      constructor
      · intro hx
        rcases hab hx with hxA | hxB
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr ⟨hx, hxB⟩
      · rintro (hx | hx) <;> exact hx.1
    have hy₂ : y ∈ closure (p '' (D ∩ A)) ∪ closure (p '' (D ∩ B)) := by
      rw [← closure_union, ← image_union, ← hsplit]
      exact hy
    rcases hy₂ with hyA | hyB
    · exact Or.inl ((hmin _ (hd.inter ha) inter_subset_left hyA).trans inter_subset_right)
    · exact Or.inr ((hmin _ (hd.inter hb) inter_subset_left hyB).trans inter_subset_right)

/-- **HTT Remark 7.3.1.17 (corrected closed-map step, Hub #3240).**
No locally-closed-point hypothesis on `Y` is needed: `GenericClosed X`, `T0Space Y`,
`FilteredClosedImage p`, and `ClosedFrobenius p` force `p` to be a closed map
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
theorem closed_of_filtered_frobenius [T0Space Y] {p : X → Y} (hp : Continuous p)
    (hGen : GenericClosed X) (hFilt : FilteredClosedImage p)
    (hFrob : ClosedFrobenius p) : IsClosedMap p := by
  classical
  intro C hc
  apply closure_subset_iff_isClosed.mp
  intro y hy
  obtain ⟨D, hd, hDC, hyD, hmin⟩ := exists_minimal_closed hFilt C hc y hy
  obtain ⟨x, hx⟩ := hGen D (irreducible_of_minimal_image_closure hd hyD hmin) hd
  have hxD : x ∈ D := hx ▸ subset_closure (mem_singleton x)
  have hyx : y ∈ closure ({p x} : Set Y) := by
    rw [← hx, closure_image_closure hp, image_singleton] at hyD
    exact hyD
  have hxY : y ⤳ p x := specializes_iff_forall_open.mpr (fun V hv hxV ↦ by
    by_contra hyV
    have hkeep : y ∈ closure (p '' (D ∩ (p ⁻¹' V)ᶜ)) := by
      rw [hFrob D hd V hv]
      exact ⟨by rw [← hx, closure_image_closure hp, image_singleton]; exact hyx, hyV⟩
    have hsub := hmin _ (hd.inter (hv.preimage hp).isClosed_compl) inter_subset_left hkeep
    exact (hsub hxD).2 hxV)
  have hxy : p x ⤳ y := specializes_iff_mem_closure.mpr hyx
  have heq : p x = y := (hxy.antisymm hxY).eq
  exact ⟨x, hDC hxD, heq⟩

/-- **HTT Remark 7.3.1.17 (corrected compact-fiber step, Hub #3240).**
Closedness together with `FilteredClosedImage p` forces every literal point fiber of `p`
to be compact (adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
theorem compact_fiber_of_closed_filtered {p : X → Y} (hc : IsClosedMap p)
    (hFilt : FilteredClosedImage p) (y : Y) :
    IsCompact (p ⁻¹' ({y} : Set Y)) := by
  classical
  apply isCompact_of_finite_subfamily_closed
  intro ι t ht hdisj
  by_contra hn
  let F : Finset ι → Set X := fun J ↦ ⋂ i ∈ J, t i
  let S := range F
  have hS : S.Nonempty := ⟨F ∅, ⟨∅, rfl⟩⟩
  have hdir : ∀ A ∈ S, ∀ B ∈ S, ∃ D ∈ S, D ⊆ A ∧ D ⊆ B := by
    rintro A ⟨J, rfl⟩ B ⟨K, rfl⟩
    refine ⟨F (J ∪ K), ⟨J ∪ K, rfl⟩, ?_, ?_⟩
    · intro x hx
      rw [show x ∈ F (J ∪ K) ↔ ∀ i ∈ J ∪ K, x ∈ t i from by simp [F]] at hx
      exact by simp [F]; exact fun i hi ↦ hx i (Finset.mem_union_left _ hi)
    · intro x hx
      rw [show x ∈ F (J ∪ K) ↔ ∀ i ∈ J ∪ K, x ∈ t i from by simp [F]] at hx
      exact by simp [F]; exact fun i hi ↦ hx i (Finset.mem_union_right _ hi)
  have hcls : ∀ D ∈ S, IsClosed D := by
    rintro D ⟨J, rfl⟩
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ht i
  have hmem : ∀ D ∈ S, y ∈ closure (p '' D) := by
    rintro D ⟨J, rfl⟩
    have hnd : ¬ Disjoint (p ⁻¹' ({y} : Set Y)) (F J) := fun h ↦ hn ⟨J, h⟩
    obtain ⟨x, hx, hxJ⟩ := Set.not_disjoint_iff.mp hnd
    exact subset_closure ⟨x, hxJ, by simpa using hx⟩
  have hy := hFilt S hS hdir hcls y hmem
  rw [(hc _ (isClosed_sInter hcls)).closure_eq] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hxAll : x ∈ ⋂ i, t i := by
    apply mem_iInter.mpr
    intro i
    have hxF : x ∈ F {i} := mem_sInter.mp hx _ ⟨{i}, rfl⟩
    simpa [F] using hxF
  exact (Set.disjoint_left.mp hdisj (by simpa using hxy)) hxAll

/-- **HTT Remark 7.3.1.17 (corrected point-set receiver, Hub #3240).**
Under `GenericClosed X`, `T0Space Y`, `FilteredClosedImage p`, and `ClosedFrobenius p`,
a continuous map `p : X → Y` is closed and has compact point fibers
(adapted from `@Yonoha`, Hub `#3240#issuecomment-8028784364`). -/
theorem closed_and_compact_fibers [T0Space Y] {p : X → Y} (hp : Continuous p)
    (hGen : GenericClosed X) (hFilt : FilteredClosedImage p) (hFrob : ClosedFrobenius p) :
    IsClosedMap p ∧ ∀ y : Y, IsCompact (p ⁻¹' ({y} : Set Y)) := by
  have hc := closed_of_filtered_frobenius hp hGen hFilt hFrob
  exact ⟨hc, compact_fiber_of_closed_filtered hc hFilt⟩

/-- **HTT Remark 7.3.1.17 (corrected Mathlib proper-map converse, Hub #3240).**
Every continuous map from a `GenericClosed` space to a `T₀` space satisfying
`FilteredClosedImage` and `ClosedFrobenius` is proper in Mathlib's sense (`IsProperMap`). -/
theorem isProperMap_of_filtered_frobenius [T0Space Y] {p : X → Y} (hp : Continuous p)
    (hGen : GenericClosed X) (hFilt : FilteredClosedImage p) (hFrob : ClosedFrobenius p) :
    IsProperMap p := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  have ⟨hc, hcomp⟩ := closed_and_compact_fibers hp hGen hFilt hFrob
  exact ⟨hp, hc, hcomp⟩

/-- Typeclass variant of `isProperMap_of_filtered_frobenius` using Mathlib's `QuasiSober X`. -/
theorem isProperMap_of_quasiSober [QuasiSober X] [T0Space Y] {p : X → Y} (hp : Continuous p)
    (hFilt : FilteredClosedImage p) (hFrob : ClosedFrobenius p) :
    IsProperMap p :=
  isProperMap_of_filtered_frobenius hp genericClosed_of_quasiSober hFilt hFrob

/-- Forward direction for `ClosedFrobenius`: every continuous closed map satisfies the dual
closed Frobenius law without any separation or sobriety assumptions. -/
theorem closedFrobenius_of_isClosedMap {p : X → Y} (hp : Continuous p) (hc : IsClosedMap p) :
    ClosedFrobenius p := by
  intro D hD V hV
  have hDV : IsClosed (D ∩ (p ⁻¹' V)ᶜ) := hD.inter (hV.preimage hp).isClosed_compl
  rw [(hc _ hDV).closure_eq, (hc _ hD).closure_eq]
  ext y
  constructor
  · rintro ⟨x, ⟨hxD, hxV⟩, rfl⟩
    exact ⟨⟨x, hxD, rfl⟩, hxV⟩
  · rintro ⟨⟨x, hxD, rfl⟩, hyV⟩
    exact ⟨x, ⟨hxD, hyV⟩, rfl⟩

/-- Forward direction for `FilteredClosedImage`: every closed map with compact point fibers
satisfies `FilteredClosedImage` without any separation or sobriety assumptions. -/
theorem filteredClosedImage_of_isClosedMap_compact_fibers {p : X → Y} (hc : IsClosedMap p)
    (hcomp : ∀ y : Y, IsCompact (p ⁻¹' ({y} : Set Y))) :
    FilteredClosedImage p := by
  intro S hS hdir hcls y hmem
  have hClosed : ∀ D ∈ S, IsClosed D := hcls
  have hNonemptyInter : (p ⁻¹' ({y} : Set Y) ∩ ⋂₀ S).Nonempty := by
    by_contra hEmpty
    have hDisj : Disjoint (p ⁻¹' ({y} : Set Y)) (⋂ D : S, (D : Set X)) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      have hEq : (⋂ D : S, (D : Set X)) = ⋂₀ S := by
        ext x
        simp
      rw [hEq]
      exact Set.not_nonempty_iff_eq_empty.mp hEmpty
    obtain ⟨t, ht⟩ := (hcomp y).elim_finite_subfamily_closed (fun D : S ↦ (D : Set X))
      (fun D ↦ hClosed D.1 D.2) hDisj
    have hLower : ∀ t' : Finset S, ∃ E ∈ S, ∀ D ∈ t', E ⊆ (D : Set X) := by
      classical
      intro t'
      induction t' using Finset.induction_on with
      | empty =>
          obtain ⟨D₀, hD₀⟩ := hS
          exact ⟨D₀, hD₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert A t' _ ih =>
          obtain ⟨E, hES, hEt'⟩ := ih
          obtain ⟨E', hE'S, hE'A, hE'E⟩ := hdir A.1 A.2 E hES
          refine ⟨E', hE'S, fun D hD ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hDt'
          · exact hE'A
          · exact hE'E.trans (hEt' D hDt')
    obtain ⟨E, hES, hEsub⟩ := hLower t
    have hyE : y ∈ p '' E := by
      have hyCl := hmem E hES
      rwa [(hc E (hClosed E hES)).closure_eq] at hyCl
    obtain ⟨x, hxE, hxy⟩ := hyE
    have hxFib : x ∈ p ⁻¹' ({y} : Set Y) := by simpa using hxy
    have hxInter : x ∈ ⋂ D ∈ t, (D : Set X) := by
      refine mem_iInter₂.mpr fun D hD ↦ hEsub D hD hxE
    exact Set.disjoint_left.mp ht hxFib hxInter
  obtain ⟨x, hxFib, hxS⟩ := hNonemptyInter
  exact subset_closure ⟨x, hxS, by simpa using hxFib⟩

/-- Every Mathlib proper map satisfies `FilteredClosedImage`. -/
theorem filteredClosedImage_of_isProperMap {p : X → Y} (hp : IsProperMap p) :
    FilteredClosedImage p :=
  filteredClosedImage_of_isClosedMap_compact_fibers hp.isClosedMap
    (fun _ ↦ hp.isCompact_preimage isCompact_singleton)

/-- Every Mathlib proper map satisfies `ClosedFrobenius`. -/
theorem closedFrobenius_of_isProperMap {p : X → Y} (hp : IsProperMap p) :
    ClosedFrobenius p :=
  closedFrobenius_of_isClosedMap hp.continuous hp.isClosedMap

/-- **HTT Remark 7.3.1.17 (exact point-set characterization for quasi-sober source and T₀ target,
Hub #3240).** For a continuous map `p : X → Y` from a quasi-sober space to a `T₀` space,
`IsProperMap p` holds if and only if `FilteredClosedImage p` and `ClosedFrobenius p` hold. -/
theorem isProperMap_iff_filtered_frobenius [QuasiSober X] [T0Space Y] {p : X → Y}
    (hp : Continuous p) :
    IsProperMap p ↔ FilteredClosedImage p ∧ ClosedFrobenius p :=
  ⟨fun h ↦ ⟨filteredClosedImage_of_isProperMap h, closedFrobenius_of_isProperMap h⟩,
    fun ⟨hFilt, hFrob⟩ ↦ isProperMap_of_quasiSober hp hFilt hFrob⟩

end PointSetReceiver

section TopCatBridge

variable {X Y : TopCat.{u}}

/-- **HTT Remark 7.3.1.17 (corrected universal-closedness converse, Hub #3240).**
Bridges `@Yonoha`'s point-set receiver (`#3240#issuecomment-8028784364`) to HTT Definition 7.3.1.14
via `TopologicalProperMaps.isUniversallyClosed_iff_isClosedMap_and_compact_fibers`. -/
theorem isUniversallyClosed_of_filtered_frobenius [T0Space Y] (p : X ⟶ Y)
    (hGen : GenericClosed X) (hFilt : FilteredClosedImage p) (hFrob : ClosedFrobenius p) :
    IsUniversallyClosed p :=
  (isUniversallyClosed_iff_isClosedMap_and_compact_fibers p).2
    (closed_and_compact_fibers p.hom.continuous hGen hFilt hFrob)

/-- Typeclass variant of `isUniversallyClosed_of_filtered_frobenius` using `QuasiSober X`. -/
theorem isUniversallyClosed_of_quasiSober [QuasiSober X] [T0Space Y] (p : X ⟶ Y)
    (hFilt : FilteredClosedImage p) (hFrob : ClosedFrobenius p) :
    IsUniversallyClosed p :=
  isUniversallyClosed_of_filtered_frobenius p genericClosed_of_quasiSober hFilt hFrob

/-- Every universally closed morphism in `TopCat` satisfies `FilteredClosedImage` and
`ClosedFrobenius` without separation or sobriety hypotheses. -/
theorem filtered_frobenius_of_isUniversallyClosed (p : X ⟶ Y) (hp : IsUniversallyClosed p) :
    FilteredClosedImage p ∧ ClosedFrobenius p := by
  have hProper : IsProperMap p := (isUniversallyClosed_iff_isProperMap p).1 hp
  exact ⟨filteredClosedImage_of_isProperMap hProper, closedFrobenius_of_isProperMap hProper⟩

/-- **HTT Remark 7.3.1.17 (exact characterization of universal closedness for quasi-sober source
and T₀ target, Hub #3240).** -/
theorem isUniversallyClosed_iff_filtered_frobenius [QuasiSober X] [T0Space Y] (p : X ⟶ Y) :
    IsUniversallyClosed p ↔ FilteredClosedImage p ∧ ClosedFrobenius p :=
  ⟨filtered_frobenius_of_isUniversallyClosed p,
    fun ⟨hFilt, hFrob⟩ ↦ isUniversallyClosed_of_quasiSober p hFilt hFrob⟩

end TopCatBridge

section OpenRightAdjoint

variable {X : Type u} {Y : Type v} [TopologicalSpace Y]

/-- The open-lattice right adjoint `r(U) = Y \ closure (p '' Uᶜ)` to inverse image on opens
(cf. Hub `#3240#issuecomment-8028749686`). -/
@[expose]
def openRightAdjoint (p : X → Y) (U : Set X) : Set Y :=
  (closure (p '' Uᶜ))ᶜ

/-- `openRightAdjoint p U` is always open in `Y`. -/
theorem isOpen_openRightAdjoint (p : X → Y) (U : Set X) : IsOpen (openRightAdjoint p U) :=
  isClosed_closure.isOpen_compl

/-- Adjunction characterization: for any open `V ⊆ Y`, `V ⊆ r(U) ↔ p⁻¹(V) ⊆ U`. -/
theorem subset_openRightAdjoint_iff (p : X → Y) (U : Set X) {V : Set Y} (hV : IsOpen V) :
    V ⊆ openRightAdjoint p U ↔ p ⁻¹' V ⊆ U := by
  rw [openRightAdjoint, subset_compl_iff_disjoint_right]
  constructor
  · intro h x hxV
    by_contra hxU
    exact Set.disjoint_left.mp h hxV (subset_closure ⟨x, hxU, rfl⟩)
  · intro h
    rw [Set.disjoint_left]
    intro y hyV hyCl
    obtain ⟨_, hyV', ⟨x, hxU, rfl⟩⟩ := mem_closure_iff.1 hyCl V hV hyV
    exact hxU (h hyV')

/-- `openRightAdjoint p` is monotone on subsets of `X`. -/
theorem monotone_openRightAdjoint (p : X → Y) : Monotone (openRightAdjoint p) := by
  intro U₁ U₂ hU
  exact compl_subset_compl.mpr (closure_mono (image_mono (compl_subset_compl.mpr hU)))

variable [TopologicalSpace X]

/-- `FilteredClosedImage p` is equivalent to `openRightAdjoint p` preserving nonempty
upward-directed unions of open sets (Hub `#3240#issuecomment-8028749686`). -/
theorem filteredClosedImage_iff_openRightAdjoint_sUnion (p : X → Y) :
    FilteredClosedImage p ↔
      ∀ 𝒰 : Set (Set X), 𝒰.Nonempty →
        (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, U ⊆ W ∧ V ⊆ W) →
        (∀ U ∈ 𝒰, IsOpen U) →
        openRightAdjoint p (⋃₀ 𝒰) = ⋃ U ∈ 𝒰, openRightAdjoint p U := by
  constructor
  · intro hFilt 𝒰 h𝒰 hdir hopen
    apply Subset.antisymm
    · intro y hy
      by_contra hnot
      have hmem : ∀ D ∈ compl '' 𝒰, y ∈ closure (p '' D) := by
        rintro D ⟨U, hU, rfl⟩
        by_contra hnotcl
        exact hnot (mem_biUnion hU hnotcl)
      have hS : (compl '' 𝒰).Nonempty := h𝒰.image compl
      have hSdir : ∀ A ∈ compl '' 𝒰, ∀ B ∈ compl '' 𝒰,
          ∃ D ∈ compl '' 𝒰, D ⊆ A ∧ D ⊆ B := by
        rintro A ⟨U, hU, rfl⟩ B ⟨V, hV, rfl⟩
        obtain ⟨W, hW, hUW, hVW⟩ := hdir U hU V hV
        exact ⟨Wᶜ, ⟨W, hW, rfl⟩, compl_subset_compl.mpr hUW, compl_subset_compl.mpr hVW⟩
      have hScls : ∀ D ∈ compl '' 𝒰, IsClosed D := by
        rintro D ⟨U, hU, rfl⟩
        exact (hopen U hU).isClosed_compl
      have hyInter := hFilt (compl '' 𝒰) hS hSdir hScls y hmem
      have hComplEq : (⋃₀ 𝒰)ᶜ = ⋂₀ (compl '' 𝒰) := by
        ext x
        simp
      rw [← hComplEq] at hyInter
      exact hy hyInter
    · exact iUnion₂_subset fun U hU ↦ monotone_openRightAdjoint p (subset_sUnion_of_mem hU)
  · intro hOpen S hS hdir hcls y hmem
    by_contra hy
    let 𝒰 : Set (Set X) := compl '' S
    have h𝒰 : 𝒰.Nonempty := hS.image compl
    have h𝒰dir : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, U ⊆ W ∧ V ⊆ W := by
      rintro U ⟨A, hA, rfl⟩ V ⟨B, hB, rfl⟩
      obtain ⟨D, hD, hDA, hDB⟩ := hdir A hA B hB
      exact ⟨Dᶜ, ⟨D, hD, rfl⟩, compl_subset_compl.mpr hDA, compl_subset_compl.mpr hDB⟩
    have h𝒰open : ∀ U ∈ 𝒰, IsOpen U := by
      rintro U ⟨D, hD, rfl⟩
      exact (hcls D hD).isOpen_compl
    have hUnionEq : (⋃₀ 𝒰)ᶜ = ⋂₀ S := by
      ext x
      simp [𝒰]
    have hyUnion : y ∈ openRightAdjoint p (⋃₀ 𝒰) := by
      simpa [openRightAdjoint, hUnionEq] using hy
    rw [hOpen 𝒰 h𝒰 h𝒰dir h𝒰open] at hyUnion
    rcases mem_iUnion₂.mp hyUnion with ⟨U, ⟨D, hD, rfl⟩, hyU⟩
    have : y ∉ closure (p '' D) := by simpa [openRightAdjoint] using hyU
    exact this (hmem D hD)

/-- `ClosedFrobenius p` is equivalent to the dual Frobenius identity
`r(U ∪ p⁻¹ V) = r(U) ∪ V` for all opens `U ⊆ X` and `V ⊆ Y`
(Hub `#3240#issuecomment-8028749686`). -/
theorem closedFrobenius_iff_openRightAdjoint_union (p : X → Y) :
    ClosedFrobenius p ↔
      ∀ U : Set X, IsOpen U → ∀ V : Set Y, IsOpen V →
        openRightAdjoint p (U ∪ p ⁻¹' V) = openRightAdjoint p U ∪ V := by
  constructor
  · intro hFrob U hU V hV
    rw [openRightAdjoint, openRightAdjoint, compl_union,
      hFrob Uᶜ hU.isClosed_compl V hV, compl_inter, compl_compl]
  · intro hOpen D hD V hV
    have h := hOpen Dᶜ hD.isOpen_compl V hV
    have h' := congrArg compl h
    simpa [openRightAdjoint, compl_union, compl_inter, compl_compl] using h'

end OpenRightAdjoint

section OpenSiteBijectionBoundary

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- When `Opens.comap ⟨p, hp⟩` is bijective, `openRightAdjoint p` is its left inverse on opens. -/
theorem openRightAdjoint_preimage_eq_of_bijective_opensComap {p : X → Y} (hp : Continuous p)
    (hBij : Function.Bijective (TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y))))
    {W : Set Y} (hW : IsOpen W) :
    openRightAdjoint p (p ⁻¹' W) = W := by
  apply Subset.antisymm
  · let rW : TopologicalSpace.Opens Y := ⟨openRightAdjoint p (p ⁻¹' W), isOpen_openRightAdjoint p _⟩
    let W' : TopologicalSpace.Opens Y := ⟨W, hW⟩
    have hSub : p ⁻¹' (rW : Set Y) ⊆ p ⁻¹' (W' : Set Y) :=
      (subset_openRightAdjoint_iff p (p ⁻¹' W) rW.isOpen).1 Subset.rfl
    have hUnion :
        TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)) (rW ⊔ W') =
          TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)) W' := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hSub hx
        · exact hx
      · intro hx
        exact Or.inr hx
    have hEq : rW ⊔ W' = W' := hBij.1 hUnion
    have hle : rW ≤ W' := sup_eq_right.mp hEq
    exact hle
  · exact (subset_openRightAdjoint_iff p (p ⁻¹' W) hW).2 Subset.rfl

/-- Every continuous map with bijective `Opens.comap` satisfies `FilteredClosedImage`. -/
theorem filteredClosedImage_of_bijective_opensComap {p : X → Y} (hp : Continuous p)
    (hBij : Function.Bijective (TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)))) :
    FilteredClosedImage p := by
  rw [filteredClosedImage_iff_openRightAdjoint_sUnion]
  intro 𝒰 _ _ hopen
  apply Subset.antisymm
  · let pre : ∀ U ∈ 𝒰, { W : TopologicalSpace.Opens Y // p ⁻¹' (W : Set Y) = U } := fun U hU ↦
      let h := hBij.2 ⟨U, hopen U hU⟩
      ⟨Classical.choose h, congrArg SetLike.coe (Classical.choose_spec h)⟩
    let WUnion : Set Y := ⋃ U, ⋃ hU : U ∈ 𝒰, ((pre U hU).1 : Set Y)
    have hWOpen : IsOpen WUnion :=
      isOpen_iUnion fun U ↦ isOpen_iUnion fun hU ↦ (pre U hU).1.isOpen
    have hPreUnion : p ⁻¹' WUnion = ⋃₀ 𝒰 := by
      ext x
      constructor
      · intro hx
        rcases mem_iUnion.mp hx with ⟨U, hx⟩
        rcases mem_iUnion.mp hx with ⟨hU, hxW⟩
        refine ⟨U, hU, ?_⟩
        rw [← (pre U hU).2]
        exact hxW
      · rintro ⟨U, hU, hxU⟩
        refine mem_iUnion.mpr ⟨U, mem_iUnion.mpr ⟨hU, ?_⟩⟩
        rw [← (pre U hU).2] at hxU
        exact hxU
    rw [← hPreUnion, openRightAdjoint_preimage_eq_of_bijective_opensComap hp hBij hWOpen]
    intro y hy
    rcases mem_iUnion.mp hy with ⟨U, hy⟩
    rcases mem_iUnion.mp hy with ⟨hU, hyW⟩
    refine mem_biUnion hU ?_
    rw [← (pre U hU).2, openRightAdjoint_preimage_eq_of_bijective_opensComap hp hBij (pre U hU).1.isOpen]
    exact hyW
  · exact iUnion₂_subset fun U hU ↦ monotone_openRightAdjoint p (subset_sUnion_of_mem hU)

/-- Every continuous map with bijective `Opens.comap` satisfies `ClosedFrobenius`. -/
theorem closedFrobenius_of_bijective_opensComap {p : X → Y} (hp : Continuous p)
    (hBij : Function.Bijective (TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)))) :
    ClosedFrobenius p := by
  rw [closedFrobenius_iff_openRightAdjoint_union]
  intro U hU V hV
  obtain ⟨W, hW⟩ := hBij.2 ⟨U, hU⟩
  have hWU : p ⁻¹' (W : Set Y) = U := congrArg SetLike.coe hW
  rw [← hWU, ← preimage_union,
    openRightAdjoint_preimage_eq_of_bijective_opensComap hp hBij (W.isOpen.union hV),
    openRightAdjoint_preimage_eq_of_bijective_opensComap hp hBij W.isOpen]

/-- **Open-site bijection boundary criterion** (adapted from `@Yonoha`,
Hub `#3240#issuecomment-7945409154`): when `Opens.comap ⟨p, hp⟩` is bijective, `p` is closed if
and only if `p` is surjective, with no separation assumptions on `X` or `Y`. -/
theorem isClosedMap_iff_surjective_of_bijective_opensComap {p : X → Y} (hp : Continuous p)
    (hBij : Function.Bijective (TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)))) :
    IsClosedMap p ↔ Function.Surjective p := by
  constructor
  · intro hc y
    have hClosed : IsClosed (p '' univ) := hc univ isClosed_univ
    let V : TopologicalSpace.Opens Y := ⟨(p '' univ)ᶜ, hClosed.isOpen_compl⟩
    have hPre : TopologicalSpace.Opens.comap (⟨p, hp⟩ : C(X, Y)) V = ⊥ := by
      ext x
      simp [V]
    have hBot : V = ⊥ := hBij.1 (by simpa using hPre)
    have hyNot : y ∉ (V : Set Y) := by
      rw [hBot]
      exact notMem_empty y
    have hyImg : y ∈ p '' univ := by
      by_contra hnot
      exact hyNot hnot
    rcases hyImg with ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · intro hSurj C hC
    obtain ⟨W, hW⟩ := hBij.2 ⟨Cᶜ, hC.isOpen_compl⟩
    have hWC : p ⁻¹' (W : Set Y)ᶜ = C := by
      have hWU : p ⁻¹' (W : Set Y) = Cᶜ := congrArg SetLike.coe hW
      rw [preimage_compl, hWU, compl_compl]
    have hImg : p '' C = (W : Set Y)ᶜ := by
      rw [← hWC, image_preimage_eq _ hSurj]
    rw [hImg]
    exact W.isOpen.isClosed_compl

/-- When `Opens.comap p.hom` is bijective for `p : X ⟶ Y` in `TopCat`, universal closedness
is equivalent to surjectivity (Hub `#3240#issuecomment-7945409154`). -/
theorem isUniversallyClosed_iff_surjective_of_bijective_opensComap {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hBij : Function.Bijective (TopologicalSpace.Opens.comap p.hom)) :
    IsUniversallyClosed p ↔ Function.Surjective p := by
  rw [isUniversallyClosed_iff_isClosedMap_and_compact_fibers]
  constructor
  · intro h
    exact (isClosedMap_iff_surjective_of_bijective_opensComap p.hom.continuous hBij).1 h.1
  · intro hSurj
    have hc : IsClosedMap p :=
      (isClosedMap_iff_surjective_of_bijective_opensComap p.hom.continuous hBij).2 hSurj
    have hFilt : FilteredClosedImage p :=
      filteredClosedImage_of_bijective_opensComap p.hom.continuous hBij
    exact ⟨hc, compact_fiber_of_closed_filtered hc hFilt⟩

end OpenSiteBijectionBoundary

section SharpnessCounterexamples

/-! ### 1. Indiscrete two-point counterexample (shows `T0Space Y` cannot be dropped) -/

/-- Two-point space with the indiscrete topology (`⊥` and `⊤` are the only opens),
modeling the first counterexample in Hub `#3240`. -/
structure IndiscreteTwo : Type u where
  /-- Underlying Boolean point. -/
  val : Bool
  deriving DecidableEq

/-- Indiscrete topology on `IndiscreteTwo`. -/
instance : TopologicalSpace IndiscreteTwo.{u} := ⊤

/-- Every open set of `IndiscreteTwo` is either empty or `univ`. -/
theorem indiscreteTwo_isOpen_iff (U : Set IndiscreteTwo.{u}) :
    IsOpen U ↔ U = ∅ ∨ U = univ := by
  have : IndiscreteTopology IndiscreteTwo.{u} := ⟨rfl⟩
  exact IndiscreteTopology.isOpen_iff U

/-- The point inclusion `PUnit → IndiscreteTwo` selecting `false`. -/
@[expose]
def indiscretePointMap : C(PUnit.{u + 1}, IndiscreteTwo.{u}) :=
  ⟨fun _ ↦ ⟨false⟩, continuous_const⟩

/-- `PUnit` satisfies `GenericClosed` (every nonempty closed subset is `closure {PUnit.unit}`). -/
theorem genericClosed_punit : GenericClosed PUnit.{u + 1} := by
  intro D hD _
  refine ⟨PUnit.unit, ?_⟩
  ext x
  obtain ⟨y, hy⟩ := hD.nonempty
  have hxy : x = y := Subsingleton.elim x y
  simp [hxy, hy]

/-- `IndiscreteTwo` is not `T₀`. -/
theorem not_t0Space_indiscreteTwo : ¬ T0Space IndiscreteTwo.{u} := by
  intro hT0
  have hInsep : Inseparable (⟨false⟩ : IndiscreteTwo.{u}) ⟨true⟩ := by
    have : IndiscreteTopology IndiscreteTwo.{u} := ⟨rfl⟩
    exact Inseparable.all _ _
  have hEq : (⟨false⟩ : IndiscreteTwo.{u}) = ⟨true⟩ := hInsep.eq
  exact Bool.false_ne_true (congrArg IndiscreteTwo.val hEq)

/-- `Opens.comap indiscretePointMap` is bijective (open-site isomorphism). -/
theorem bijective_opensComap_indiscretePointMap :
    Function.Bijective (TopologicalSpace.Opens.comap indiscretePointMap.{u}) := by
  constructor
  · intro U V hUV
    rcases (indiscreteTwo_isOpen_iff (U : Set IndiscreteTwo.{u})).1 U.isOpen with hU | hU <;>
      rcases (indiscreteTwo_isOpen_iff (V : Set IndiscreteTwo.{u})).1 V.isOpen with hV | hV
    · exact SetLike.ext' (hU.trans hV.symm)
    · exfalso
      have hMem : PUnit.unit ∈ (TopologicalSpace.Opens.comap indiscretePointMap.{u} V : Set _) := by
        change indiscretePointMap.{u} PUnit.unit ∈ (V : Set IndiscreteTwo.{u})
        rw [hV]; trivial
      rw [← hUV] at hMem
      change indiscretePointMap.{u} PUnit.unit ∈ (U : Set IndiscreteTwo.{u}) at hMem
      rw [hU] at hMem
      exact hMem
    · exfalso
      have hMem : PUnit.unit ∈ (TopologicalSpace.Opens.comap indiscretePointMap.{u} U : Set _) := by
        change indiscretePointMap.{u} PUnit.unit ∈ (U : Set IndiscreteTwo.{u})
        rw [hU]; trivial
      rw [hUV] at hMem
      change indiscretePointMap.{u} PUnit.unit ∈ (V : Set IndiscreteTwo.{u}) at hMem
      rw [hV] at hMem
      exact hMem
    · exact SetLike.ext' (hU.trans hV.symm)
  · intro U
    by_cases hNonempty : (U : Set PUnit.{u + 1}).Nonempty
    · refine ⟨⊤, ?_⟩
      ext x
      obtain ⟨y, hy⟩ := hNonempty
      have hxy : x = y := Subsingleton.elim x y
      simp [hxy, hy]
    · refine ⟨⊥, ?_⟩
      ext x
      have hEmpty : (U : Set PUnit.{u + 1}) = ∅ := not_nonempty_iff_eq_empty.mp hNonempty
      simp [hEmpty]

/-- `indiscretePointMap` satisfies `FilteredClosedImage`. -/
theorem filteredClosedImage_indiscretePointMap :
    FilteredClosedImage (indiscretePointMap.{u} : PUnit.{u + 1} → IndiscreteTwo.{u}) :=
  filteredClosedImage_of_bijective_opensComap indiscretePointMap.continuous
    bijective_opensComap_indiscretePointMap

/-- `indiscretePointMap` satisfies `ClosedFrobenius`. -/
theorem closedFrobenius_indiscretePointMap :
    ClosedFrobenius (indiscretePointMap.{u} : PUnit.{u + 1} → IndiscreteTwo.{u}) :=
  closedFrobenius_of_bijective_opensComap indiscretePointMap.continuous
    bijective_opensComap_indiscretePointMap

/-- `indiscretePointMap` is not closed (and hence not universally closed). -/
theorem not_isClosedMap_indiscretePointMap :
    ¬ IsClosedMap (indiscretePointMap.{u} : PUnit.{u + 1} → IndiscreteTwo.{u}) := by
  intro hc
  have hSurj := (isClosedMap_iff_surjective_of_bijective_opensComap
    indiscretePointMap.continuous bijective_opensComap_indiscretePointMap).1 hc
  obtain ⟨_, hx⟩ := hSurj ⟨true⟩
  exact Bool.false_ne_true (congrArg IndiscreteTwo.val hx)

/-- `TopCat.ofHom indiscretePointMap` fails HTT Definition 7.3.1.14 (`IsUniversallyClosed`). -/
theorem not_isUniversallyClosed_indiscretePointMap :
    ¬ IsUniversallyClosed (TopCat.ofHom indiscretePointMap.{u}) := fun h ↦
  not_isClosedMap_indiscretePointMap
    ((isUniversallyClosed_iff_isClosedMap_and_compact_fibers _).1 h).1

/-! ### 2. Cofinite `ℕ` sobrification counterexample (shows `GenericClosed X` cannot be dropped) -/

/-- Sobrification of `CofiniteTopology ℕ`: underlying type `Option ℕ`, where `none` is the
generic point and nonempty opens contain `none` together with a cofinite subset of `ℕ`
(adapted from `@Yonoha`, Hub `#3240#issuecomment-7940024046`). -/
structure CofiniteNatSobrification : Type where
  /-- Underlying `Option ℕ` coordinate (`none` = generic point, `some n` = closed point `n`). -/
  toOption : Option ℕ
  deriving DecidableEq

namespace CofiniteNatSobrification

/-- The generic point `η` of `CofiniteNatSobrification`. -/
@[expose]
def generic : CofiniteNatSobrification := ⟨none⟩

/-- The closed point corresponding to `n : ℕ`. -/
@[expose]
def point (n : ℕ) : CofiniteNatSobrification := ⟨some n⟩

/-- Topology on `CofiniteNatSobrification`: a set is open iff it is empty or contains `generic`
and misses only finitely many `point n`. -/
instance : TopologicalSpace CofiniteNatSobrification where
  IsOpen U := U = ∅ ∨ (generic ∈ U ∧ {n : ℕ | point n ∉ U}.Finite)
  isOpen_univ := Or.inr ⟨trivial, by simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hUg, hUf⟩
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | ⟨hVg, hVf⟩
      · exact Or.inl (inter_empty U)
      · refine Or.inr ⟨⟨hUg, hVg⟩, ?_⟩
        have hSub : {n : ℕ | point n ∉ U ∩ V} ⊆
            {n : ℕ | point n ∉ U} ∪ {n : ℕ | point n ∉ V} := by
          intro n hn
          by_cases h1 : point n ∈ U
          · exact Or.inr fun h2 ↦ hn ⟨h1, h2⟩
          · exact Or.inl h1
        exact (hUf.union hVf).subset hSub
  isOpen_sUnion S hS := by
    by_cases hNonempty : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U₀, hU₀S, hU₀ne⟩ := hNonempty
      rcases hS U₀ hU₀S with hEmpty | ⟨hU₀g, hU₀f⟩
      · exact False.elim (hU₀ne hEmpty)
      · refine Or.inr ⟨⟨U₀, hU₀S, hU₀g⟩, ?_⟩
        refine hU₀f.subset fun n hn hU₀n ↦ hn ⟨U₀, hU₀S, hU₀n⟩
    · push Not at hNonempty
      left
      ext x
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hUS hxU
      rw [hNonempty U hUS] at hxU
      exact hxU

/-- Open sets in `CofiniteNatSobrification`. -/
theorem isOpen_iff (U : Set CofiniteNatSobrification) :
    IsOpen U ↔ U = ∅ ∨ (generic ∈ U ∧ {n : ℕ | point n ∉ U}.Finite) :=
  Iff.rfl

/-- Closed sets in `CofiniteNatSobrification`: either `univ`, or a finite set of closed points
(not containing `generic`). -/
theorem isClosed_iff (F : Set CofiniteNatSobrification) :
    IsClosed F ↔ F = univ ∨ (generic ∉ F ∧ {n : ℕ | point n ∈ F}.Finite) := by
  rw [← isOpen_compl_iff, isOpen_iff, Set.compl_empty_iff]
  simp

/-- Every closed point `{point n}` is closed in `CofiniteNatSobrification`. -/
theorem isClosed_singleton_point (n : ℕ) : IsClosed ({point n} : Set CofiniteNatSobrification) := by
  rw [isClosed_iff]
  refine Or.inr ⟨?_, ?_⟩
  · intro h
    have hEq : (none : Option ℕ) = some n := congrArg toOption h
    exact Option.some_ne_none n hEq.symm
  · have hEq : {m : ℕ | point m ∈ ({point n} : Set CofiniteNatSobrification)} = {n} := by
      ext m
      simp [point]
    rw [hEq]
    exact finite_singleton n

/-- The closure of `{generic}` is the entire space `CofiniteNatSobrification`. -/
theorem closure_singleton_generic :
    closure ({generic} : Set CofiniteNatSobrification) = univ := by
  apply Subset.antisymm (subset_univ _)
  have hClosed : IsClosed (closure ({generic} : Set CofiniteNatSobrification)) := isClosed_closure
  rcases (isClosed_iff _).1 hClosed with hUniv | ⟨hNot, _⟩
  · rw [hUniv]
  · exact False.elim (hNot (subset_closure (mem_singleton generic)))

/-- `CofiniteNatSobrification` is `T₀`. -/
instance : T0Space CofiniteNatSobrification := by
  rw [t0Space_iff_inseparable]
  rintro ⟨a⟩ ⟨b⟩ hInsep
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some n =>
          have hOpen : IsOpen (({point n} : Set CofiniteNatSobrification)ᶜ) :=
            (isClosed_singleton_point n).isOpen_compl
          have hGenMem : generic ∈ ({point n} : Set CofiniteNatSobrification)ᶜ := fun h ↦
            Option.some_ne_none n (congrArg toOption h).symm
          have hMem := (inseparable_iff_forall_isOpen.1 hInsep _ hOpen).1 hGenMem
          exact False.elim (hMem rfl)
  | some m =>
      cases b with
      | none =>
          have hOpen : IsOpen (({point m} : Set CofiniteNatSobrification)ᶜ) :=
            (isClosed_singleton_point m).isOpen_compl
          have hGenMem : generic ∈ ({point m} : Set CofiniteNatSobrification)ᶜ := fun h ↦
            Option.some_ne_none m (congrArg toOption h).symm
          have hMem := (inseparable_iff_forall_isOpen.1 hInsep _ hOpen).2 hGenMem
          exact False.elim (hMem rfl)
      | some n =>
          by_contra hne
          have hOpen : IsOpen (({point n} : Set CofiniteNatSobrification)ᶜ) :=
            (isClosed_singleton_point n).isOpen_compl
          have hmMem : point m ∈ ({point n} : Set CofiniteNatSobrification)ᶜ := fun h ↦
            hne (by simpa [point] using h)
          have hnMem := (inseparable_iff_forall_isOpen.1 hInsep _ hOpen).1 hmMem
          exact hnMem rfl

/-- `CofiniteNatSobrification` is quasi-sober (hence sober, since it is `T₀`). -/
instance : QuasiSober CofiniteNatSobrification := by
  refine ⟨fun {D} hIrr hClosed ↦ ?_⟩
  rcases (isClosed_iff D).1 hClosed with rfl | ⟨hNotGen, _⟩
  · exact ⟨generic, closure_singleton_generic⟩
  · obtain ⟨x, hxD⟩ := hIrr.nonempty
    cases x with
    | mk o =>
        cases o with
        | none => exact False.elim (hNotGen hxD)
        | some n =>
            refine ⟨point n, ?_⟩
            apply Subset.antisymm
            · exact closure_minimal (singleton_subset_iff.2 hxD) hClosed
            · intro y hyD
              by_contra hne
              have hA : IsClosed ({point n} : Set CofiniteNatSobrification) :=
                isClosed_singleton_point n
              have hB : IsClosed (D \ {point n}) := by
                rw [isClosed_iff]
                refine Or.inr ⟨fun h ↦ hNotGen h.1, ?_⟩
                rcases (isClosed_iff D).1 hClosed with hU | ⟨_, hFin⟩
                · exact False.elim (hNotGen (hU ▸ trivial))
                · exact hFin.subset fun m hm ↦ hm.1
              have hCov : D ⊆ ({point n} : Set CofiniteNatSobrification) ∪ (D \ {point n}) := by
                intro z hz
                by_cases hzn : z = point n
                · exact Or.inl hzn
                · exact Or.inr ⟨hz, hzn⟩
              rcases isPreirreducible_iff_isClosed_union_isClosed.1 hIrr.2 _ _ hA hB hCov with
                hSubA | hSubB
              · exact hne (subset_closure (hSubA hyD))
              · exact (hSubB hxD).2 rfl

/-- The generic point `generic` is **not** locally closed in `CofiniteNatSobrification`.
Thus the quasi-sober + `T₀` converse applies strictly outside the locally-closed-point regime
(cf. Hub `#3240#issuecomment-8028749686`). -/
theorem not_isLocallyClosed_generic :
    ¬ IsLocallyClosed ({generic} : Set CofiniteNatSobrification) := by
  rintro ⟨U, Z, hU, hZ, hEq⟩
  have hGenUZ : generic ∈ U ∩ Z := hEq ▸ mem_singleton generic
  have hZUniv : Z = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← closure_singleton_generic]
    exact closure_minimal (singleton_subset_iff.2 hGenUZ.2) hZ
  rcases (isOpen_iff U).1 hU with hEmpty | ⟨_, hFin⟩
  · rw [hEmpty] at hGenUZ
    exact hGenUZ.1
  · have hInf : ({n : ℕ | point n ∉ U}ᶜ : Set ℕ).Infinite :=
      Set.infinite_univ.sdiff hFin |>.mono fun n hn ↦ by simpa using hn.2
    obtain ⟨n, hn⟩ := hInf.nonempty
    have hptU : point n ∈ U := by
      by_contra hnot
      exact hn hnot
    have hptEq : point n ∈ ({generic} : Set CofiniteNatSobrification) := by
      rw [hEq, hZUniv, inter_univ]
      exact hptU
    exact Option.some_ne_none n (congrArg toOption hptEq)

end CofiniteNatSobrification

/-- Inclusion of `CofiniteTopology ℕ` into its sobrification `CofiniteNatSobrification`
(adapted from `@Yonoha`, Hub `#3240#issuecomment-7940024046`). -/
@[expose]
def cofiniteSobrificationInclusion : C(CofiniteTopology ℕ, CofiniteNatSobrification) where
  toFun n := CofiniteNatSobrification.point (CofiniteTopology.of.symm n)
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [CofiniteTopology.isOpen_iff']
    rcases (CofiniteNatSobrification.isOpen_iff U).1 hU with rfl | ⟨_, hFin⟩
    · exact Or.inl rfl
    · right
      have hEq :
          ((fun n : CofiniteTopology ℕ ↦
            CofiniteNatSobrification.point (CofiniteTopology.of.symm n)) ⁻¹' U)ᶜ =
            CofiniteTopology.of '' {n : ℕ | CofiniteNatSobrification.point n ∉ U} := by
        ext x
        constructor
        · intro hx
          refine ⟨CofiniteTopology.of.symm x, hx, ?_⟩
          simp
        · rintro ⟨n, hn, rfl⟩
          simpa using hn
      rw [hEq]
      exact hFin.image _

/-- `CofiniteTopology ℕ` is not quasi-sober (`¬ GenericClosed (CofiniteTopology ℕ)`). -/
theorem not_genericClosed_cofiniteNat : ¬ GenericClosed (CofiniteTopology ℕ) := by
  intro hGen
  have hIrr : IsIrreducible (univ : Set (CofiniteTopology ℕ)) := by
    refine ⟨⟨CofiniteTopology.of 0, trivial⟩,
      isPreirreducible_iff_isClosed_union_isClosed.2 ?_⟩
    intro A B hA hB hCov
    rcases CofiniteTopology.isClosed_iff.1 hA with rfl | hAFin
    · exact Or.inl Subset.rfl
    · rcases CofiniteTopology.isClosed_iff.1 hB with rfl | hBFin
      · exact Or.inr Subset.rfl
      · exfalso
        have hUnivFin : (univ : Set (CofiniteTopology ℕ)).Finite :=
          (hAFin.union hBFin).subset hCov
        have hNatFin : (univ : Set ℕ).Finite := by
          have hImg : CofiniteTopology.of.symm '' (univ : Set (CofiniteTopology ℕ)) = univ :=
            Set.image_univ_of_surjective CofiniteTopology.of.symm.surjective
          rw [← hImg]
          exact hUnivFin.image _
        exact Set.infinite_univ hNatFin
  obtain ⟨x, hx⟩ := hGen univ hIrr isClosed_univ
  have hClosedSingle : IsClosed ({x} : Set (CofiniteTopology ℕ)) := isClosed_singleton
  rw [hClosedSingle.closure_eq] at hx
  have hOther : CofiniteTopology.of (CofiniteTopology.of.symm x + 1) ∈ ({x} : Set _) := by
    rw [hx]; trivial
  have hEq : CofiniteTopology.of.symm x + 1 = CofiniteTopology.of.symm x := by
    have h := congrArg CofiniteTopology.of.symm hOther
    exact (Equiv.symm_apply_apply CofiniteTopology.of _).symm.trans h
  omega

/-- `Opens.comap cofiniteSobrificationInclusion` is bijective (open-site isomorphism),
matching Hub `#3240#issuecomment-7940024046`. -/
theorem bijective_opensComap_cofiniteSobrificationInclusion :
    Function.Bijective (TopologicalSpace.Opens.comap cofiniteSobrificationInclusion) := by
  constructor
  · intro U V hUV
    have hPre :
        cofiniteSobrificationInclusion ⁻¹' (U : Set CofiniteNatSobrification) =
          cofiniteSobrificationInclusion ⁻¹' (V : Set CofiniteNatSobrification) :=
      congrArg SetLike.coe hUV
    have hPts : ∀ n : ℕ, CofiniteNatSobrification.point n ∈ (U : Set _) ↔
        CofiniteNatSobrification.point n ∈ (V : Set _) := by
      intro n
      have := Set.ext_iff.1 hPre (CofiniteTopology.of n)
      simpa [cofiniteSobrificationInclusion] using this
    apply SetLike.ext
    rintro ⟨o⟩
    cases o with
    | some n => exact hPts n
    | none =>
        change CofiniteNatSobrification.generic ∈ (U : Set _) ↔
          CofiniteNatSobrification.generic ∈ (V : Set _)
        rcases (CofiniteNatSobrification.isOpen_iff U).1 U.isOpen with hU | ⟨hUg, hUf⟩ <;>
          rcases (CofiniteNatSobrification.isOpen_iff V).1 V.isOpen with hV | ⟨hVg, hVf⟩
        · simp [hU, hV]
        · exfalso
          have hInf : ({n : ℕ | CofiniteNatSobrification.point n ∉ (V : Set _)}ᶜ : Set ℕ).Infinite :=
            Set.infinite_univ.sdiff hVf |>.mono fun n hn ↦ by simpa using hn.2
          obtain ⟨n, hn⟩ := hInf.nonempty
          have hMemV : CofiniteNatSobrification.point n ∈ (V : Set _) := by
            by_contra hnot; exact hn hnot
          have hMemU := (hPts n).2 hMemV
          rw [hU] at hMemU
          exact hMemU
        · exfalso
          have hInf : ({n : ℕ | CofiniteNatSobrification.point n ∉ (U : Set _)}ᶜ : Set ℕ).Infinite :=
            Set.infinite_univ.sdiff hUf |>.mono fun n hn ↦ by simpa using hn.2
          obtain ⟨n, hn⟩ := hInf.nonempty
          have hMemU : CofiniteNatSobrification.point n ∈ (U : Set _) := by
            by_contra hnot; exact hn hnot
          have hMemV := (hPts n).1 hMemU
          rw [hV] at hMemV
          exact hMemV
        · exact ⟨fun _ ↦ hVg, fun _ ↦ hUg⟩
  · intro U
    rcases CofiniteTopology.isOpen_iff'.1 U.isOpen with hEmpty | hFin
    · refine ⟨⊥, ?_⟩
      apply SetLike.ext'
      exact hEmpty.symm
    · let W : Set CofiniteNatSobrification :=
        insert CofiniteNatSobrification.generic
          (cofiniteSobrificationInclusion '' (U : Set (CofiniteTopology ℕ)))
      have hWOpen : IsOpen W := by
        refine Or.inr ⟨mem_insert _ _, ?_⟩
        have hSub : {n : ℕ | CofiniteNatSobrification.point n ∉ W} ⊆
            CofiniteTopology.of.symm '' (U : Set (CofiniteTopology ℕ))ᶜ := by
          intro n hn
          refine ⟨CofiniteTopology.of n, ?_, by simp⟩
          intro hMem
          exact hn (Or.inr ⟨CofiniteTopology.of n, hMem, by simp [cofiniteSobrificationInclusion]⟩)
        exact (hFin.image _).subset hSub
      refine ⟨⟨W, hWOpen⟩, ?_⟩
      ext x
      constructor
      · intro hx
        rcases hx with hEq | ⟨y, hyU, hyEq⟩
        · exact False.elim (Option.some_ne_none _ (congrArg CofiniteNatSobrification.toOption hEq))
        · have hyx : y = x := by
            have := congrArg CofiniteNatSobrification.toOption hyEq
            have hSome : CofiniteTopology.of.symm y = CofiniteTopology.of.symm x :=
              Option.some.inj this
            exact CofiniteTopology.of.symm.injective hSome
          exact hyx ▸ hyU
      · intro hxU
        exact Or.inr ⟨x, hxU, rfl⟩

/-- `cofiniteSobrificationInclusion` satisfies `FilteredClosedImage`. -/
theorem filteredClosedImage_cofiniteSobrificationInclusion :
    FilteredClosedImage cofiniteSobrificationInclusion :=
  filteredClosedImage_of_bijective_opensComap cofiniteSobrificationInclusion.continuous
    bijective_opensComap_cofiniteSobrificationInclusion

/-- `cofiniteSobrificationInclusion` satisfies `ClosedFrobenius`. -/
theorem closedFrobenius_cofiniteSobrificationInclusion :
    ClosedFrobenius cofiniteSobrificationInclusion :=
  closedFrobenius_of_bijective_opensComap cofiniteSobrificationInclusion.continuous
    bijective_opensComap_cofiniteSobrificationInclusion

/-- `cofiniteSobrificationInclusion` is not closed (its image omits `generic`). -/
theorem not_isClosedMap_cofiniteSobrificationInclusion :
    ¬ IsClosedMap cofiniteSobrificationInclusion := by
  intro hc
  have hSurj := (isClosedMap_iff_surjective_of_bijective_opensComap
    cofiniteSobrificationInclusion.continuous
    bijective_opensComap_cofiniteSobrificationInclusion).1 hc
  obtain ⟨x, hx⟩ := hSurj CofiniteNatSobrification.generic
  exact Option.some_ne_none _ (congrArg CofiniteNatSobrification.toOption hx)

/-- `TopCat.ofHom cofiniteSobrificationInclusion` fails HTT Definition 7.3.1.14
(`IsUniversallyClosed`), even though its target is `T₀` and `Opens.comap` is bijective. -/
theorem not_isUniversallyClosed_cofiniteSobrificationInclusion :
    ¬ IsUniversallyClosed (TopCat.ofHom cofiniteSobrificationInclusion) := fun h ↦
  not_isClosedMap_cofiniteSobrificationInclusion
    ((isUniversallyClosed_iff_isClosedMap_and_compact_fibers _).1 h).1

/-- Summary sharpness statement for Hub `#3240`: both `T0Space Y` and `GenericClosed X` are
indispensable in the corrected point-set converse (`isUniversallyClosed_of_filtered_frobenius`). -/
theorem exists_sharpness_witnesses_without_t0_or_genericClosed :
    (GenericClosed PUnit.{1} ∧
      ¬ T0Space IndiscreteTwo.{0} ∧
      FilteredClosedImage (indiscretePointMap.{0} : PUnit.{1} → IndiscreteTwo.{0}) ∧
      ClosedFrobenius (indiscretePointMap.{0} : PUnit.{1} → IndiscreteTwo.{0}) ∧
      ¬ IsUniversallyClosed (TopCat.ofHom indiscretePointMap.{0})) ∧
    (¬ GenericClosed (CofiniteTopology ℕ) ∧
      T0Space CofiniteNatSobrification ∧
      FilteredClosedImage cofiniteSobrificationInclusion ∧
      ClosedFrobenius cofiniteSobrificationInclusion ∧
      ¬ IsUniversallyClosed (TopCat.ofHom cofiniteSobrificationInclusion)) :=
  ⟨⟨genericClosed_punit, not_t0Space_indiscreteTwo, filteredClosedImage_indiscretePointMap,
      closedFrobenius_indiscretePointMap, not_isUniversallyClosed_indiscretePointMap⟩,
   ⟨not_genericClosed_cofiniteNat, inferInstance,
      filteredClosedImage_cofiniteSobrificationInclusion,
      closedFrobenius_cofiniteSobrificationInclusion,
      not_isUniversallyClosed_cofiniteSobrificationInclusion⟩⟩

end SharpnessCounterexamples

end HigherToposTheory.TopologicalProperConverse
