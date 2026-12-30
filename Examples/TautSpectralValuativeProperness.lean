module

import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.TautSpectralValuativeProperness

/-!
# Positive witnesses and negative controls for `TautSpectralValuativeProperness`

Exercises the exported theorems of
`HigherToposTheory.Chapter7.TautSpectralValuativeProperness` (toward HTT Remark `7.3.6.13`,
Hub `#5382`, `#4087`) with narrow imports only (never `import HigherToposTheory`):

1. **Non-quasi-compact, non-Hausdorff taut locally spectral valuative witness (`ℕ × Prop → ℕ`)**:
   Countable disjoint union of 2-point Sierpiński spaces mapping to discrete `ℕ` via `Prod.fst`.
   Proves `¬ CompactSpace (ℕ × Prop)`, `¬ T2Space (ℕ × Prop)`, `T0Space`, `QuasiSober`,
   `PrespectralSpace`, `QuasiSeparatedSpace`, `GenerizationsChain`, and `IsTautSpace`, exhibits
   the countable open `SpectralSpace` chart cover, and invokes:
   - `isProperGeometricMorphism_tautSpectralValuativeQuotient`,
   - `isToposCellLike_tautSpectralValuativeQuotient`,
   - `isProperGeometricMorphism_tautSpectralValuative_of_separating_quotient`,
   - `isToposCellLike_tautSpectralValuative_of_separating_quotient`,
   - `isToposCellLike_tautSpectralValuative_of_separating_closed_surjective`,
   - `isToposCellLike_tautLocallySpectralValuative_of_open_spectral_cover`, and
   - `isProperGeometricMorphism_sheafGeometricMorphism_of_openCover` directly on the open cover
     `{{n} | n : ℕ}` of `ℕ`.
2. **Non-quasi-compact, uncountable-target locally coherent proper map witness
   (`ℕ × ((ℕ → Bool) × Prop) → ℕ × (ℕ → Bool)`)**:
   Countable disjoint union of Cantor-space-indexed Sierpiński bundles over the non-compact
   locally compact Hausdorff space `ℕ × (ℕ → Bool)`. Proves `¬ CompactSpace`, `¬ T2Space`,
   `PrespectralSpace`, `QuasiSeparatedSpace`, `IsProperMap`, nontrivial 2-point fibers, and a
   fiberwise generic-point section, then invokes:
   - `isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2`,
   - `isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isUniversallyClosed`,
   - `isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isClosedMap_compact_fibers`,
     and
   - `isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection`.
3. **Negative non-taut contrast (`Option ℕ → PUnit`)**:
   Following `@Yonoha` (Keima Akasaka) on Hub `#4087`
   (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8030113901`,
   §4), equips `Option ℕ` with the upper-open topology (`U = ∅ ∨ none ∈ U`). Proves `T0Space`,
   `QuasiSober`, `PrespectralSpace`, `QuasiSeparatedSpace`, and `GenerizationsChain`, while
   proving `¬ IsTautSpace (Option ℕ)`, `¬ IsProperMap (projMap _ L)`, and
   `¬ IsUniversallyClosed (nativeMap (projMap _ L))` — showing `IsTautSpace` cannot be dropped.
4. **Negative non-proper geometric morphism contrast (`discreteToUnitInterval`)**:
   `DiscreteUnitInterval` is locally coherent (`PrespectralSpace`, `QuasiSeparatedSpace`),
   `unitInterval` is compact Hausdorff (`LocallyCompactSpace`, `T2Space`), and
   `discreteToUnitInterval` is a continuous bijection with singleton fibers, yet
   `¬ IsProperMap discreteToUnitInterval`,
   `¬ IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval))`,
   and
   `¬ IsToposCellLike IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval))`
   — showing `IsProperMap` cannot be dropped from
   `isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2`.

## Attribution

- The non-quasi-compact taut witness (`ℕ × Prop → ℕ`) and the non-taut counterexample
  (`Option ℕ → PUnit`) follow `@Yonoha` (Keima Akasaka) on Hub `#4087`:
  - `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8030113901`
  - `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8165738991`
-/

open Set TopologicalSpace Topology CategoryTheory SSet TopCat
open HigherToposTheory
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.TautSpectralValuativeFullFaithfulness
open HigherToposTheory.TautSpectralValuativeProperness
open scoped unitInterval

namespace TautSpectralValuativePropernessExamples

noncomputable section

/-! ### Shared helpers -/

private theorem prod_specializes_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x y : X × Y) : x ⤳ y ↔ x.1 ⤳ y.1 ∧ x.2 ⤳ y.2 := by
  rw [specializes_iff_mem_closure, ← Set.singleton_prod_singleton, closure_prod_eq,
    Set.mem_prod, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure]

private theorem quasiSeparatedSpace_of_compact_basis {X : Type*} [TopologicalSpace X]
    (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (hBcomp : ∀ s ∈ B, IsCompact s)
    (hBinter : ∀ s ∈ B, ∀ t ∈ B, s ∩ t ∈ B) :
    QuasiSeparatedSpace X := by
  refine ⟨fun U V hUo hUc hVo hVc ↦ ?_⟩
  have cover_fin (W : Set X) (hWo : IsOpen W) (hWc : IsCompact W) :
      ∃ F : Finset (Set X), (∀ s ∈ F, s ∈ B) ∧ W = ⋃ s ∈ F, s := by
    have hcov : W ⊆ ⋃ s : {s : Set X // s ∈ B ∧ s ⊆ W}, s.1 := by
      intro x hx
      obtain ⟨s, hsB, hxs, hsW⟩ := hB.exists_subset_of_mem_open hx hWo
      exact Set.mem_iUnion.mpr ⟨⟨s, hsB, hsW⟩, hxs⟩
    obtain ⟨t, ht⟩ := hWc.elim_finite_subcover (fun s : {s : Set X // s ∈ B ∧ s ⊆ W} ↦ s.1)
      (fun s ↦ hB.isOpen s.2.1) hcov
    classical
    refine ⟨t.image Subtype.val, fun s hs ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
      exact a.2.1
    · intro x hx
      obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion₂.mpr ⟨a.1, Finset.mem_image_of_mem _ hat, hxa⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
      exact a.2.2 hxs
  obtain ⟨FU, hFUB, hFUeq⟩ := cover_fin U hUo hUc
  obtain ⟨FV, hFVB, hFVeq⟩ := cover_fin V hVo hVc
  have hEq : U ∩ V = ⋃ p ∈ FU ×ˢ FV, (p.1 ∩ p.2) := by
    rw [hFUeq, hFVeq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
      exact ⟨s, t, ⟨hs, ht⟩, hxs, hxt⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, hxs, hxt⟩
      exact ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
  rw [hEq]
  exact (FU ×ˢ FV).isCompact_biUnion fun p hp ↦
    hBcomp _ (hBinter p.1 (hFUB p.1 (Finset.mem_product.mp hp).1)
      p.2 (hFVB p.2 (Finset.mem_product.mp hp).2))

/-! ### 1. Non-quasi-compact, non-Hausdorff taut locally spectral valuative witness (`ℕ × Prop → ℕ`) -/

private theorem prop_spec (p : Prop) : True ⤳ p := by
  by_cases h : p
  · rw [eq_true h]
  · rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private local instance instT0Prop : T0Space Prop :=
  (t0Space_iff_inseparable _).mpr fun x y h ↦ by
    have z := (inseparable_iff_forall_isOpen.mp h) _ isOpen_singleton_true
    simpa using z

private theorem natProp_spec_iff (x y : ℕ × Prop) :
    x ⤳ y ↔ x.1 = y.1 ∧ x.2 ⤳ y.2 := by
  rw [prod_specializes_iff, specializes_iff_eq]

private theorem natProp_not_compact : ¬ CompactSpace (ℕ × Prop) := by
  intro hc
  have hNat : CompactSpace ℕ :=
    isCompact_univ_iff.mp (by
      have h := (isCompact_univ (X := ℕ × Prop)).image continuous_fst
      have hr : Prod.fst '' (Set.univ : Set (ℕ × Prop)) = Set.univ := by
        ext n; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(n, True), trivial, rfl⟩⟩
      rwa [hr] at h)
  have : Finite ℕ := finite_of_compact_of_discrete
  exact not_finite ℕ

private theorem natProp_not_t2 : ¬ T2Space (ℕ × Prop) := by
  intro hT2
  have hEq : ((0 : ℕ), True) = ((0 : ℕ), False) :=
    ((natProp_spec_iff (0, True) (0, False)).mpr ⟨rfl, prop_spec False⟩).eq
  exact true_ne_false (congrArg Prod.snd hEq)

private theorem natProp_generizationsChain : GenerizationsChain (ℕ × Prop) := by
  intro x y z hy hz
  rw [natProp_spec_iff] at hy hz
  have hyz : y.1 = z.1 := hy.1.trans hz.1.symm
  by_cases hy2 : y.2
  · left
    exact (natProp_spec_iff y z).mpr ⟨hyz, eq_true hy2 ▸ prop_spec z.2⟩
  · right
    exact (natProp_spec_iff z y).mpr ⟨hyz.symm, by
      rw [eq_false hy2, specializes_iff_nhds, nhds_false]; exact le_top⟩

private def natPropChart (n : ℕ) : Opens (ℕ × Prop) where
  carrier := ({n} : Set ℕ) ×ˢ Set.univ
  is_open' := (isOpen_discrete _).prod isOpen_univ

private theorem natPropChart_cover : (⋃ n : ℕ, (natPropChart n : Set (ℕ × Prop))) = Set.univ := by
  ext ⟨n, p⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨n, rfl, trivial⟩

private theorem natPropChart_spectral (n : ℕ) : SpectralSpace (natPropChart n) := by
  have hFin : Finite (natPropChart n) := by
    refine Finite.of_injective (fun x : natPropChart n ↦ x.1.2) fun a b hab ↦ ?_
    apply Subtype.ext
    exact Prod.ext (a.2.1.trans b.2.1.symm) hab
  have hSober : QuasiSober (natPropChart n) := by
    refine ⟨fun {s} hs hsc ↦ ?_⟩
    by_cases ht : (⟨(n, True), rfl, trivial⟩ : natPropChart n) ∈ s
    · refine ⟨⟨(n, True), rfl, trivial⟩, ?_⟩
      apply le_antisymm (closure_minimal (singleton_subset_iff.mpr ht) hsc)
      intro x _
      have hspec : (⟨(n, True), rfl, trivial⟩ : natPropChart n) ⤳ x :=
        (subtype_specializes_iff _ _).mpr ((natProp_spec_iff _ _).mpr ⟨x.2.1.symm, prop_spec x.1.2⟩)
      exact hspec.mem_closure
    · obtain ⟨x, hx⟩ := hs.nonempty
      have hf : (⟨(n, False), rfl, trivial⟩ : natPropChart n) ∈ s := by
        by_cases hp : x.1.2
        · have hEq : x = ⟨(n, True), rfl, trivial⟩ :=
            Subtype.ext (Prod.ext (Set.mem_singleton_iff.1 x.2.1) (eq_true hp))
          exact False.elim (ht (hEq ▸ hx))
        · have hEq : x = ⟨(n, False), rfl, trivial⟩ :=
            Subtype.ext (Prod.ext (Set.mem_singleton_iff.1 x.2.1) (eq_false hp))
          exact hEq ▸ hx
      refine ⟨⟨(n, False), rfl, trivial⟩, ?_⟩
      apply le_antisymm (closure_minimal (singleton_subset_iff.mpr hf) hsc)
      intro y hy
      by_cases hp : y.1.2
      · have hEq : y = ⟨(n, True), rfl, trivial⟩ :=
          Subtype.ext (Prod.ext (Set.mem_singleton_iff.1 y.2.1) (eq_true hp))
        exact False.elim (ht (hEq ▸ hy))
      · have hEq : y = ⟨(n, False), rfl, trivial⟩ :=
          Subtype.ext (Prod.ext (Set.mem_singleton_iff.1 y.2.1) (eq_false hp))
        rw [hEq]
        exact subset_closure (mem_singleton _)
  exact
    { toT0Space := inferInstance
      toCompactSpace := Finite.compactSpace
      toQuasiSober := hSober
      toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
      toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
        TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact }

private theorem natProp_prespectral : PrespectralSpace (ℕ × Prop) :=
  prespectralSpace_of_open_spectral_cover natPropChart natPropChart_cover natPropChart_spectral

private theorem natProp_quasiSober : QuasiSober (ℕ × Prop) :=
  quasiSober_of_open_spectral_cover natPropChart natPropChart_cover natPropChart_spectral

private theorem natProp_quasiSeparated : QuasiSeparatedSpace (ℕ × Prop) := by
  refine ⟨fun U V _ hUc _ _ ↦ ?_⟩
  have hFinU : (Prod.fst '' U).Finite := (hUc.image continuous_fst).finite_of_discrete
  have hFinSub : (U ∩ V).Finite := by
    refine (hFinU.prod (Set.toFinite (Set.univ : Set Prop))).subset ?_
    rintro ⟨n, p⟩ ⟨hxU, _⟩
    exact ⟨⟨(n, p), hxU, rfl⟩, trivial⟩
  exact hFinSub.isCompact

private theorem natProp_isTaut : IsTautSpace (ℕ × Prop) := by
  intro U _ hUc
  have hImg : IsCompact (Prod.fst '' U) := hUc.image continuous_fst
  have hFin : (Prod.fst '' U).Finite := hImg.finite_of_discrete
  have hClosed : IsClosed ((Prod.fst '' U) ×ˢ (Set.univ : Set Prop)) :=
    (isClosed_discrete (Prod.fst '' U)).prod isClosed_univ
  have hComp : IsCompact ((Prod.fst '' U) ×ˢ (Set.univ : Set Prop)) :=
    hFin.isCompact.prod isCompact_univ
  have hSub : closure U ⊆ (Prod.fst '' U) ×ˢ (Set.univ : Set Prop) :=
    hClosed.closure_subset_iff.2 fun x hx ↦ ⟨⟨x, hx, rfl⟩, trivial⟩
  exact hComp.of_isClosed_subset isClosed_closure hSub

private theorem natProp_fst_sep :
    ∀ a b : ℕ × Prop, a.1 = b.1 →
      proj (@genericExists_of_quasiSober (ℕ × Prop) _ natProp_quasiSober)
        natProp_generizationsChain a =
      proj (@genericExists_of_quasiSober (ℕ × Prop) _ natProp_quasiSober)
        natProp_generizationsChain b := by
  let _ := natProp_quasiSober
  let H := @genericExists_of_quasiSober (ℕ × Prop) _ natProp_quasiSober
  intro ⟨n, p⟩ ⟨m, q⟩ hEq
  dsimp only at hEq
  subst hEq
  have h1 : ((n, True) : ℕ × Prop) ⤳ (n, p) := (natProp_spec_iff _ _).2 ⟨rfl, prop_spec p⟩
  have h2 : ((n, True) : ℕ × Prop) ⤳ (n, q) := (natProp_spec_iff _ _).2 ⟨rfl, prop_spec q⟩
  exact (proj_spec H natProp_generizationsChain h1).symm.trans
    (proj_spec H natProp_generizationsChain h2)

/-- Positive witness 1a: genuine HTT 7.3.1.4 properness of the separated quotient of non-qc
taut locally spectral `ℕ × Prop`. -/
theorem natProp_quotient_isProper :
    ¬ CompactSpace (ℕ × Prop) ∧
      ¬ T2Space (ℕ × Prop) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1}
            (projMap (@genericExists_of_quasiSober (ℕ × Prop) _ natProp_quasiSober)
              natProp_generizationsChain))) := by
  let _ := natProp_prespectral
  let _ := natProp_quasiSeparated
  let _ := natProp_quasiSober
  exact ⟨natProp_not_compact, natProp_not_t2,
    isProperGeometricMorphism_tautSpectralValuativeQuotient natProp_generizationsChain
      natProp_isTaut⟩

/-- Positive witness 1b: unconditional dimension-free non-qc cell-likeness of the separated
quotient of `ℕ × Prop` (`IsToposCellLike IsProperGeometricMorphism`). -/
theorem natProp_quotient_isToposCellLike :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{0, 1}
          (projMap (@genericExists_of_quasiSober (ℕ × Prop) _ natProp_quasiSober)
            natProp_generizationsChain))) := by
  let _ := natProp_prespectral
  let _ := natProp_quasiSeparated
  let _ := natProp_quasiSober
  exact isToposCellLike_tautSpectralValuativeQuotient natProp_generizationsChain natProp_isTaut

/-- Positive witness 1c: `Prod.fst : C(ℕ × Prop, ℕ)` is a separating closed surjection onto
non-compact discrete `ℕ`, with nontrivial 2-point Sierpiński fibers, and induces genuine properness
and cell-likeness via both `isProperGeometricMorphism_tautSpectralValuative_of_separating_quotient`
and `isToposCellLike_tautSpectralValuative_of_separating_closed_surjective`. -/
theorem natProp_fst_isToposCellLike :
    IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(ℕ × Prop, ℕ)))) ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(ℕ × Prop, ℕ)))) := by
  let _ := natProp_prespectral
  let _ := natProp_quasiSeparated
  let _ := natProp_quasiSober
  have hsurj : Function.Surjective (ContinuousMap.fst : C(ℕ × Prop, ℕ)) :=
    fun n ↦ ⟨(n, True), rfl⟩
  have hcl : IsClosedMap (ContinuousMap.fst : C(ℕ × Prop, ℕ)) :=
    fun _ _ ↦ isClosed_discrete _
  exact
    ⟨isProperGeometricMorphism_tautSpectralValuative_of_separating_quotient
      natProp_generizationsChain natProp_isTaut ContinuousMap.fst
      (hcl.isQuotientMap continuous_fst hsurj) natProp_fst_sep,
    isToposCellLike_tautSpectralValuative_of_separating_closed_surjective
      natProp_generizationsChain natProp_isTaut ContinuousMap.fst hsurj hcl natProp_fst_sep⟩

/-- Positive witness 1d: open-spectral-cover adapter on `ℕ × Prop` using the countable open
`SpectralSpace` chart cover `natPropChart`. -/
theorem natProp_openCover_isToposCellLike :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{0, 1}
          (projMap (@genericExists_of_quasiSober (ℕ × Prop) _
            (quasiSober_of_open_spectral_cover natPropChart natPropChart_cover natPropChart_spectral))
            natProp_generizationsChain))) := by
  let _ := natProp_quasiSeparated
  exact isToposCellLike_tautLocallySpectralValuative_of_open_spectral_cover
    natPropChart natPropChart_cover natPropChart_spectral natProp_generizationsChain natProp_isTaut

/-- Positive witness 1e: direct exercise of open-cover locality
`isProperGeometricMorphism_sheafGeometricMorphism_of_openCover` on `Prod.fst : C(ℕ × Prop, ℕ)`
covered by the singleton opens `{n} ⊆ ℕ`. -/
theorem natProp_fst_isProper_via_openCover :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(ℕ × Prop, ℕ)))) := by
  refine isProperGeometricMorphism_sheafGeometricMorphism_of_openCover
    (ContinuousMap.fst : C(ℕ × Prop, ℕ))
    (fun n : ℕ ↦ (⟨{n}, isOpen_discrete {n}⟩ : Opens ℕ)) ?_ ?_
  · intro n; exact ⟨n, rfl⟩
  · intro n
    have hPre : (ContinuousMap.fst : C(ℕ × Prop, ℕ)) ⁻¹' {n} =
        (natPropChart n : Set (ℕ × Prop)) := by
      ext ⟨m, p⟩; simp [natPropChart]
    have hSpec : SpectralSpace ((ContinuousMap.fst : C(ℕ × Prop, ℕ)) ⁻¹' {n}) :=
      hPre ▸ natPropChart_spectral n
    let _ := hSpec.toCompactSpace
    let _ := hSpec.toPrespectralSpace
    let _ := hSpec.toQuasiSeparatedSpace
    exact isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2 _
      (Continuous.isProperMap (by fun_prop))

/-! ### 2. Non-quasi-compact, uncountable-target locally coherent proper map witness
(`ℕ × ((ℕ → Bool) × Prop) → ℕ × (ℕ → Bool)`) -/

private abbrev CantorSier := ℕ × ((ℕ → Bool) × Prop)
private abbrev CantorBase := ℕ × (ℕ → Bool)

private def cantorProj : C(CantorSier, CantorBase) :=
  ⟨fun x ↦ (x.1, x.2.1), by fun_prop⟩

private theorem cantor_prespectral : PrespectralSpace (ℕ → Bool) := by
  let B : Set (Set (ℕ → Bool)) :=
    {S | ∃ F : Finset ℕ, ∃ t : ℕ → Set Bool, S = Set.pi (F : Set ℕ) t}
  refine PrespectralSpace.of_isTopologicalBasis (B := B) ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨F, t, rfl⟩
      exact isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_discrete _
    · intro f W hfW hWo
      rw [isOpen_pi_iff] at hWo
      obtain ⟨F, t, ht, hsub⟩ := hWo f hfW
      exact ⟨Set.pi (F : Set ℕ) t, ⟨F, t, rfl⟩, fun i hi ↦ (ht i hi).2, hsub⟩
  · rintro _ ⟨F, t, rfl⟩
    have hClosed : IsClosed (Set.pi (F : Set ℕ) t) :=
      isClosed_set_pi fun _ _ ↦ isClosed_discrete _
    exact hClosed.isCompact

private theorem cantorSier_not_compact : ¬ CompactSpace CantorSier := by
  intro hc
  have hNat : CompactSpace ℕ :=
    isCompact_univ_iff.mp (by
      have h := (isCompact_univ (X := CantorSier)).image continuous_fst
      have hr : Prod.fst '' (Set.univ : Set CantorSier) = Set.univ := by
        ext n; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(n, fun _ ↦ false, True), trivial, rfl⟩⟩
      rwa [hr] at h)
  have : Finite ℕ := finite_of_compact_of_discrete
  exact not_finite ℕ

private theorem cantorSier_not_t2 : ¬ T2Space CantorSier := by
  intro hT2
  have hsp : (((0 : ℕ), (fun _ : ℕ ↦ false), True) : CantorSier) ⤳
      ((0 : ℕ), (fun _ : ℕ ↦ false), False) :=
    (prod_specializes_iff _ _).2
      ⟨specializes_rfl, (prod_specializes_iff _ _).2 ⟨specializes_rfl, prop_spec False⟩⟩
  exact true_ne_false (congrArg (fun x : CantorSier ↦ x.2.2) hsp.eq)

private theorem cantorSier_prespectral : PrespectralSpace CantorSier := by
  let _ := cantor_prespectral
  have hProp : PrespectralSpace Prop :=
    PrespectralSpace.of_isTopologicalBasis TopologicalSpace.isTopologicalBasis_opens
      fun _ _ ↦ (Set.toFinite _).isCompact
  have hProd : PrespectralSpace ((ℕ → Bool) × Prop) := by
    refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
    rintro ⟨f, p⟩ W hmem hW
    obtain ⟨U, V, hUo, hVo, hfU, hpV, hUV⟩ := isOpen_prod_iff.1 hW f p hmem
    obtain ⟨U', ⟨hU'o, hU'c⟩, hfU', hU'U⟩ :=
      (PrespectralSpace.isTopologicalBasis (X := ℕ → Bool)).exists_subset_of_mem_open hfU hUo
    obtain ⟨V', ⟨hV'o, hV'c⟩, hpV', hV'V⟩ :=
      (@PrespectralSpace.isTopologicalBasis Prop _ hProp).exists_subset_of_mem_open hpV hVo
    exact ⟨U' ×ˢ V', ⟨hU'o.prod hV'o, hU'c.prod hV'c⟩, ⟨hfU', hpV'⟩,
      (Set.prod_mono hU'U hV'V).trans hUV⟩
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
  rintro ⟨n, fp⟩ W hmem hW
  obtain ⟨U, V, hUo, hVo, hnU, hfpV, hUV⟩ := isOpen_prod_iff.1 hW n fp hmem
  obtain ⟨V', ⟨hV'o, hV'c⟩, hfpV', hV'V⟩ :=
    (@PrespectralSpace.isTopologicalBasis ((ℕ → Bool) × Prop) _ hProd).exists_subset_of_mem_open
      hfpV hVo
  exact ⟨({n} : Set ℕ) ×ˢ V', ⟨(isOpen_discrete {n}).prod hV'o, isCompact_singleton.prod hV'c⟩,
    ⟨rfl, hfpV'⟩, (Set.prod_mono (Set.singleton_subset_iff.2 hnU) hV'V).trans hUV⟩

private theorem cantorSier_quasiSeparated : QuasiSeparatedSpace CantorSier := by
  let _ := cantor_prespectral
  let B : Set (Set CantorSier) :=
    {S | ∃ n : ℕ, ∃ U : Set (ℕ → Bool), IsOpen U ∧ IsCompact U ∧
      ∃ V : Set Prop, IsOpen V ∧ S = ({n} : Set ℕ) ×ˢ (U ×ˢ V)} ∪ {∅}
  refine quasiSeparatedSpace_of_compact_basis B
    (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) ?_ ?_
  · rintro S (⟨n, U, hUo, -, V, hVo, rfl⟩ | rfl)
    · exact (isOpen_discrete {n}).prod (hUo.prod hVo)
    · exact isOpen_empty
  · rintro ⟨n, f, p⟩ W hmem hW
    obtain ⟨U1, W1, hU1, hW1, hn, hfp, hsub1⟩ := isOpen_prod_iff.1 hW n (f, p) hmem
    obtain ⟨U2, V2, hU2, hV2, hf, hp, hsub2⟩ := isOpen_prod_iff.1 hW1 f p hfp
    obtain ⟨U', ⟨hU'o, hU'c⟩, hf', hU'U⟩ :=
      (PrespectralSpace.isTopologicalBasis (X := ℕ → Bool)).exists_subset_of_mem_open hf hU2
    refine ⟨({n} : Set ℕ) ×ˢ (U' ×ˢ V2),
      Or.inl ⟨n, U', hU'o, hU'c, V2, hV2, rfl⟩, ⟨rfl, hf', hp⟩, ?_⟩
    rintro ⟨m, g, q⟩ ⟨hm, hg, hq⟩
    have hm' : m = n := Set.mem_singleton_iff.1 hm
    subst hm'
    exact hsub1 ⟨hn, hsub2 ⟨hU'U hg, hq⟩⟩
  · rintro S (⟨n, U, -, hUc, V, -, rfl⟩ | rfl)
    · exact isCompact_singleton.prod (hUc.prod (Set.toFinite V).isCompact)
    · exact isCompact_empty
  · rintro S (⟨n, U1, hU1o, hU1c, V1, hV1o, rfl⟩ | rfl)
      T (⟨m, U2, hU2o, hU2c, V2, hV2o, rfl⟩ | rfl)
    · by_cases hnm : n = m
      · subst hnm
        left
        refine ⟨n, U1 ∩ U2, hU1o.inter hU2o, hU1c.inter hU2c,
          V1 ∩ V2, hV1o.inter hV2o, ?_⟩
        ext ⟨k, g, q⟩; simp [Set.mem_prod]; tauto
      · right
        ext ⟨k, g, q⟩
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; exact hnm (h1.symm.trans h2)
    · exact Or.inr (Set.inter_empty _)
    · exact Or.inr (Set.empty_inter _)
    · exact Or.inr (Set.empty_inter _)

private theorem cantorProj_isProperMap : IsProperMap cantorProj := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨cantorProj.continuous, ?_, ?_⟩
  · intro F hF
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun ⟨n, f⟩ hnf ↦ ?_
    have hT : (n, f, True) ∈ Fᶜ := fun h ↦ hnf ⟨(n, f, True), h, rfl⟩
    have hF' : (n, f, False) ∈ Fᶜ := fun h ↦ hnf ⟨(n, f, False), h, rfl⟩
    obtain ⟨U1, W1, hU1, hW1, hn1, hfp1, hsub1⟩ :=
      isOpen_prod_iff.1 hF.isOpen_compl n (f, True) hT
    obtain ⟨U1', V1', hU1', -, hf1, hT1, hsub1'⟩ := isOpen_prod_iff.1 hW1 f True hfp1
    obtain ⟨U2, W2, hU2, hW2, hn2, hfp2, hsub2⟩ :=
      isOpen_prod_iff.1 hF.isOpen_compl n (f, False) hF'
    obtain ⟨U2', V2', hU2', -, hf2, hF2, hsub2'⟩ := isOpen_prod_iff.1 hW2 f False hfp2
    refine mem_nhds_iff.2 ⟨({n} : Set ℕ) ×ˢ (U1' ∩ U2'), ?_,
      (isOpen_discrete {n}).prod (hU1'.inter hU2'), ⟨rfl, hf1, hf2⟩⟩
    rintro ⟨m, g⟩ ⟨hm, hg1, hg2⟩ ⟨⟨k, h, p⟩, hpF, hEq⟩
    have h1 : k = m := congrArg Prod.fst hEq
    have h2 : h = g := congrArg Prod.snd hEq
    have hm' : m = n := Set.mem_singleton_iff.1 hm
    subst h1 h2 hm'
    by_cases hp : p
    · exact hsub1 ⟨hn1, hsub1' ⟨hg1, eq_true hp ▸ hT1⟩⟩ hpF
    · exact hsub2 ⟨hn2, hsub2' ⟨hg2, eq_false hp ▸ hF2⟩⟩ hpF
  · intro ⟨n, f⟩
    have hEq : cantorProj ⁻¹' {(n, f)} = {(n, f, True), (n, f, False)} := by
      ext ⟨m, g, p⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, cantorProj,
        ContinuousMap.coe_mk, Prod.mk.injEq]
      by_cases hp : p
      · simp [eq_true hp]
      · simp [eq_false hp]
    rw [hEq]
    exact isCompact_singleton.union isCompact_singleton

/-- Positive witness 2a: genuine HTT 7.3.1.4 properness for the non-qc, non-Hausdorff,
uncountable-target locally coherent proper map `cantorProj`, via all three properness criteria
(`IsProperMap`, `IsUniversallyClosed`, `IsClosedMap` + compact fibers). -/
theorem cantorProj_isProper :
    ¬ CompactSpace CantorSier ∧
      ¬ T2Space CantorSier ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} cantorProj)) := by
  let _ := cantorSier_prespectral
  let _ := cantorSier_quasiSeparated
  exact ⟨cantorSier_not_compact, cantorSier_not_t2,
    isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2
      cantorProj cantorProj_isProperMap⟩

theorem cantorProj_isProper_of_isUniversallyClosed :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} cantorProj)) := by
  let _ := cantorSier_prespectral
  let _ := cantorSier_quasiSeparated
  exact isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isUniversallyClosed
    cantorProj ((isUniversallyClosed_iff_isProperMap (nativeMap cantorProj)).2 cantorProj_isProperMap)

theorem cantorProj_isProper_of_isClosedMap :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} cantorProj)) := by
  let _ := cantorSier_prespectral
  let _ := cantorSier_quasiSeparated
  exact isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isClosedMap_compact_fibers
    cantorProj cantorProj_isProperMap.isClosedMap
    (fun y ↦ cantorProj_isProperMap.isCompact_preimage isCompact_singleton)

/-- Positive witness 2b: unconditional dimension-free non-qc cell-likeness for `cantorProj` via
`isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection`. -/
theorem cantorProj_isToposCellLike :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} cantorProj)) := by
  let _ := cantorSier_prespectral
  let _ := cantorSier_quasiSeparated
  exact isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection
    cantorProj cantorProj_isProperMap
    (fun y ↦ (y.1, y.2, True))
    (fun ⟨n, f, p⟩ ↦ (prod_specializes_iff _ _).2
      ⟨specializes_rfl, (prod_specializes_iff _ _).2 ⟨specializes_rfl, prop_spec p⟩⟩)
    (fun _ ↦ rfl)

/-! ### 3. Negative non-taut contrast (`Option ℕ → PUnit`, `@Yonoha` `#4087#issuecomment-8030113901` §4) -/

/-- `Option ℕ` equipped with the upper-open topology `U = ∅ ∨ none ∈ U`. Every 2-point chart
`{none, some n}` is spectral Sierpiński, and the space is sober, `T0`, prespectral,
quasi-separated, and valuative (`GenerizationsChain`), yet fails `IsTautSpace`. -/
private structure NonTautPoint where
  val : Option ℕ
deriving DecidableEq

private local instance instNonTautTopology : TopologicalSpace NonTautPoint where
  IsOpen s := s = ∅ ∨ (⟨none⟩ : NonTautPoint) ∈ s
  isOpen_univ := Or.inr trivial
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter _)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr ⟨hs, ht⟩
  isOpen_sUnion S hS := by
    by_cases h : (⟨none⟩ : NonTautPoint) ∈ ⋃₀ S
    · exact Or.inr h
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hxs
      rcases hS s hs with rfl | hnone
      · exact hxs
      · exact h ⟨s, hs, hnone⟩

private theorem nonTaut_isCompact_iff {K : Set NonTautPoint} :
    IsCompact K ↔ K.Finite := by
  constructor
  · intro hK
    let U : ℕ → Set NonTautPoint := fun n ↦ {⟨none⟩, ⟨some n⟩}
    have hUo : ∀ n, IsOpen (U n) := fun n ↦ Or.inr (Set.mem_insert _ _)
    have hCov : K ⊆ ⋃ n : ℕ, U n := by
      rintro ⟨none | m⟩ _
      · exact Set.mem_iUnion.2 ⟨0, Set.mem_insert _ _⟩
      · exact Set.mem_iUnion.2 ⟨m, Set.mem_insert_of_mem _ rfl⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hCov
    refine (t.finite_toSet.biUnion fun n _ ↦ Set.toFinite (U n)).subset fun x hx ↦ ?_
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact Set.mem_biUnion hn hxn
  · exact Set.Finite.isCompact

private theorem nonTaut_specializes_iff {x y : NonTautPoint} :
    x ⤳ y ↔ x = ⟨none⟩ ∨ x = y := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    by_cases hx : x = ⟨none⟩
    · exact Or.inl hx
    · right
      have hOpen : IsOpen ({⟨none⟩, y} : Set NonTautPoint) := Or.inr (Set.mem_insert _ _)
      have hxy := h _ hOpen (Set.mem_insert_of_mem _ rfl)
      rcases hxy with h1 | h2
      · exact absurd h1 hx
      · exact h2
  · rintro (rfl | rfl) U hUo hyU
    · rcases hUo with rfl | hnone
      · exact hyU.elim
      · exact hnone
    · exact hyU

private theorem nonTaut_t0 : T0Space NonTautPoint := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have h1 := nonTaut_specializes_iff.1 hxy.specializes
  have h2 := nonTaut_specializes_iff.1 hxy.symm.specializes
  rcases h1 with rfl | rfl
  · rcases h2 with h | h <;> exact h.symm
  · rfl

private theorem nonTaut_quasiSober : QuasiSober NonTautPoint := by
  refine ⟨fun {Z} hZirred hZclosed ↦ ?_⟩
  by_cases hnone : (⟨none⟩ : NonTautPoint) ∈ Z
  · refine ⟨⟨none⟩, Set.Subset.antisymm (hZclosed.closure_subset_iff.2
      (Set.singleton_subset_iff.2 hnone)) fun x _ ↦
      (nonTaut_specializes_iff.2 (Or.inl rfl)).mem_closure⟩
  · obtain ⟨x, hxZ⟩ := hZirred.nonempty
    have hSub : Z ⊆ {x} := by
      intro y hyZ
      by_contra hyx
      have hOy : IsOpen ({⟨none⟩, y} : Set NonTautPoint) := Or.inr (Set.mem_insert _ _)
      have hOx : IsOpen ({⟨none⟩, x} : Set NonTautPoint) := Or.inr (Set.mem_insert _ _)
      obtain ⟨z, hzZ, hz1, hz2⟩ := hZirred.2 _ _ hOx hOy
        ⟨x, hxZ, Set.mem_insert_of_mem _ rfl⟩ ⟨y, hyZ, Set.mem_insert_of_mem _ rfl⟩
      rcases hz1 with rfl | rfl
      · exact hnone hzZ
      · rcases hz2 with h | h
        · exact hnone (h ▸ hzZ)
        · exact hyx h.symm
    refine ⟨x, Set.Subset.antisymm (hZclosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hxZ))
      (hSub.trans subset_closure)⟩

private theorem nonTaut_prespectral : PrespectralSpace NonTautPoint := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
  intro x W hxW hWo
  rcases hWo with rfl | hnone
  · exact hxW.elim
  · refine ⟨{⟨none⟩, x}, ⟨Or.inr (Set.mem_insert _ _), nonTaut_isCompact_iff.2 (Set.toFinite _)⟩,
      Set.mem_insert_of_mem _ rfl, ?_⟩
    rintro y (rfl | rfl)
    · exact hnone
    · exact hxW

private theorem nonTaut_quasiSeparated : QuasiSeparatedSpace NonTautPoint :=
  ⟨fun _ _ _ hUc _ _ ↦ nonTaut_isCompact_iff.2
    ((nonTaut_isCompact_iff.1 hUc).inter_of_left _)⟩

private theorem nonTaut_generizationsChain : GenerizationsChain NonTautPoint := by
  intro x y z hy hz
  rcases nonTaut_specializes_iff.1 hy with rfl | rfl
  · exact Or.inl (nonTaut_specializes_iff.2 (Or.inl rfl))
  · rcases nonTaut_specializes_iff.1 hz with rfl | rfl
    · exact Or.inr (nonTaut_specializes_iff.2 (Or.inl rfl))
    · exact Or.inl specializes_rfl

/-- Negative control 3a: `NonTautPoint` satisfies `T0Space`, `QuasiSober`, `PrespectralSpace`,
`QuasiSeparatedSpace`, and `GenerizationsChain`, yet fails `IsTautSpace` because
`closure {⟨none⟩} = Set.univ` is infinite and hence not compact. -/
theorem nonTaut_not_isTaut :
    T0Space NonTautPoint ∧
      QuasiSober NonTautPoint ∧
      PrespectralSpace NonTautPoint ∧
      QuasiSeparatedSpace NonTautPoint ∧
      ¬ IsTautSpace NonTautPoint := by
  refine ⟨nonTaut_t0, nonTaut_quasiSober, nonTaut_prespectral, nonTaut_quasiSeparated, ?_⟩
  intro hTaut
  have hOpen : IsOpen ({⟨none⟩} : Set NonTautPoint) := Or.inr rfl
  have hComp : IsCompact ({⟨none⟩} : Set NonTautPoint) := isCompact_singleton
  have hCl : IsCompact (closure ({⟨none⟩} : Set NonTautPoint)) := hTaut _ hOpen hComp
  have hEq : closure ({⟨none⟩} : Set NonTautPoint) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (nonTaut_specializes_iff.2 (Or.inl rfl)).mem_closure
  rw [hEq, nonTaut_isCompact_iff] at hCl
  have hInf : (Set.univ : Set NonTautPoint).Infinite :=
    (Set.infinite_univ.image fun _ _ _ _ h ↦ Option.some.inj (congrArg NonTautPoint.val h)).mono
      (Set.subset_univ _)
  exact hInf hCl

/-- Negative control 3b: the separated quotient `projMap _ nonTaut_generizationsChain` of the
non-taut locally spectral valuative space `NonTautPoint` fails `IsProperMap` and
`IsUniversallyClosed`. -/
theorem nonTaut_projMap_not_isProperMap :
    ¬ IsProperMap
      (projMap (@genericExists_of_quasiSober NonTautPoint _ nonTaut_quasiSober)
        nonTaut_generizationsChain) := by
  let _ := nonTaut_t0
  let _ := nonTaut_quasiSober
  intro hp
  let H := @genericExists_of_quasiSober NonTautPoint _ nonTaut_quasiSober
  let q := proj H nonTaut_generizationsChain ⟨none⟩
  have hPre : projMap H nonTaut_generizationsChain ⁻¹' {q} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      (proj_spec H nonTaut_generizationsChain (nonTaut_specializes_iff.2 (Or.inl rfl))).symm
  have hComp : IsCompact (Set.univ : Set NonTautPoint) := by
    rw [← hPre]
    exact hp.isCompact_preimage isCompact_singleton
  rw [nonTaut_isCompact_iff] at hComp
  have hInf : (Set.univ : Set NonTautPoint).Infinite :=
    (Set.infinite_univ.image fun _ _ _ _ h ↦ Option.some.inj (congrArg NonTautPoint.val h)).mono
      (Set.subset_univ _)
  exact hInf hComp

theorem nonTaut_projMap_not_isUniversallyClosed :
    ¬ IsUniversallyClosed
      (nativeMap (projMap (@genericExists_of_quasiSober NonTautPoint _ nonTaut_quasiSober)
        nonTaut_generizationsChain)) := by
  let _ := nonTaut_t0
  let _ := nonTaut_quasiSober
  rw [isUniversallyClosed_iff_isProperMap]
  exact nonTaut_projMap_not_isProperMap

/-! ### 4. Negative non-proper geometric morphism contrast (`discreteToUnitInterval`) -/

private theorem discreteUnitInterval_prespectral : PrespectralSpace DiscreteUnitInterval := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
  intro x W hxW _
  exact ⟨{x}, ⟨isOpen_discrete {x}, isCompact_singleton⟩, rfl, Set.singleton_subset_iff.2 hxW⟩

private theorem discreteUnitInterval_quasiSeparated :
    QuasiSeparatedSpace DiscreteUnitInterval :=
  ⟨fun _ _ _ hUc _ _ ↦ (hUc.finite_of_discrete.inter_of_left _).isCompact⟩

/-- Negative control 4a: `discreteToUnitInterval` is a continuous bijection from a locally
coherent (`PrespectralSpace`, `QuasiSeparatedSpace`) space to compact Hausdorff `unitInterval`
with singleton fibers, yet fails genuine HTT 7.3.1.4 properness (`¬ IsProperGeometricMorphism`). -/
theorem discreteToUnitInterval_not_isProperGeometricMorphism :
    PrespectralSpace DiscreteUnitInterval ∧
      QuasiSeparatedSpace DiscreteUnitInterval ∧
      ¬ IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) :=
  ⟨discreteUnitInterval_prespectral, discreteUnitInterval_quasiSeparated, fun h ↦
    not_hasFullyFaithfulInverseImage_discreteToUnitInterval
      ((isToposCellLike_iff_hasFiberwiseTrivialShape hasCoveringDimLE_one_unitInterval h).2
        hasFiberwiseTrivialShape_discreteToUnitInterval).2⟩

/-- Negative control 4b: consequently `discreteToUnitInterval` fails `IsToposCellLike
IsProperGeometricMorphism` and `IsProperMap`. -/
theorem discreteToUnitInterval_not_isToposCellLike :
    ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) := fun h ↦
  discreteToUnitInterval_not_isProperGeometricMorphism.2.2 h.1

theorem discreteToUnitInterval_not_isProperMap :
    ¬ IsProperMap discreteToUnitInterval := by
  let _ := discreteUnitInterval_prespectral
  let _ := discreteUnitInterval_quasiSeparated
  intro hp
  exact discreteToUnitInterval_not_isProperGeometricMorphism.2.2
    (isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2
      discreteToUnitInterval hp)

end

end TautSpectralValuativePropernessExamples
