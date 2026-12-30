module

import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.CellLikeSheafMaps
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.TautSpectralValuativeFullFaithfulness

/-!
# Moving witnesses and negative controls for `TautSpectralValuativeFullFaithfulness`

Exercises the exported theorems of
`HigherToposTheory.Chapter7.TautSpectralValuativeFullFaithfulness` (toward HTT Remark `7.3.6.13`,
Hub `#5382`, `#4087`) with narrow imports only (never `import HigherToposTheory`):

1. **Non-quasi-compact taut locally spectral valuative witness (`ℕ × Prop → ℕ`)**:
   Countable disjoint union of Sierpiński spaces mapping to discrete `ℕ`. Proves
   `¬ CompactSpace (ℕ × Prop)` and `¬ T2Space (ℕ × Prop)`, exhibits the countable open
   `SpectralSpace` chart cover, identifies the separated quotient homeomorphically with `ℕ`,
   and invokes `isCofinal_op_compactOpenImageInOpen` on the nontrivial open `{n | 1 ≤ n}`,
   `isFullyFaithful_sheafPullback_ulift_of_isProperMap`,
   `isToposCellLikeMap_of_isProperMap_genericSection`,
   `isToposCellLikeMap_tautLocallySpectralValuative`, and
   `isFullyFaithful_sheafPullback_tautLocallySpectralValuative`.
2. **Dimension-free & non-quasi-compact Hilbert-cube witnesses (`AdicInterval → I` and
   `ℕ × (ℕ → AdicInterval) → ℕ × (ℕ → I)`)**:
   Constructs the adic closed unit interval `AdicInterval` (rank-1 generic points `mid t` and
   rank-2 specializations `left t` for `0 < t`, `right t` for `t < 1` with compact-open interval
   basis `Icc (mid a) (mid b)`). Proves `SpectralSpace AdicInterval`, `GenerizationsChain
   AdicInterval`, `¬ T2Space AdicInterval`, and `¬ HasCoveringDimLE unitInterval 0`, then invokes
   the dimension-free theorems `isToposCellLike_spectralValuativeQuotient` and
   `isToposCellLike_of_separating_surjective_t2_dimensionFree` with no `HasCoveringDimLE` input.
   Then passes to the countable product `ℕ → AdicInterval → ℕ → unitInterval` (Hilbert cube) and
   its non-quasi-compact disjoint union `ℕ × (ℕ → AdicInterval) → ℕ × (ℕ → unitInterval)`,
   proving `¬ CompactSpace`, `QuasiSeparatedSpace`, `PrespectralSpace`, `IsProperMap`, and a
   fiberwise generic section, and invoking `isFullyFaithful_sheafPullback_ulift_of_isProperMap`
   and `isToposCellLikeMap_of_isProperMap_genericSection`.
3. **Negative non-taut contrast (`Option ℕ → PUnit`)**:
   Following `Yonoha` (`#4087#issuecomment-8030113901`, §4), equips `Option ℕ` with the upper-open
   topology (`s = ∅ ∨ none ∈ s`). Every 2-point chart `{none, some n}` is spectral Sierpiński,
   and `Option ℕ` satisfies `QuasiSeparatedSpace`, `PrespectralSpace`, `T0Space`, `QuasiSober`,
   and `GenerizationsChain`, with generic section `η () = none` onto `PUnit`. Yet tautness fails:
   `closure {none} = Set.univ` is not compact (`¬ CompactSpace`), `const ()` fails `IsProperMap`,
   and no compact open covers the fiber `const () ⁻¹' {()}`.
4. **Negative non-valuative / missing-generic-section contrast (`Bool → PUnit`)**:
   Discrete `Bool` is a compact `SpectralSpace` and `const () : C(Bool, PUnit)` is `IsProperMap`
   and surjective onto compact Hausdorff `PUnit`, yet admits no fiberwise generic section
   `η : PUnit → Bool` with `∀ x, η (p x) ⤳ x`, and genuinely fails
   `SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap (const ())))`.

## Attribution

- The non-qc disjoint-union positive witness and the non-taut `Option ℕ → PUnit` negative
  contrast follow `Yonoha` on Hub `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8030113901`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8165738991`).
-/

open Set TopologicalSpace Topology CategoryTheory SSet TopCat
open HigherToposTheory
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.TautSpectralValuativeFullFaithfulness
open scoped unitInterval

namespace TautSpectralValuativeFullFaithfulnessExamples

noncomputable section

/-! ### Shared helper: `QuasiSeparatedSpace` from a compact-open basis closed under binary intersections -/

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

/-! ### 1. Non-quasi-compact taut locally spectral valuative witness (`ℕ × Prop → ℕ`) -/

private theorem sier_spec (p : Prop) : True ⤳ p := by
  by_cases h : p
  · rw [eq_true h]
  · rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private local instance instT0Prop : T0Space Prop :=
  (t0Space_iff_inseparable _).mpr fun x y h ↦ by
    have z := (inseparable_iff_forall_isOpen.mp h) _ isOpen_singleton_true
    simpa using z

private abbrev NatSier : Type := ℕ × Prop

private theorem natSier_spec_iff (x y : NatSier) : x ⤳ y ↔ x.1 = y.1 ∧ x.2 ⤳ y.2 := by
  rw [specializes_iff_mem_closure, ← Set.singleton_prod_singleton, closure_prod_eq,
    Set.mem_prod, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
    specializes_iff_eq]

private theorem natSier_chain : GenerizationsChain NatSier := by
  intro x a b ha hb
  rw [natSier_spec_iff] at ha hb
  have hab : a.1 = b.1 := ha.1.trans hb.1.symm
  by_cases h : a.2
  · left
    exact (natSier_spec_iff a b).mpr ⟨hab, eq_true h ▸ sier_spec b.2⟩
  · right
    rw [natSier_spec_iff]
    refine ⟨hab.symm, ?_⟩
    rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private def natSierChart (n : ℕ) : Opens NatSier where
  carrier := ({n} : Set ℕ) ×ˢ Set.univ
  is_open' := (isOpen_discrete _).prod isOpen_univ

private theorem natSierChart_cover : (⋃ n : ℕ, (natSierChart n : Set NatSier)) = Set.univ := by
  ext ⟨n, p⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨n, rfl, trivial⟩

private theorem natSierChart_spectral (n : ℕ) : SpectralSpace (natSierChart n) := by
  have hFin : Finite (natSierChart n) := by
    refine Finite.of_injective (fun x : natSierChart n ↦ x.1.2) fun a b hab ↦ ?_
    apply Subtype.ext
    exact Prod.ext (a.2.1.trans b.2.1.symm) hab
  have hSober : QuasiSober (natSierChart n) := by
    refine ⟨fun {s} hs hsc ↦ ?_⟩
    by_cases ht : (⟨(n, True), rfl, trivial⟩ : natSierChart n) ∈ s
    · refine ⟨⟨(n, True), rfl, trivial⟩, ?_⟩
      apply le_antisymm (closure_minimal (singleton_subset_iff.mpr ht) hsc)
      intro x _
      have hspec : (⟨(n, True), rfl, trivial⟩ : natSierChart n) ⤳ x :=
        (subtype_specializes_iff _ _).mpr ((natSier_spec_iff _ _).mpr ⟨x.2.1.symm, sier_spec x.1.2⟩)
      exact hspec.mem_closure
    · obtain ⟨x, hx⟩ := hs.nonempty
      have hf : (⟨(n, False), rfl, trivial⟩ : natSierChart n) ∈ s := by
        by_cases hp : x.1.2
        · have hEq : x = ⟨(n, True), rfl, trivial⟩ :=
            Subtype.ext (Prod.ext x.2.1 (eq_true hp))
          exact False.elim (ht (hEq ▸ hx))
        · have hEq : x = ⟨(n, False), rfl, trivial⟩ :=
            Subtype.ext (Prod.ext x.2.1 (eq_false hp))
          exact hEq ▸ hx
      refine ⟨⟨(n, False), rfl, trivial⟩, ?_⟩
      apply le_antisymm (closure_minimal (singleton_subset_iff.mpr hf) hsc)
      intro y hy
      by_cases hp : y.1.2
      · have hEq : y = ⟨(n, True), rfl, trivial⟩ :=
          Subtype.ext (Prod.ext y.2.1 (eq_true hp))
        exact False.elim (ht (hEq ▸ hy))
      · have hEq : y = ⟨(n, False), rfl, trivial⟩ :=
          Subtype.ext (Prod.ext y.2.1 (eq_false hp))
        rw [hEq]
        exact subset_closure (mem_singleton _)
  exact
    { toT0Space := inferInstance
      toCompactSpace := Finite.compactSpace
      toQuasiSober := hSober
      toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
      toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
        TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact }

private theorem natSier_not_compact : ¬ CompactSpace NatSier := by
  intro hc
  have hNat : CompactSpace ℕ :=
    isCompact_univ_iff.mp (by
      have h := (isCompact_univ (X := NatSier)).image continuous_fst
      have hr : Prod.fst '' (Set.univ : Set NatSier) = Set.univ := by
        ext n; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(n, True), trivial, rfl⟩⟩
      rwa [hr] at h)
  have hFin : Finite ℕ := finite_of_compact_of_discrete
  exact not_finite ℕ

private theorem natSier_not_t2 : ¬ T2Space NatSier := by
  intro hT2
  have hEq : ((0 : ℕ), True) = ((0 : ℕ), False) :=
    ((natSier_spec_iff (0, True) (0, False)).mpr ⟨rfl, sier_spec False⟩).eq
  exact true_ne_false (congrArg Prod.snd hEq)

private theorem natSier_quasiSeparated : QuasiSeparatedSpace NatSier := by
  refine ⟨fun U V _ hUc _ hVc ↦ ?_⟩
  have hFinU : (Prod.fst '' U).Finite := (hUc.image continuous_fst).finite_of_discrete
  have hFinSub : (U ∩ V).Finite := by
    refine (hFinU.prod (Set.toFinite (Set.univ : Set Prop))).subset ?_
    rintro ⟨n, p⟩ ⟨hxU, _⟩
    exact ⟨⟨(n, p), hxU, rfl⟩, trivial⟩
  exact hFinSub.isCompact

private theorem natSier_isProperMap_fst : IsProperMap (ContinuousMap.fst : C(NatSier, ℕ)) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_fst, ?_, fun n ↦ ?_⟩
  · intro F _
    exact isClosed_discrete _
  · have hEq : (ContinuousMap.fst : C(NatSier, ℕ)) ⁻¹' {n} = ({n} : Set ℕ) ×ˢ Set.univ := by
      ext ⟨m, p⟩; simp
    rw [hEq]
    exact ((Set.finite_singleton n).prod (Set.toFinite (Set.univ : Set Prop))).isCompact

/-- **Non-quasi-compact positive witness (`ℕ × Prop → ℕ`).**
1. `NatSier = ℕ × Prop` is non-compact (`¬ CompactSpace`) and non-Hausdorff (`¬ T2Space`), yet
   quasi-separated and covered by open `SpectralSpace` charts `natSierChart n`.
2. `g : I_O → J_O` for `Prod.fst` on the nontrivial open `O = {n | 1 ≤ n}` satisfies
   `isCofinal_op_compactOpenImageInOpen`.
3. `isToposCellLikeMap_of_isProperMap_genericSection` and
   `isFullyFaithful_sheafPullback_ulift_of_isProperMap` prove `Prod.fst` has fully faithful
   inverse image `p^*` without quasi-compactness.
4. `isToposCellLikeMap_tautLocallySpectralValuative` and
   `isFullyFaithful_sheafPullback_tautLocallySpectralValuative` prove the intrinsic separated
   quotient `projMap` of `NatSier` is a topos cell-like map with fully faithful `p^*`. -/
example :
    ¬ CompactSpace NatSier ∧
      ¬ T2Space NatSier ∧
      let _ := natSier_quasiSeparated
      let _ := prespectralSpace_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral
      let O : Opens ℕ := ⟨{n : ℕ | 1 ≤ n}, isOpen_discrete _⟩
      IsCofinal (SSet.opFunctor.map
        (nerveMap (compactOpenImageInOpen (nativeMap (ContinuousMap.fst : C(NatSier, ℕ))) O).monotone.functor.op)) ∧
      IsToposCellLikeMap (ContinuousMap.fst : C(NatSier, ℕ)) ∧
      SimplicialMap.IsFullyFaithful
        (sheafPullback (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(NatSier, ℕ)))) ∧
      IsToposCellLikeMap (projMap (@genericExists_of_quasiSober NatSier _
        (quasiSober_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral))
        natSier_chain) := by
  let _ := natSier_quasiSeparated
  let _ := prespectralSpace_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral
  let _ := t0Space_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral
  let _ := quasiSober_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral
  let H := @genericExists_of_quasiSober NatSier _
    (quasiSober_of_open_spectral_cover natSierChart natSierChart_cover natSierChart_spectral)
  let O : Opens ℕ := ⟨{n : ℕ | 1 ≤ n}, isOpen_discrete _⟩
  let pFst : C(NatSier, ℕ) := ContinuousMap.fst
  have hCof : IsCofinal (SSet.opFunctor.map
      (nerveMap (compactOpenImageInOpen (nativeMap pFst) O).monotone.functor.op)) :=
    isCofinal_op_compactOpenImageInOpen (nativeMap pFst)
      (fun _ hK ↦ natSier_isProperMap_fst.isCompact_preimage hK)
      (fun n ↦ ⟨(n, True), rfl⟩) O
  have hCellFst : IsToposCellLikeMap pFst :=
    isToposCellLikeMap_of_isProperMap_genericSection pFst natSier_isProperMap_fst
      (fun n ↦ (n, True))
      (fun x ↦ (natSier_spec_iff (x.1, True) x).mpr ⟨rfl, sier_spec x.2⟩)
      (fun _ ↦ rfl)
  -- Identify `Space H natSier_chain` homeomorphically with discrete `ℕ`.
  let toNat : C(Space H natSier_chain, ℕ) := lift H natSier_chain pFst
  let fromNat : C(ℕ, Space H natSier_chain) :=
    ⟨fun n ↦ proj H natSier_chain (n, True), continuous_of_discreteTopology⟩
  let hHomeo : Space H natSier_chain ≃ₜ ℕ :=
    { toFun := toNat
      invFun := fromNat
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := proj_surj H natSier_chain q
        exact proj_spec H natSier_chain
          ((natSier_spec_iff (x.1, True) x).mpr ⟨rfl, sier_spec x.2⟩)
      right_inv := fun _ ↦ rfl
      continuous_toFun := toNat.continuous
      continuous_invFun := fromNat.continuous }
  have hT2Q : T2Space (Space H natSier_chain) :=
    T2Space.of_injective_continuous hHomeo.injective hHomeo.continuous
  have hLCQ : LocallyCompactSpace (Space H natSier_chain) :=
    hHomeo.isOpenEmbedding.locallyCompactSpace
  have hProperQ : IsProperMap (projMap H natSier_chain) := by
    have hComp : (projMap H natSier_chain : NatSier → Space H natSier_chain) =
        hHomeo.symm ∘ pFst := by
      ext x
      exact (proj_spec H natSier_chain
        ((natSier_spec_iff (x.1, True) x).mpr ⟨rfl, sier_spec x.2⟩)).symm
    rw [hComp]
    exact hHomeo.symm.isProperMap.comp natSier_isProperMap_fst
  have hCellQ := isToposCellLikeMap_tautLocallySpectralValuative
    natSierChart natSierChart_cover natSierChart_spectral natSier_chain hT2Q hLCQ hProperQ
  exact ⟨natSier_not_compact, natSier_not_t2, hCof, hCellFst, hCellFst.2, hCellQ⟩

/-! ### 2. Dimension-free & non-quasi-compact Hilbert-cube witnesses (`AdicInterval`) -/

/-- Branch sign for the adic closed unit interval: `neg` (`t - ε`), `zero` (rank-1 generic `t`),
`pos` (`t + ε`). -/
private inductive AdicSign : Type
  | neg | zero | pos
  deriving DecidableEq

private def AdicSign.toFin : AdicSign → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

private local instance instLinearOrderAdicSign : LinearOrder AdicSign :=
  LinearOrder.lift' AdicSign.toFin (fun a b h ↦ by cases a <;> cases b <;> simp [AdicSign.toFin] at h <;> rfl)

private theorem adicSign_neg_le_zero : AdicSign.neg ≤ AdicSign.zero := by decide
private theorem adicSign_zero_le_pos : AdicSign.zero ≤ AdicSign.pos := by decide
private theorem adicSign_not_zero_le_neg : ¬ AdicSign.zero ≤ AdicSign.neg := by decide
private theorem adicSign_not_pos_le_zero : ¬ AdicSign.pos ≤ AdicSign.zero := by decide

/-- The adic closed unit interval: rank-1 generic points `(t, zero)` for `t ∈ [0, 1]` together
with rank-2 specializations `(t, neg)` for `0 < t` and `(t, pos)` for `t < 1`. -/
private abbrev AdicInterval : Type :=
  {p : unitInterval ×ₗ AdicSign // (p.1 = 0 → p.2 ≠ .neg) ∧ (p.1 = 1 → p.2 ≠ .pos)}

private def adicMid (t : unitInterval) : AdicInterval :=
  ⟨(t, .zero), fun _ h ↦ AdicSign.noConfusion h, fun _ h ↦ AdicSign.noConfusion h⟩

private def adicLeft (t : unitInterval) (ht : (0 : unitInterval) < t) : AdicInterval :=
  ⟨(t, .neg), fun h _ ↦ (ne_of_gt ht) h, fun _ h ↦ AdicSign.noConfusion h⟩

private def adicRight (t : unitInterval) (ht : t < (1 : unitInterval)) : AdicInterval :=
  ⟨(t, .pos), fun _ h ↦ AdicSign.noConfusion h, fun h _ ↦ (ne_of_lt ht) h⟩

private def adicBasis : Set (Set AdicInterval) :=
  {s | s = ∅ ∨ ∃ a b : unitInterval, s = Set.Icc (adicMid a) (adicMid b)}

private local instance instTopAdicInterval : TopologicalSpace AdicInterval :=
  TopologicalSpace.generateFrom adicBasis

private theorem adic_le_iff (x y : AdicInterval) :
    x ≤ y ↔ x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2 ≤ y.1.2) :=
  Prod.Lex.le_iff

private theorem adicMid_le_iff (a b : unitInterval) : adicMid a ≤ adicMid b ↔ a ≤ b := by
  rw [adic_le_iff]
  change a < b ∨ (a = b ∧ AdicSign.zero ≤ AdicSign.zero) ↔ a ≤ b
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact le_of_lt h
    · exact le_rfl
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, le_rfl⟩

private theorem adicBasis_inter {s t : Set AdicInterval} (hs : s ∈ adicBasis) (ht : t ∈ adicBasis) :
    s ∩ t ∈ adicBasis := by
  rcases hs with rfl | ⟨a₁, b₁, rfl⟩
  · exact Or.inl (Set.empty_inter _)
  · rcases ht with rfl | ⟨a₂, b₂, rfl⟩
    · exact Or.inl (Set.inter_empty _)
    · right
      refine ⟨a₁ ⊔ a₂, b₁ ⊓ b₂, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc]
      have hsup : adicMid (a₁ ⊔ a₂) = adicMid a₁ ⊔ adicMid a₂ := by
        rcases le_total a₁ a₂ with h | h
        · rw [sup_eq_right.mpr h, sup_eq_right.mpr ((adicMid_le_iff _ _).2 h)]
        · rw [sup_eq_left.mpr h, sup_eq_left.mpr ((adicMid_le_iff _ _).2 h)]
      have hinf : adicMid (b₁ ⊓ b₂) = adicMid b₁ ⊓ adicMid b₂ := by
        rcases le_total b₁ b₂ with h | h
        · rw [inf_eq_left.mpr h, inf_eq_left.mpr ((adicMid_le_iff _ _).2 h)]
        · rw [inf_eq_right.mpr h, inf_eq_right.mpr ((adicMid_le_iff _ _).2 h)]
      rw [hsup, hinf, sup_le_iff, le_inf_iff]
      tauto

private theorem adic_mem_Icc_zero_one (x : AdicInterval) :
    x ∈ Set.Icc (adicMid 0) (adicMid 1) := by
  constructor
  · rw [adic_le_iff]
    rcases lt_or_eq_of_le (unitInterval.nonneg' (t := x.1.1)) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hne : x.1.2 ≠ .neg := x.2.1 heq.symm
      cases hs : x.1.2
      · exact False.elim (hne hs)
      · exact le_rfl
      · exact adicSign_zero_le_pos
  · rw [adic_le_iff]
    rcases lt_or_eq_of_le (unitInterval.le_one' (t := x.1.1)) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hne : x.1.2 ≠ .pos := x.2.2 heq
      cases hs : x.1.2
      · exact adicSign_neg_le_zero
      · exact le_rfl
      · exact False.elim (hne hs)

private theorem isTopologicalBasis_adicBasis : IsTopologicalBasis adicBasis := by
  refine IsTopologicalBasis.mk (fun s hs t ht x hx ↦ ⟨s ∩ t, adicBasis_inter hs ht, hx, le_rfl⟩) ?_ rfl
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  exact ⟨Set.Icc (adicMid 0) (adicMid 1), Or.inr ⟨0, 1, rfl⟩, adic_mem_Icc_zero_one x⟩

private theorem isCompact_adicIcc (a b : unitInterval) :
    IsCompact (Set.Icc (adicMid a) (adicMid b)) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  by_cases hab : a ≤ b
  · let S : Set unitInterval :=
      {t : unitInterval | a ≤ t ∧ t ≤ b ∧
        ∃ F : Finset ι, Set.Icc (adicMid a) (adicMid t) ⊆ ⋃ i ∈ F, U i}
    have haS : a ∈ S := by
      have haMem : adicMid a ∈ ⋃ i, U i :=
        hUcov ⟨le_rfl, (adicMid_le_iff a b).2 hab⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp haMem
      refine ⟨le_rfl, hab, {i}, fun x hx ↦ ?_⟩
      have hxa : x = adicMid a := le_antisymm hx.2 hx.1
      rw [hxa]
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi⟩
    have hSbd : BddAbove S := ⟨b, fun t ht ↦ ht.2.1⟩
    let c : unitInterval := sSup S
    have hac : a ≤ c := le_csSup hSbd haS
    have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun t ht ↦ ht.2.1
    have hcS : c ∈ S := by
      rcases eq_or_lt_of_le hac with hEq | haclt
      · exact hEq ▸ haS
      · have hLeftMem : adicLeft c ((unitInterval.nonneg' (t := a)).trans_lt haclt) ∈
            Set.Icc (adicMid a) (adicMid b) := by
          refine ⟨(adic_le_iff _ _).2 (Or.inl haclt), (adic_le_iff _ _).2 ?_⟩
          rcases lt_or_eq_of_le hcb with hlt | hEq
          · exact Or.inl hlt
          · exact Or.inr ⟨hEq, adicSign_neg_le_zero⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hUcov hLeftMem)
        obtain ⟨B, hB, hLeftB, hBU⟩ :=
          isTopologicalBasis_adicBasis.exists_subset_of_mem_open hj (hUo j)
        rcases hB with rfl | ⟨aj, bj, rfl⟩
        · exact False.elim hLeftB
        have hajc : aj < c := by
          have h1 := (adic_le_iff _ _).1 hLeftB.1
          rcases h1 with hlt | ⟨_, hle⟩
          · exact hlt
          · exact False.elim (adicSign_not_zero_le_neg hle)
        have hcbj : c ≤ bj := by
          have h2 := (adic_le_iff _ _).1 hLeftB.2
          rcases h2 with hlt | ⟨hEq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq hEq
        obtain ⟨t, htS, hajt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hajc
        obtain ⟨F, hF⟩ := htS.2.2
        classical
        refine ⟨hac, hcb, insert j F, fun x hx ↦ ?_⟩
        rcases le_total x (adicMid t) with hxt | htx
        · have hxF := hF ⟨hx.1, hxt⟩
          obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp hxF
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hiF, hxi⟩
        · refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self j F, hBU ⟨?_, ?_⟩⟩
          · exact ((adicMid_le_iff aj t).2 (le_of_lt hajt)).trans htx
          · exact hx.2.trans ((adicMid_le_iff c bj).2 hcbj)
    have hceq : c = b := by
      by_contra hne
      have hcblt : c < b := lt_of_le_of_ne hcb hne
      have hRightMem : adicRight c (hcblt.trans_le (unitInterval.le_one' (t := b))) ∈
          Set.Icc (adicMid a) (adicMid b) := by
        refine ⟨(adic_le_iff _ _).2 ?_, (adic_le_iff _ _).2 (Or.inl hcblt)⟩
        rcases lt_or_eq_of_le hac with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, adicSign_zero_le_pos⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hUcov hRightMem)
      obtain ⟨B, hB, hRightB, hBU⟩ :=
        isTopologicalBasis_adicBasis.exists_subset_of_mem_open hk (hUo k)
      rcases hB with rfl | ⟨ak, bk, rfl⟩
      · exact False.elim hRightB
      have hakc : ak ≤ c := by
        have h1 := (adic_le_iff _ _).1 hRightB.1
        rcases h1 with hlt | ⟨hEq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq hEq
      have hcbk : c < bk := by
        have h2 := (adic_le_iff _ _).1 hRightB.2
        rcases h2 with hlt | ⟨_, hle⟩
        · exact hlt
        · exact False.elim (adicSign_not_pos_le_zero hle)
      let d : unitInterval := b ⊓ bk
      have hcd : c < d := lt_min hcblt hcbk
      have hdS : d ∈ S := by
        obtain ⟨F, hF⟩ := hcS.2.2
        classical
        refine ⟨hac.trans (le_of_lt hcd), min_le_left b bk, insert k F, fun x hx ↦ ?_⟩
        rcases le_total x (adicMid c) with hxc | hcx
        · obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF ⟨hx.1, hxc⟩)
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hiF, hxi⟩
        · refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_insert_self k F, hBU ⟨?_, ?_⟩⟩
          · exact ((adicMid_le_iff ak c).2 hakc).trans hcx
          · exact hx.2.trans ((adicMid_le_iff d bk).2 (min_le_right b bk))
      exact not_lt_of_ge (le_csSup hSbd hdS) hcd
    rw [hceq] at hcS
    exact hcS.2.2
  · refine ⟨∅, fun x hx ↦ ?_⟩
    exact False.elim (hab ((adicMid_le_iff a b).1 (hx.1.trans hx.2)))

private theorem adicBasis_isCompact {s : Set AdicInterval} (hs : s ∈ adicBasis) : IsCompact s := by
  rcases hs with rfl | ⟨a, b, rfl⟩
  · exact isCompact_empty
  · exact isCompact_adicIcc a b

private local instance instCompactAdicInterval : CompactSpace AdicInterval := by
  refine ⟨?_⟩
  have hUniv : (Set.univ : Set AdicInterval) = Set.Icc (adicMid 0) (adicMid 1) := by
    ext x
    exact ⟨fun _ ↦ adic_mem_Icc_zero_one x, fun _ ↦ trivial⟩
  rw [hUniv]
  exact isCompact_adicIcc 0 1

private local instance instPrespectralAdicInterval : PrespectralSpace AdicInterval :=
  PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_adicBasis fun _ hs ↦ adicBasis_isCompact hs

private local instance instQuasiSepAdicInterval : QuasiSeparatedSpace AdicInterval :=
  quasiSeparatedSpace_of_compact_basis adicBasis isTopologicalBasis_adicBasis
    (fun _ hs ↦ adicBasis_isCompact hs) (fun _ hs _ ht ↦ adicBasis_inter hs ht)

private theorem adicMid_spec (x : AdicInterval) : adicMid x.1.1 ⤳ x := by
  rw [specializes_iff_forall_open]
  intro U hUo hxU
  obtain ⟨B, hB, hxB, hBU⟩ := isTopologicalBasis_adicBasis.exists_subset_of_mem_open hxU hUo
  rcases hB with rfl | ⟨a, b, rfl⟩
  · exact False.elim hxB
  apply hBU
  refine ⟨?_, ?_⟩
  · have h1 := (adic_le_iff _ _).1 hxB.1
    exact (adicMid_le_iff a x.1.1).2 (h1.elim le_of_lt fun h ↦ le_of_eq h.1)
  · have h2 := (adic_le_iff _ _).1 hxB.2
    exact (adicMid_le_iff x.1.1 b).2 (h2.elim le_of_lt fun h ↦ le_of_eq h.1)

private theorem adic_spec_iff (x y : AdicInterval) :
    x ⤳ y ↔ x = y ∨ (x.1.1 = y.1.1 ∧ x.1.2 = .zero) := by
  constructor
  · intro hxy
    have ht : x.1.1 = y.1.1 := by
      rcases lt_trichotomy x.1.1 y.1.1 with hlt | heq | hgt
      · obtain ⟨m, hxm, hmy⟩ := exists_between hlt
        have hyMem : y ∈ Set.Icc (adicMid m) (adicMid 1) :=
          ⟨(adic_le_iff _ _).2 (Or.inl hmy), (adic_mem_Icc_zero_one y).2⟩
        have hxMem : x ∈ Set.Icc (adicMid m) (adicMid 1) :=
          hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨m, 1, rfl⟩)) hyMem
        have h1 := (adic_le_iff _ _).1 hxMem.1
        have hmx : m ≤ x.1.1 := h1.elim le_of_lt fun h ↦ le_of_eq h.1
        exact False.elim ((not_lt_of_ge hmx) hxm)
      · exact heq
      · obtain ⟨m, hym, hmx⟩ := exists_between hgt
        have hyMem : y ∈ Set.Icc (adicMid 0) (adicMid m) :=
          ⟨(adic_mem_Icc_zero_one y).1, (adic_le_iff _ _).2 (Or.inl hym)⟩
        have hxMem : x ∈ Set.Icc (adicMid 0) (adicMid m) :=
          hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, m, rfl⟩)) hyMem
        have h2 := (adic_le_iff _ _).1 hxMem.2
        have hxm : x.1.1 ≤ m := h2.elim le_of_lt fun h ↦ le_of_eq h.1
        exact False.elim ((not_lt_of_ge hxm) hmx)
    rcases x with ⟨⟨tx, sx⟩, hx⟩
    rcases y with ⟨⟨ty, sy⟩, hy⟩
    dsimp only at ht
    subst ht
    cases sx with
    | zero => exact Or.inr ⟨rfl, rfl⟩
    | neg =>
      cases sy with
      | neg => exact Or.inl rfl
      | zero =>
        have hyMem : (⟨(tx, .zero), hy⟩ : AdicInterval) ∈ Set.Icc (adicMid tx) (adicMid 1) :=
          ⟨le_rfl, (adic_mem_Icc_zero_one _).2⟩
        have hxMem := hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨tx, 1, rfl⟩)) hyMem
        have h1 := (adic_le_iff _ _).1 hxMem.1
        exact False.elim (h1.elim (lt_irrefl tx) fun h ↦ adicSign_not_zero_le_neg h.2)
      | pos =>
        have hyMem : (⟨(tx, .pos), hy⟩ : AdicInterval) ∈ Set.Icc (adicMid tx) (adicMid 1) :=
          ⟨(adic_le_iff _ _).2 (Or.inr ⟨rfl, adicSign_zero_le_pos⟩), (adic_mem_Icc_zero_one _).2⟩
        have hxMem := hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨tx, 1, rfl⟩)) hyMem
        have h1 := (adic_le_iff _ _).1 hxMem.1
        exact False.elim (h1.elim (lt_irrefl tx) fun h ↦ adicSign_not_zero_le_neg h.2)
    | pos =>
      cases sy with
      | pos => exact Or.inl rfl
      | zero =>
        have hyMem : (⟨(tx, .zero), hy⟩ : AdicInterval) ∈ Set.Icc (adicMid 0) (adicMid tx) :=
          ⟨(adic_mem_Icc_zero_one _).1, le_rfl⟩
        have hxMem := hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, tx, rfl⟩)) hyMem
        have h2 := (adic_le_iff _ _).1 hxMem.2
        exact False.elim (h2.elim (lt_irrefl tx) fun h ↦ adicSign_not_pos_le_zero h.2)
      | neg =>
        have hyMem : (⟨(tx, .neg), hy⟩ : AdicInterval) ∈ Set.Icc (adicMid 0) (adicMid tx) :=
          ⟨(adic_mem_Icc_zero_one _).1, (adic_le_iff _ _).2 (Or.inr ⟨rfl, adicSign_neg_le_zero⟩)⟩
        have hxMem := hxy.mem_open (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, tx, rfl⟩)) hyMem
        have h2 := (adic_le_iff _ _).1 hxMem.2
        exact False.elim (h2.elim (lt_irrefl tx) fun h ↦ adicSign_not_pos_le_zero h.2)
  · rintro (rfl | ⟨ht, hs⟩)
    · exact specializes_rfl
    · have hx : x = adicMid y.1.1 := Subtype.ext (Prod.ext ht hs)
      rw [hx]
      exact adicMid_spec y

private local instance instT0AdicInterval : T0Space AdicInterval := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have h1 := (adic_spec_iff x y).1 hxy.specializes
  have h2 := (adic_spec_iff y x).1 hxy.symm.specializes
  rcases h1 with rfl | ⟨ht, hsx⟩
  · rfl
  · rcases h2 with rfl | ⟨_, hsy⟩
    · rfl
    · exact Subtype.ext (Prod.ext ht (hsx.trans hsy.symm))

private theorem adic_chain : GenerizationsChain AdicInterval := by
  intro x a b ha hb
  rcases (adic_spec_iff a x).1 ha with rfl | ⟨hta, hsa⟩
  · exact Or.inr hb
  · rcases (adic_spec_iff b x).1 hb with rfl | ⟨htb, hsb⟩
    · exact Or.inl ha
    · left
      exact (adic_spec_iff a b).2 (Or.inr ⟨hta.trans htb.symm, hsa⟩)

private theorem adic_sober : QuasiSober AdicInterval := by
  refine ⟨fun {Z} hZirred hZclosed ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hZirred.nonempty
  have hSame : ∀ y ∈ Z, y.1.1 = x₀.1.1 := by
    intro y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m₁, hym₁, hm₁x⟩ := exists_between hlt
      obtain ⟨m₂, hm₁₂, hm₂x⟩ := exists_between hm₁x
      have hMeet := hZirred.2 (Set.Icc (adicMid 0) (adicMid m₁)) (Set.Icc (adicMid m₂) (adicMid 1))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, m₁, rfl⟩))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨m₂, 1, rfl⟩))
        ⟨y, hy, (adic_mem_Icc_zero_one y).1, (adic_le_iff _ _).2 (Or.inl hym₁)⟩
        ⟨x₀, hx₀, (adic_le_iff _ _).2 (Or.inl hm₂x), (adic_mem_Icc_zero_one x₀).2⟩
      obtain ⟨z, -, hz₁, hz₂⟩ := hMeet
      have hle : adicMid m₂ ≤ adicMid m₁ := hz₂.1.trans hz₁.2
      exact (not_lt_of_ge ((adicMid_le_iff m₂ m₁).1 hle)) hm₁₂
    · obtain ⟨m₁, hxm₁, hm₁y⟩ := exists_between hgt
      obtain ⟨m₂, hm₁₂, hm₂y⟩ := exists_between hm₁y
      have hMeet := hZirred.2 (Set.Icc (adicMid 0) (adicMid m₁)) (Set.Icc (adicMid m₂) (adicMid 1))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, m₁, rfl⟩))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨m₂, 1, rfl⟩))
        ⟨x₀, hx₀, (adic_mem_Icc_zero_one x₀).1, (adic_le_iff _ _).2 (Or.inl hxm₁)⟩
        ⟨y, hy, (adic_le_iff _ _).2 (Or.inl hm₂y), (adic_mem_Icc_zero_one y).2⟩
      obtain ⟨z, -, hz₁, hz₂⟩ := hMeet
      have hle : adicMid m₂ ≤ adicMid m₁ := hz₂.1.trans hz₁.2
      exact (not_lt_of_ge ((adicMid_le_iff m₂ m₁).1 hle)) hm₁₂
  by_cases hmid : adicMid x₀.1.1 ∈ Z
  · refine ⟨adicMid x₀.1.1, le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hmid) hZclosed) ?_⟩
    intro y hy
    exact ((adic_spec_iff (adicMid x₀.1.1) y).2 (Or.inr ⟨(hSame y hy).symm, rfl⟩)).mem_closure
  · refine ⟨x₀, le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hx₀) hZclosed) ?_⟩
    intro y hy
    have hEq : y = x₀ := by
      have hyt := hSame y hy
      by_contra hne
      have hxs : x₀.1.2 ≠ .zero := fun h0 ↦
        hmid (show adicMid x₀.1.1 ∈ Z from (Subtype.ext (Prod.ext rfl h0.symm) : adicMid x₀.1.1 = x₀) ▸ hx₀)
      have hys : y.1.2 ≠ .zero := fun h0 ↦
        hmid (show adicMid x₀.1.1 ∈ Z from (Subtype.ext (Prod.ext hyt.symm h0.symm) : adicMid x₀.1.1 = y) ▸ hy)
      have hMeet := hZirred.2 (Set.Icc (adicMid 0) (adicMid x₀.1.1)) (Set.Icc (adicMid x₀.1.1) (adicMid 1))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, x₀.1.1, rfl⟩))
        (isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨x₀.1.1, 1, rfl⟩))
      cases hsx : x₀.1.2 <;> cases hsy : y.1.2
      · exact hne (Subtype.ext (Prod.ext hyt (hsy.trans hsx.symm)))
      · exact hys hsy
      · obtain ⟨z, hzZ, hz1, hz2⟩ := hMeet
          ⟨x₀, hx₀, (adic_mem_Icc_zero_one x₀).1, (adic_le_iff _ _).2 (Or.inr ⟨rfl, by rw [hsx]; exact adicSign_neg_le_zero⟩)⟩
          ⟨y, hy, (adic_le_iff _ _).2 (Or.inr ⟨hyt.symm, by rw [hsy]; exact adicSign_zero_le_pos⟩), (adic_mem_Icc_zero_one y).2⟩
        have hzEq : z = adicMid x₀.1.1 := le_antisymm hz1.2 hz2.1
        exact hmid (hzEq ▸ hzZ)
      · exact hxs hsx
      · exact hxs hsx
      · exact hxs hsx
      · obtain ⟨z, hzZ, hz1, hz2⟩ := hMeet
          ⟨y, hy, (adic_mem_Icc_zero_one y).1, (adic_le_iff _ _).2 (Or.inr ⟨hyt, by rw [hsy]; exact adicSign_neg_le_zero⟩)⟩
          ⟨x₀, hx₀, (adic_le_iff _ _).2 (Or.inr ⟨rfl, by rw [hsx]; exact adicSign_zero_le_pos⟩), (adic_mem_Icc_zero_one x₀).2⟩
        have hzEq : z = adicMid x₀.1.1 := le_antisymm hz1.2 hz2.1
        exact hmid (hzEq ▸ hzZ)
      · exact hys hsy
      · exact hne (Subtype.ext (Prod.ext hyt (hsy.trans hsx.symm)))
    rw [hEq]
    exact subset_closure (Set.mem_singleton x₀)

private local instance instSpectralAdicInterval : SpectralSpace AdicInterval where
  toT0Space := instT0AdicInterval
  toCompactSpace := instCompactAdicInterval
  toQuasiSober := adic_sober
  toQuasiSeparatedSpace := instQuasiSepAdicInterval
  toPrespectralSpace := instPrespectralAdicInterval

private def adicProj : C(AdicInterval, unitInterval) where
  toFun x := x.1.1
  continuous_toFun := by
    rw [OrderTopology.topology_eq_generate_intervals (α := unitInterval), continuous_generateFrom_iff]
    rintro s ⟨a, rfl | rfl⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨m, ham, hmx⟩ := exists_between (show (a : unitInterval) < x.1.1 from hx)
      refine ⟨Set.Icc (adicMid m) (adicMid 1), fun z hz ↦ ?_,
        isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨m, 1, rfl⟩),
        (adic_le_iff _ _).2 (Or.inl hmx), (adic_mem_Icc_zero_one x).2⟩
      have h1 := (adic_le_iff _ _).1 hz.1
      exact ham.trans_le (h1.elim le_of_lt fun h ↦ le_of_eq h.1)
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨m, hxm, hma⟩ := exists_between (show x.1.1 < (a : unitInterval) from hx)
      refine ⟨Set.Icc (adicMid 0) (adicMid m), fun z hz ↦ ?_,
        isTopologicalBasis_adicBasis.isOpen (Or.inr ⟨0, m, rfl⟩),
        (adic_mem_Icc_zero_one x).1, (adic_le_iff _ _).2 (Or.inl hxm)⟩
      have h2 := (adic_le_iff _ _).1 hz.2
      exact (h2.elim le_of_lt fun h ↦ le_of_eq h.1).trans_lt hma

private theorem adic_not_t2 : ¬ T2Space AdicInterval := by
  intro hT2
  have hEq : adicMid 0 = adicRight 0 zero_lt_one :=
    (adicMid_spec (adicRight 0 zero_lt_one)).eq
  exact AdicSign.noConfusion (congrArg (fun z : AdicInterval ↦ z.1.2) hEq)

/-- **Dimension-free compact spectral witness (`AdicInterval → unitInterval`).**
`AdicInterval` is a non-Hausdorff `SpectralSpace` with `GenerizationsChain` whose separated
quotient is `unitInterval` (covering dimension 1, `¬ HasCoveringDimLE unitInterval 0`).
Both `isToposCellLike_spectralValuativeQuotient` and
`isToposCellLike_of_separating_surjective_t2_dimensionFree` prove `IsToposCellLike
IsProperGeometricMorphism` without passing any covering-dimension hypothesis. -/
example :
    ¬ T2Space AdicInterval ∧
      ¬ HasCoveringDimLE unitInterval 0 ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1}
            (projMap (genericExists_of_quasiSober (X := AdicInterval)) adic_chain))) ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} adicProj)) := by
  have hNotDim0 : ¬ HasCoveringDimLE unitInterval 0 := fun h ↦
    have : Nontrivial unitInterval := ⟨⟨0, 1, fun e ↦ zero_ne_one (congrArg Subtype.val e)⟩⟩
    not_hasFiniteCoveringDimLE_zero unitInterval h.toFinite
  have hCellQ := isToposCellLike_spectralValuativeQuotient adic_chain
  have hSep : ∀ a b : AdicInterval, adicProj a = adicProj b →
      proj (genericExists_of_quasiSober (X := AdicInterval)) adic_chain a =
        proj (genericExists_of_quasiSober (X := AdicInterval)) adic_chain b := by
    intro a b hab
    have h1 := proj_spec (genericExists_of_quasiSober (X := AdicInterval)) adic_chain (adicMid_spec a)
    have h2 := proj_spec (genericExists_of_quasiSober (X := AdicInterval)) adic_chain (adicMid_spec b)
    rw [← h1, ← h2]
    exact congrArg (fun t ↦ proj (genericExists_of_quasiSober (X := AdicInterval)) adic_chain (adicMid t)) hab
  have hCellP := isToposCellLike_of_separating_surjective_t2_dimensionFree adic_chain adicProj
    (fun t ↦ ⟨adicMid t, rfl⟩) hSep
  exact ⟨adic_not_t2, hNotDim0, hCellQ, hCellP⟩

/-- Basis of compact-open boxes on the infinite product `ℕ → AdicInterval`. -/
private def adicCubeBasis : Set (Set (ℕ → AdicInterval)) :=
  {U | ∃ (S : Finset ℕ) (B : ℕ → Set AdicInterval),
    (∀ i ∈ S, B i ∈ adicBasis) ∧ U = (S : Set ℕ).pi B}

private theorem isTopologicalBasis_adicCubeBasis : IsTopologicalBasis adicCubeBasis := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨S, B, hB, rfl⟩
    exact isOpen_set_pi S.finite_toSet fun i hi ↦ isTopologicalBasis_adicBasis.isOpen (hB i hi)
  · intro f W hfW hWo
    rw [isOpen_pi_iff] at hWo
    obtain ⟨S, U, hU, hSU⟩ := hWo f hfW
    have hPick : ∀ i : ℕ, ∃ B : Set AdicInterval,
        (i ∈ S → B ∈ adicBasis ∧ f i ∈ B ∧ B ⊆ U i) := fun i ↦ by
      by_cases hi : i ∈ S
      · obtain ⟨B, hB, hfiB, hBU⟩ :=
          isTopologicalBasis_adicBasis.exists_subset_of_mem_open (hU i hi).2 (hU i hi).1
        exact ⟨B, fun _ ↦ ⟨hB, hfiB, hBU⟩⟩
      · exact ⟨Set.univ, fun h ↦ False.elim (hi h)⟩
    choose B hB using hPick
    refine ⟨(S : Set ℕ).pi B, ⟨S, B, fun i hi ↦ (hB i hi).1, rfl⟩,
      fun i hi ↦ (hB i hi).2.1, fun g hg ↦ hSU fun i hi ↦ (hB i hi).2.2 (hg i hi)⟩

private theorem adicCubeBasis_isCompact {U : Set (ℕ → AdicInterval)} (hU : U ∈ adicCubeBasis) :
    IsCompact U := by
  classical
  rcases hU with ⟨S, B, hB, rfl⟩
  let C : ℕ → Set AdicInterval := fun i ↦ if i ∈ S then B i else Set.univ
  have hEq : (S : Set ℕ).pi B = Set.univ.pi C := by
    ext f
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies, C]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · trivial
    · intro hf i hi
      have h := hf i
      simpa [hi] using h
  rw [hEq]
  refine isCompact_univ_pi fun i ↦ ?_
  dsimp only [C]
  split_ifs with hi
  · exact adicBasis_isCompact (hB i hi)
  · exact isCompact_univ

private theorem adicCubeBasis_inter {U V : Set (ℕ → AdicInterval)}
    (hU : U ∈ adicCubeBasis) (hV : V ∈ adicCubeBasis) :
    U ∩ V ∈ adicCubeBasis := by
  classical
  rcases hU with ⟨S₁, B₁, hB₁, rfl⟩
  rcases hV with ⟨S₂, B₂, hB₂, rfl⟩
  let C : ℕ → Set AdicInterval := fun i ↦
    if h1 : i ∈ S₁ then
      if h2 : i ∈ S₂ then B₁ i ∩ B₂ i else B₁ i
    else B₂ i
  refine ⟨S₁ ∪ S₂, C, fun i hi ↦ ?_, ?_⟩
  · dsimp only [C]
    split_ifs with h1 h2
    · exact adicBasis_inter (hB₁ i h1) (hB₂ i h2)
    · exact hB₁ i h1
    · exact hB₂ i ((Finset.mem_union.mp hi).resolve_left h1)
  · ext f
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨hf₁, hf₂⟩ i hi
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
      · simp [C, h1, h2, hf₁ i h1, hf₂ i h2]
      · simp [C, h1, h2, hf₁ i h1]
      · simp [C, h1, hf₂ i h2]
      · exact False.elim (hi.elim h1 h2)
    · intro hf
      refine ⟨fun i hi₁ ↦ ?_, fun i hi₂ ↦ ?_⟩
      · have h := hf i (Or.inl hi₁)
        by_cases h2 : i ∈ S₂ <;> simp [C, hi₁, h2] at h
        · exact h.1
        · exact h
      · have h := hf i (Or.inr hi₂)
        by_cases h1 : i ∈ S₁ <;> simp [C, h1, hi₂] at h
        · exact h.2
        · exact h

private local instance instPrespectralAdicCube : PrespectralSpace (ℕ → AdicInterval) :=
  PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_adicCubeBasis
    fun _ hU ↦ adicCubeBasis_isCompact hU

private local instance instQuasiSepAdicCube : QuasiSeparatedSpace (ℕ → AdicInterval) :=
  quasiSeparatedSpace_of_compact_basis adicCubeBasis isTopologicalBasis_adicCubeBasis
    (fun _ hU ↦ adicCubeBasis_isCompact hU) (fun _ hU _ hV ↦ adicCubeBasis_inter hU hV)

private def adicCubeProj : C(ℕ → AdicInterval, ℕ → unitInterval) where
  toFun f n := adicProj (f n)
  continuous_toFun := continuous_pi fun n ↦ adicProj.continuous.comp (continuous_apply n)

private abbrev NonQCHilbertSource : Type := ℕ × (ℕ → AdicInterval)
private abbrev NonQCHilbertTarget : Type := ℕ × (ℕ → unitInterval)

private def nonQCHilbertProj : C(NonQCHilbertSource, NonQCHilbertTarget) where
  toFun x := (x.1, adicCubeProj x.2)
  continuous_toFun := continuous_fst.prodMk (adicCubeProj.continuous.comp continuous_snd)

/-- **Simultaneously non-quasi-compact and Hilbert-cube-targeted positive witness
(`ℕ × (ℕ → AdicInterval) → ℕ × (ℕ → unitInterval)`).**
Proves `¬ CompactSpace NonQCHilbertSource`, `¬ HasCoveringDimLE NonQCHilbertTarget 0`,
`IsProperMap nonQCHilbertProj`, and invokes `isToposCellLikeMap_of_isProperMap_genericSection`
and `isFullyFaithful_sheafPullback_ulift_of_isProperMap` with no compactness or covering-dimension
hypothesis. -/
example :
    ¬ CompactSpace NonQCHilbertSource ∧
      ¬ HasCoveringDimLE NonQCHilbertTarget 0 ∧
      IsToposCellLikeMap nonQCHilbertProj ∧
      SimplicialMap.IsFullyFaithful
        (sheafPullback (uliftContinuousMap.{0, 1} nonQCHilbertProj)) := by
  have hNotCompact : ¬ CompactSpace NonQCHilbertSource := by
    intro hc
    have hNat : CompactSpace ℕ :=
      isCompact_univ_iff.mp (by
        have h := (isCompact_univ (X := NonQCHilbertSource)).image continuous_fst
        have hr : Prod.fst '' (Set.univ : Set NonQCHilbertSource) = Set.univ := by
          ext n; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(n, fun _ ↦ adicMid 0), trivial, rfl⟩⟩
        rwa [hr] at h)
    have : Finite ℕ := finite_of_compact_of_discrete
    exact not_finite ℕ
  have hNotDim0 : ¬ HasCoveringDimLE NonQCHilbertTarget 0 := by
    intro h0
    let emb : C(unitInterval, NonQCHilbertTarget) :=
      ⟨fun t ↦ (0, fun _ ↦ t), continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)⟩
    have hClosedEmb : IsClosedEmbedding emb :=
      emb.continuous.isClosedEmbedding fun t₁ t₂ h ↦ congrFun (congrArg Prod.snd h) 0
    have hI0 : HasCoveringDimLE unitInterval 0 :=
      (h0.of_isClosed hClosedEmb.isClosed_range).of_homeomorph hClosedEmb.isEmbedding.toHomeomorph.symm
    have : Nontrivial unitInterval := ⟨⟨0, 1, fun e ↦ zero_ne_one (congrArg Subtype.val e)⟩⟩
    exact not_hasFiniteCoveringDimLE_zero unitInterval hI0.toFinite
  have hPrespec : PrespectralSpace NonQCHilbertSource := by
    let B : Set (Set NonQCHilbertSource) :=
      {W | ∃ (n : ℕ) (U : Set (ℕ → AdicInterval)), U ∈ adicCubeBasis ∧ W = ({n} : Set ℕ) ×ˢ U}
    have hBasis : IsTopologicalBasis B := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨n, U, hU, rfl⟩
        exact (isOpen_discrete _).prod (isTopologicalBasis_adicCubeBasis.isOpen hU)
      · rintro ⟨n, f⟩ W hfW hWo
        have hSlice : IsOpen {g : ℕ → AdicInterval | (n, g) ∈ W} :=
          hWo.preimage (continuous_const.prodMk continuous_id)
        obtain ⟨U, hU, hfU, hUW⟩ :=
          isTopologicalBasis_adicCubeBasis.exists_subset_of_mem_open hfW hSlice
        refine ⟨({n} : Set ℕ) ×ˢ U, ⟨n, U, hU, rfl⟩, ⟨rfl, hfU⟩, ?_⟩
        rintro ⟨m, g⟩ ⟨hm, hg⟩
        have hmn : m = n := Set.mem_singleton_iff.mp hm
        subst hmn
        exact hUW hg
    exact PrespectralSpace.of_isTopologicalBasis hBasis fun _ ⟨_, _, hU, hEq⟩ ↦
      hEq ▸ isCompact_singleton.prod (adicCubeBasis_isCompact hU)
  have hQS : QuasiSeparatedSpace NonQCHilbertSource := by
    let B : Set (Set NonQCHilbertSource) :=
      {W | W = ∅ ∨ ∃ (n : ℕ) (U : Set (ℕ → AdicInterval)), U ∈ adicCubeBasis ∧ W = ({n} : Set ℕ) ×ˢ U}
    have hBasis : IsTopologicalBasis B := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ (rfl | ⟨n, U, hU, rfl⟩)
        · exact isOpen_empty
        · exact (isOpen_discrete _).prod (isTopologicalBasis_adicCubeBasis.isOpen hU)
      · rintro ⟨n, f⟩ W hfW hWo
        have hSlice : IsOpen {g : ℕ → AdicInterval | (n, g) ∈ W} :=
          hWo.preimage (continuous_const.prodMk continuous_id)
        obtain ⟨U, hU, hfU, hUW⟩ :=
          isTopologicalBasis_adicCubeBasis.exists_subset_of_mem_open hfW hSlice
        refine ⟨({n} : Set ℕ) ×ˢ U, Or.inr ⟨n, U, hU, rfl⟩, ⟨rfl, hfU⟩, ?_⟩
        rintro ⟨m, g⟩ ⟨hm, hg⟩
        have hmn : m = n := Set.mem_singleton_iff.mp hm
        subst hmn
        exact hUW hg
    refine quasiSeparatedSpace_of_compact_basis B hBasis ?_ ?_
    · rintro _ (rfl | ⟨_, _, hU, rfl⟩)
      · exact isCompact_empty
      · exact isCompact_singleton.prod (adicCubeBasis_isCompact hU)
    · rintro _ (rfl | ⟨n₁, U₁, hU₁, rfl⟩) _ (rfl | ⟨n₂, U₂, hU₂, rfl⟩)
      · exact Or.inl (Set.empty_inter _)
      · exact Or.inl (Set.empty_inter _)
      · exact Or.inl (Set.inter_empty _)
      · by_cases hEq : n₁ = n₂
        · subst hEq
          right
          refine ⟨n₁, U₁ ∩ U₂, adicCubeBasis_inter hU₁ hU₂, ?_⟩
          ext ⟨m, g⟩
          simp [and_left_comm, and_assoc]
        · left
          ext ⟨m, g⟩
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hm1, _⟩, ⟨hm2, _⟩⟩
          exact hEq (hm1.symm.trans hm2)
  have hProper : IsProperMap nonQCHilbertProj := by
    have hId : IsProperMap (id : ℕ → ℕ) := isProperMap_id
    have hCube : IsProperMap adicCubeProj := adicCubeProj.continuous.isProperMap
    exact hId.prodMap hCube
  have hCell := isToposCellLikeMap_of_isProperMap_genericSection nonQCHilbertProj hProper
    (fun y ↦ (y.1, fun n ↦ adicMid (y.2 n)))
    (fun x ↦ specializes_rfl.prod (specializes_pi.2 fun n ↦ adicMid_spec (x.2 n)))
    (fun _ ↦ rfl)
  exact ⟨hNotCompact, hNotDim0, hCell, hCell.2⟩

/-! ### 3. Negative non-taut contrast (`Option ℕ → PUnit`, `@Yonoha` `#4087#issuecomment-8030113901` §4) -/

/-- Upper-open topology on `Option ℕ`: a subset is open iff it is empty or contains `none`. -/
private abbrev NonTautStar : Type := Option ℕ

private local instance instTopNonTautStar : TopologicalSpace NonTautStar where
  IsOpen s := s = ∅ ∨ (none : Option ℕ) ∈ s
  isOpen_univ := Or.inr (Set.mem_univ _)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs0
    · exact Or.inl (Set.empty_inter _)
    · rcases ht with rfl | ht0
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr ⟨hs0, ht0⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ s ∈ S, (none : Option ℕ) ∈ s
    · obtain ⟨s, hs, hs0⟩ := hne
      exact Or.inr (Set.mem_sUnion.mpr ⟨s, hs, hs0⟩)
    · push Not at hne
      left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hxs
      rcases hS s hs with rfl | hs0
      · exact hxs
      · exact hne s hs hs0

private theorem nonTautStar_spec_iff (x y : NonTautStar) : x ⤳ y ↔ x = y ∨ x = none := by
  constructor
  · intro hxy
    by_cases hx : x = none
    · exact Or.inr hx
    · left
      have hOpen : IsOpen ({none, y} : Set NonTautStar) := Or.inr (Set.mem_insert _ _)
      have hxMem : x ∈ ({none, y} : Set NonTautStar) :=
        hxy.mem_open hOpen (Set.mem_insert_of_mem _ rfl)
      exact (Set.mem_insert_iff.mp hxMem).resolve_left hx
  · rintro (rfl | rfl)
    · exact specializes_rfl
    · rw [specializes_iff_forall_open]
      intro U hUo hyU
      rcases hUo with rfl | h0
      · exact False.elim hyU
      · exact h0

/-- **Negative non-taut contrast (`Option ℕ → PUnit`).**
`NonTautStar = Option ℕ` is a locally spectral valuative space (`QuasiSeparatedSpace`,
`PrespectralSpace`, `T0Space`, `QuasiSober`, `GenerizationsChain`) with generic section
`η () = none` onto compact Hausdorff `PUnit`, yet fails tautness: `{none}` is compact open with
non-compact closure `Set.univ`, `const () : C(Option ℕ, PUnit)` fails `IsProperMap`, and no
compact open covers its fiber `const () ⁻¹' {()}`. -/
example :
    QuasiSeparatedSpace NonTautStar ∧
      PrespectralSpace NonTautStar ∧
      T0Space NonTautStar ∧
      GenerizationsChain NonTautStar ∧
      IsCompact ({none} : Set NonTautStar) ∧
      IsOpen ({none} : Set NonTautStar) ∧
      closure ({none} : Set NonTautStar) = Set.univ ∧
      ¬ IsCompact (Set.univ : Set NonTautStar) ∧
      ¬ IsProperMap (ContinuousMap.const NonTautStar PUnit.unit) ∧
      (∀ U : CompactOpen NonTautStar, (U.1 : Set NonTautStar) ≠ Set.univ) := by
  have hNotCompUniv : ¬ IsCompact (Set.univ : Set NonTautStar) := by
    intro hComp
    have hCov : (Set.univ : Set NonTautStar) ⊆ ⋃ n : ℕ, ({none, some n} : Set NonTautStar) := by
      intro x _
      cases x with
      | none => exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩
      | some n => exact Set.mem_iUnion.mpr ⟨n, Set.mem_insert_of_mem _ rfl⟩
    obtain ⟨F, hF⟩ := hComp.elim_finite_subcover
      (fun n : ℕ ↦ ({none, some n} : Set NonTautStar))
      (fun _ ↦ Or.inr (Set.mem_insert _ _)) hCov
    let m : ℕ := F.sup id + 1
    have hm := hF (Set.mem_univ (some m))
    obtain ⟨n, hnF, hmn⟩ := Set.mem_iUnion₂.mp hm
    rcases Set.mem_insert_iff.mp hmn with hnone | hEq
    · exact Option.some_ne_none m hnone
    · have hEq' : m = n := Option.some.inj hEq
      have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
      omega
  have hCompFin : ∀ U : Set NonTautStar, IsCompact U → U.Finite := by
    intro U hUc
    by_contra hInf
    have hCov : U ⊆ ⋃ n : ℕ, ({none, some n} : Set NonTautStar) := fun x _ ↦ by
      cases x with
      | none => exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩
      | some n => exact Set.mem_iUnion.mpr ⟨n, Set.mem_insert_of_mem _ rfl⟩
    obtain ⟨F, hF⟩ := hUc.elim_finite_subcover
      (fun n : ℕ ↦ ({none, some n} : Set NonTautStar))
      (fun _ ↦ Or.inr (Set.mem_insert _ _)) hCov
    have hSubFin : (⋃ n ∈ F, ({none, some n} : Set NonTautStar)).Finite :=
      F.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _
    exact hInf (hSubFin.subset hF)
  have hQS : QuasiSeparatedSpace NonTautStar :=
    ⟨fun _ _ _ hUc _ _ ↦ ((hCompFin _ hUc).subset Set.inter_subset_left).isCompact⟩
  have hPrespec : PrespectralSpace NonTautStar := by
    let B : Set (Set NonTautStar) := {s | s = ∅ ∨ ∃ n : ℕ, s = {none, some n}} ∪ {{none}}
    have hBasis : IsTopologicalBasis B := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro s ((rfl | ⟨n, rfl⟩) | rfl)
        · exact isOpen_empty
        · exact Or.inr (Set.mem_insert _ _)
        · exact Or.inr rfl
      · intro x U hxU hUo
        rcases hUo with rfl | h0
        · exact False.elim hxU
        · cases x with
          | none =>
            exact ⟨{none}, Or.inr rfl, rfl, Set.singleton_subset_iff.mpr h0⟩
          | some n =>
            refine ⟨{none, some n}, Or.inl (Or.inr ⟨n, rfl⟩), Set.mem_insert_of_mem _ rfl, ?_⟩
            intro z hz
            rcases Set.mem_insert_iff.mp hz with rfl | rfl
            · exact h0
            · exact hxU
    exact PrespectralSpace.of_isTopologicalBasis hBasis fun s hs ↦ by
      rcases hs with (rfl | ⟨n, rfl⟩) | rfl <;> exact (Set.toFinite _).isCompact
  have hT0 : T0Space NonTautStar := by
    rw [t0Space_iff_inseparable]
    intro x y hxy
    have h1 := (nonTautStar_spec_iff x y).1 hxy.specializes
    have h2 := (nonTautStar_spec_iff y x).1 hxy.symm.specializes
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | rfl <;> rfl
  have hChain : GenerizationsChain NonTautStar := by
    intro x a b ha hb
    rcases (nonTautStar_spec_iff a x).1 ha with rfl | rfl
    · exact Or.inr hb
    · exact Or.inl ((nonTautStar_spec_iff none b).2 (Or.inr rfl))
  have hClos : closure ({none} : Set NonTautStar) = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ((nonTautStar_spec_iff none x).2 (Or.inr rfl)).mem_closure⟩
  have hNotProper : ¬ IsProperMap (ContinuousMap.const NonTautStar PUnit.unit) := fun hp ↦ by
    have hPre := hp.isCompact_preimage (isCompact_singleton (x := PUnit.unit))
    have hEq : (ContinuousMap.const NonTautStar PUnit.unit) ⁻¹' {PUnit.unit} = Set.univ := by
      ext x; simp
    exact hNotCompUniv (hEq ▸ hPre)
  have hNoCompCover : ∀ U : CompactOpen NonTautStar, (U.1 : Set NonTautStar) ≠ Set.univ :=
    fun U hEq ↦ hNotCompUniv (hEq ▸ U.2)
  exact ⟨hQS, hPrespec, hT0, hChain, isCompact_singleton, Or.inr rfl, hClos, hNotCompUniv,
    hNotProper, hNoCompCover⟩

/-! ### 4. Negative non-valuative / missing-generic-section contrast (`Bool → PUnit`) -/

private local instance instSpectralBool : SpectralSpace Bool where
  toT0Space := inferInstance
  toCompactSpace := inferInstance
  toQuasiSober := ⟨fun {s} hs _ ↦ by
    obtain ⟨b, hb⟩ := hs.nonempty
    refine ⟨b, ?_⟩
    show closure ({b} : Set Bool) = s
    rw [(isClosed_discrete ({b} : Set Bool)).closure_eq]
    ext c
    constructor
    · rintro rfl; exact hb
    · intro hc
      by_contra hne
      have hMeet := hs.2 ({b} : Set Bool) ({c} : Set Bool) (isOpen_discrete _) (isOpen_discrete _)
        ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      obtain ⟨d, -, rfl, hdc⟩ := hMeet
      exact hne (Set.mem_singleton_iff.mp hdc).symm⟩
  toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
    TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

/-- **Negative non-valuative / missing-generic-section contrast (`Bool → PUnit`).**
Discrete `Bool` is a compact `SpectralSpace`, and `p = const () : C(Bool, PUnit)` is surjective
and `IsProperMap` onto compact Hausdorff `PUnit`. Yet `p` admits NO fiberwise generic-point
section `η : PUnit → Bool` with `∀ x, η (p x) ⤳ x`, and `sheafPullback (uliftContinuousMap p)`
genuinely fails `SimplicialMap.IsFullyFaithful`. -/
example :
    SpectralSpace Bool ∧
      IsProperMap (ContinuousMap.const Bool PUnit.unit) ∧
      Function.Surjective (ContinuousMap.const Bool PUnit.unit) ∧
      ¬ (∃ η : PUnit → Bool, ∀ x : Bool, η (ContinuousMap.const Bool PUnit.unit x) ⤳ x) ∧
      ¬ SimplicialMap.IsFullyFaithful
        (sheafPullback (uliftContinuousMap.{0, 1} (ContinuousMap.const Bool PUnit.unit))) := by
  refine ⟨instSpectralBool, continuous_const.isProperMap, fun _ ↦ ⟨true, rfl⟩, ?_, ?_⟩
  · rintro ⟨η, hη⟩
    have h1 : η PUnit.unit = true := (hη true).eq
    have h2 : η PUnit.unit = false := (hη false).eq
    exact Bool.noConfusion (h1.symm.trans h2)
  · intro hff
    have hTriv : HasTrivialSheafShape (ULift.{1} Bool) :=
      (hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback
        (uliftContinuousMap.{0, 1} (ContinuousMap.const Bool PUnit.unit))).2 hff
    have hConn : ConnectedSpace (ULift.{1} Bool) :=
      connectedSpace_of_hasTrivialSheafShape hTriv
    have hClopen : IsClopen ({ULift.up true} : Set (ULift.{1} Bool)) := isClopen_discrete _
    rcases isClopen_iff.mp hClopen with hEmpty | hUniv
    · exact Set.singleton_ne_empty _ hEmpty
    · have hMem : ULift.up false ∈ ({ULift.up true} : Set (ULift.{1} Bool)) := by
        rw [hUniv]; trivial
      exact Bool.noConfusion (congrArg ULift.down hMem)

end

end TautSpectralValuativeFullFaithfulnessExamples
