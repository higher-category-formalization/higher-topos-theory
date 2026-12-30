module

import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.SpectralValuativeCellLike

/-!
# Moving witnesses and negative controls for `SpectralValuativeCellLike`

Exercises the exported theorems of `HigherToposTheory.Chapter7.SpectralValuativeCellLike` (toward
HTT Remark `7.3.6.13`, Hub `#4087`, `#4781`) on concrete non-trivial topological spaces:

1. **Non-indiscrete 3-point irreducible space (`ThreePtIrred`)**: upper-open topology on
   `{a, b, g}` with generic point `g` (`{g}`, `{a, g}`, `{b, g}` open). Proves `ThreePtIrred` is
   irreducible and genuinely non-indiscrete, then invokes `hasTrivialSheafShape_ulift_of_irreducible`
   and `openSheavesIsoStandard_hom_globalSections`.
2. **Negative control for `HasTrivialSheafShape`**: discrete `Bool` fails
   `HasTrivialSheafShape (ULift.{1} Bool)` via `connectedSpace_of_hasTrivialSheafShape`, showing
   irreducibility cannot be relaxed to arbitrary nonempty spaces.
3. **Non-saturated two-chart spectral valuative witness (`Fin 3 × Prop`)**: six-point
   non-Hausdorff `SpectralSpace` with `GenerizationsChain`, covered by two compact open charts
   `U₀ = {(0, True), (0, False), (1, True)}` and `U₁ = {(1, True), (1, False), (2, True), (2, False)}`.
   Proves:
   - `Fin 3 × Prop` is not Hausdorff;
   - `U₀` is **not saturated** under `proj`: `(1, False) ∈ proj ⁻¹' (proj '' U₀) \ U₀`;
   - `openChartQuotientMap` on `U₀` is a closed embedding onto `proj '' U₀`;
   - `isToposCellLike_spectralValuativeQuotient_of_finite_open_charts` yields
     `HasCoveringDimLE (Space _ _) 0` and
     `IsToposCellLike IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap (projMap _ _)))`;
   - `isToposCellLike_of_separating_surjective_t2` yields cell-likeness of
     `Prod.fst : C(Fin 3 × Prop, Fin 3)` onto the discrete 3-point Hausdorff space `Fin 3`.
4. **Negative control for the openness (generization-closure) hypothesis**: on Sierpiński space
   `Prop`, the closed singleton `{False}` is not open; its intrinsic maximal generization `False`
   disagrees with its ambient maximal generization `True`.

## Attribution

- The 3-point upper-open irreducible witness `ThreePtIrred`, the 3-Sierpiński non-saturated
  two-chart witness `Fin 3 × Prop`, and the `{False} ⊆ Prop` non-open chart negative control
  follow the test designs by `Yonoha` on Hub `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8042108188`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8037751567`).
-/

open Set TopologicalSpace Topology CategoryTheory
open HigherToposTheory
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.SpectralValuativeCellLike

namespace SpectralValuativeCellLikeExamples

noncomputable section

/-! ### 1. Non-indiscrete 3-point irreducible space (`ThreePtIrred`) -/

/-- Three-point space `{a, b, g}` with upper-open topology whose generic point is `g`:
a subset is open iff it is empty or contains `g`. -/
private inductive ThreePtIrred : Type
  | a | b | g
  deriving DecidableEq

private local instance instTopThreePtIrred : TopologicalSpace ThreePtIrred where
  IsOpen s := s = ∅ ∨ ThreePtIrred.g ∈ s
  isOpen_univ := Or.inr (Set.mem_univ _)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hsg
    · exact Or.inl (Set.empty_inter _)
    · rcases ht with rfl | htg
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr ⟨hsg, htg⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ s ∈ S, ThreePtIrred.g ∈ s
    · obtain ⟨s, hs, hsg⟩ := hne
      exact Or.inr (Set.mem_sUnion.mpr ⟨s, hs, hsg⟩)
    · push Not at hne
      left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hxs
      rcases hS s hs with rfl | hsg
      · exact hxs
      · exact hne s hs hsg

private local instance instIrredThreePtIrred : IrreducibleSpace ThreePtIrred where
  toNonempty := ⟨ThreePtIrred.g⟩
  isPreirreducible_univ := by
    rintro u v hu hv ⟨x, -, hxu⟩ ⟨y, -, hyv⟩
    rcases hu with rfl | hug
    · exact False.elim hxu
    · rcases hv with rfl | hvg
      · exact False.elim hyv
      · exact ⟨ThreePtIrred.g, trivial, hug, hvg⟩

/-- `ThreePtIrred` is genuinely non-indiscrete (the proper nonempty subset `{g}` is open),
satisfies `HasTrivialSheafShape (ULift.{1} ThreePtIrred)` via
`hasTrivialSheafShape_ulift_of_irreducible`, and its open-sheaf equivalence commutes strictly with
global sections. -/
example :
    IsOpen ({ThreePtIrred.g} : Set ThreePtIrred) ∧
      ({ThreePtIrred.g} : Set ThreePtIrred) ≠ ∅ ∧
      ({ThreePtIrred.g} : Set ThreePtIrred) ≠ Set.univ ∧
      HasTrivialSheafShape (ULift.{1} ThreePtIrred) ∧
      (openSheavesIsoStandard ThreePtIrred).hom ≫
          sheafGlobalSections (ULift.{1} ThreePtIrred) spaces.{0} =
        IrreducibleSpaceShape.globalSectionsToSpaces ThreePtIrred := by
  refine ⟨Or.inr rfl, Set.singleton_ne_empty _, ?_,
    hasTrivialSheafShape_ulift_of_irreducible ThreePtIrred,
    openSheavesIsoStandard_hom_globalSections ThreePtIrred⟩
  intro h
  have ha : ThreePtIrred.a ∈ ({ThreePtIrred.g} : Set ThreePtIrred) := by rw [h]; trivial
  exact ThreePtIrred.noConfusion ha

/-! ### 2. Negative control: discrete `Bool` fails `HasTrivialSheafShape` -/

/-- Negative control: irreducibility cannot be replaced by arbitrary nonemptiness — discrete
`Bool` is nonempty yet fails `HasTrivialSheafShape (ULift.{1} Bool)`. -/
example : ¬ HasTrivialSheafShape (ULift.{1} Bool) := by
  intro h
  have hConn : ConnectedSpace (ULift.{1} Bool) :=
    connectedSpace_of_hasTrivialSheafShape h
  have hClopen : IsClopen ({ULift.up true} : Set (ULift.{1} Bool)) :=
    isClopen_discrete _
  rcases isClopen_iff.mp hClopen with hEmpty | hUniv
  · exact Set.singleton_ne_empty _ hEmpty
  · have hMem : ULift.up false ∈ ({ULift.up true} : Set (ULift.{1} Bool)) := by rw [hUniv]; trivial
    exact Bool.noConfusion (congrArg ULift.down hMem)

/-! ### 3. Moving non-saturated two-chart spectral valuative witness (`Fin 3 × Prop`) -/

private theorem sier_spec (p : Prop) : True ⤳ p := by
  by_cases h : p
  · rw [eq_true h]
  · rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private theorem sier_sober : GenericExists Prop := by
  intro s hir hc
  by_cases ht : True ∈ s
  · refine ⟨True, ?_⟩
    apply le_antisymm (closure_minimal (singleton_subset_iff.mpr ht) hc)
    exact fun p _ ↦ (sier_spec p).mem_closure
  · obtain ⟨p, hp⟩ := hir.nonempty
    have hf : False ∈ s := by
      by_cases h : p
      · exact False.elim (ht (eq_true h ▸ hp))
      · exact eq_false h ▸ hp
    refine ⟨False, ?_⟩
    apply le_antisymm (closure_minimal (singleton_subset_iff.mpr hf) hc)
    intro a ha
    by_cases h : a
    · exact False.elim (ht (eq_true h ▸ ha))
    · rw [eq_false h]
      exact subset_closure (mem_singleton _)

private local instance instT0Prop : T0Space Prop :=
  (t0Space_iff_inseparable _).mpr fun x y h ↦ by
    have z := (inseparable_iff_forall_isOpen.mp h) _ isOpen_singleton_true
    simpa using z

private local instance instSpectralProp : SpectralSpace Prop where
  toT0Space := instT0Prop
  toCompactSpace := inferInstance
  toQuasiSober := genericExists_iff_quasiSober.mp sier_sober
  toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
    TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

private abbrev ThreeSier : Type := Fin 3 × Prop

private theorem threeSier_spec_iff (x y : ThreeSier) : x ⤳ y ↔ x.1 = y.1 ∧ x.2 ⤳ y.2 := by
  rw [specializes_iff_mem_closure, ← Set.singleton_prod_singleton, closure_prod_eq,
    Set.mem_prod, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
    specializes_iff_eq]

private theorem threeSier_chain : GenerizationsChain ThreeSier := by
  intro x a b ha hb
  rw [threeSier_spec_iff] at ha hb
  have hab : a.1 = b.1 := ha.1.trans hb.1.symm
  by_cases h : a.2
  · left
    exact (threeSier_spec_iff a b).mpr ⟨hab, eq_true h ▸ sier_spec b.2⟩
  · right
    rw [threeSier_spec_iff]
    refine ⟨hab.symm, ?_⟩
    rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private theorem sier_chain : GenerizationsChain Prop := by
  intro _ a b _ _
  by_cases h : a
  · exact Or.inl (eq_true h ▸ sier_spec b)
  · exact Or.inr (by rw [eq_false h, specializes_iff_nhds, nhds_false]; exact le_top)

private theorem threeSier_sober : GenericExists ThreeSier := by
  intro s hs hsc
  obtain ⟨⟨k, p₀⟩, hkp₀⟩ := hs.nonempty
  have hSame : ∀ z ∈ s, z.1 = k := by
    intro ⟨j, q⟩ hj
    by_contra hjk
    have hDisj := hs.2 (({k} : Set (Fin 3)) ×ˢ Set.univ) (({k}ᶜ : Set (Fin 3)) ×ˢ Set.univ)
      ((isOpen_discrete _).prod isOpen_univ) ((isOpen_discrete _).prod isOpen_univ)
      ⟨(k, p₀), hkp₀, rfl, trivial⟩ ⟨(j, q), hj, hjk, trivial⟩
    obtain ⟨⟨m, _⟩, -, ⟨hm1, -⟩, ⟨hm2, -⟩⟩ := hDisj
    exact hm2 hm1
  by_cases ht : (k, True) ∈ s
  · refine ⟨(k, True), ?_⟩
    apply le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr ht) hsc)
    intro z hz
    have hzk : z.1 = k := hSame z hz
    exact ((threeSier_spec_iff (k, True) z).mpr ⟨hzk.symm, sier_spec z.2⟩).mem_closure
  · have hf : (k, False) ∈ s := by
      by_cases hp : p₀
      · exact False.elim (ht (by rwa [eq_true hp] at hkp₀))
      · rwa [eq_false hp] at hkp₀
    refine ⟨(k, False), ?_⟩
    apply le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hf) hsc)
    intro z hz
    have hzk : z.1 = k := hSame z hz
    by_cases hz2 : z.2
    · exact False.elim (ht (by
        have hEq : z = (k, True) := Prod.ext hzk (eq_true hz2)
        exact hEq ▸ hz))
    · have hEq : z = (k, False) := Prod.ext hzk (eq_false hz2)
      rw [hEq]
      exact subset_closure (Set.mem_singleton _)

private local instance instSpectralThreeSier : SpectralSpace ThreeSier where
  toT0Space := inferInstance
  toCompactSpace := inferInstance
  toQuasiSober := genericExists_iff_quasiSober.mp threeSier_sober
  toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
    TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

private theorem not_t2_threeSier : ¬ T2Space ThreeSier := by
  intro hT2
  have hEq : ((0 : Fin 3), True) = ((0 : Fin 3), False) :=
    ((threeSier_spec_iff ((0 : Fin 3), True) ((0 : Fin 3), False)).mpr ⟨rfl, sier_spec False⟩).eq
  exact true_ne_false (congrArg Prod.snd hEq)

/-- First open chart `U₀ = {(0, True), (0, False), (1, True)}` (not saturated under `proj`). -/
private def chart0 : Opens ThreeSier where
  carrier := {z : ThreeSier | z.1 = 0 ∨ (z.1 = 1 ∧ z.2)}
  is_open' := by
    have hEq : {z : ThreeSier | z.1 = 0 ∨ (z.1 = 1 ∧ z.2)} =
        (({0} : Set (Fin 3)) ×ˢ Set.univ) ∪ (({1} : Set (Fin 3)) ×ˢ ({True} : Set Prop)) := by
      ext ⟨i, p⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, eq_iff_iff, iff_true]
    rw [hEq]
    exact ((isOpen_discrete _).prod isOpen_univ).union
      ((isOpen_discrete _).prod isOpen_singleton_true)

/-- Second open chart `U₁ = {(1, True), (1, False), (2, True), (2, False)}`. -/
private def chart1 : Opens ThreeSier where
  carrier := {z : ThreeSier | z.1 = 1 ∨ z.1 = 2}
  is_open' := by
    have hEq : {z : ThreeSier | z.1 = 1 ∨ z.1 = 2} =
        (({1, 2} : Set (Fin 3)) ×ˢ Set.univ) := by
      ext ⟨i, p⟩
      simp
    rw [hEq]
    exact (isOpen_discrete _).prod isOpen_univ

private def twoCharts : Fin 2 → Opens ThreeSier
  | 0 => chart0
  | 1 => chart1

private theorem twoCharts_cover : (⋃ i : Fin 2, (twoCharts i : Set ThreeSier)) = Set.univ := by
  ext ⟨i, p⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  fin_cases i
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩

/-- Any finite `T2Space` has covering dimension `≤ 0` (since it is discrete). -/
private theorem hasCoveringDimLE_zero_of_finite_t2 {X : Type} [TopologicalSpace X]
    [Finite X] [T2Space X] : HasCoveringDimLE X 0 := by
  have hDisc : DiscreteTopology X := Finite.instDiscreteTopology
  intro α U _ hCov
  have hPick : ∀ x : X, ∃ a : α, x ∈ U a := fun x ↦ by
    have hx : x ∈ ⋃ a, U a := by rw [hCov]; trivial
    exact Set.mem_iUnion.mp hx
  choose π hπ using hPick
  refine ⟨fun a ↦ {x : X | π x = a}, fun _ ↦ isOpen_discrete _, ?_, fun a x hx ↦ hx ▸ hπ x, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨π x, rfl⟩
  · intro f hf
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h0 : π x = f 0 := Set.mem_iInter.mp hx 0
    have h1 : π x = f 1 := Set.mem_iInter.mp hx 1
    exact absurd (hf (h0.symm.trans h1)) (by decide)

/-- Moving two-chart non-saturated spectral valuative witness:
1. `ThreeSier` is not Hausdorff;
2. `chart0` is NOT saturated under `proj` (witnessed by `(1, False)`);
3. `openChartQuotientMap` on `chart0` is a closed embedding onto `proj '' chart0`;
4. `isToposCellLike_spectralValuativeQuotient_of_finite_open_charts` produces
   `HasCoveringDimLE (Space _ _) 0` and `IsToposCellLike IsProperGeometricMorphism` for `projMap`;
5. `isToposCellLike_of_separating_surjective_t2` produces `IsToposCellLike IsProperGeometricMorphism`
   for `Prod.fst : C(ThreeSier, Fin 3)`. -/
example :
    ¬ T2Space ThreeSier ∧
      let H := genericExists_of_quasiSober (X := ThreeSier)
      let p := projMap H threeSier_chain
      ((1 : Fin 3), False) ∈ p ⁻¹' (p '' (chart0 : Set ThreeSier)) ∧
      ((1 : Fin 3), False) ∉ (chart0 : Set ThreeSier) ∧
      IsClosedEmbedding (openChartQuotientMap H threeSier_chain chart0.2) ∧
      HasCoveringDimLE (Space H threeSier_chain) 0 ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} p)) ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(ThreeSier, Fin 3)))) := by
  let H := genericExists_of_quasiSober (X := ThreeSier)
  let p := projMap H threeSier_chain
  have hCT := spectral_quotient_compact_t2 (X := ThreeSier) threeSier_chain
  have : CompactSpace (Space H threeSier_chain) := hCT.1
  have : T2Space (Space H threeSier_chain) := hCT.2
  have hNotSatMem : ((1 : Fin 3), False) ∈ p ⁻¹' (p '' (chart0 : Set ThreeSier)) := by
    refine ⟨((1 : Fin 3), True), Or.inr ⟨rfl, trivial⟩, ?_⟩
    exact proj_spec H threeSier_chain ((threeSier_spec_iff _ _).mpr ⟨rfl, sier_spec False⟩)
  have hNotSatNotMem : ((1 : Fin 3), False) ∉ (chart0 : Set ThreeSier) := by
    rintro (h0 | ⟨_, hFalse⟩)
    · exact absurd h0 (by decide)
    · exact hFalse
  have hChartComp : ∀ i : Fin 2, CompactSpace
      (Space (genericExists_of_isOpen H (twoCharts i).2)
        (generizationsChain_of_isOpen threeSier_chain (twoCharts i).2)) := fun i ↦ by
    have : Finite (twoCharts i) := inferInstance
    have : Finite (Space (genericExists_of_isOpen H (twoCharts i).2)
        (generizationsChain_of_isOpen threeSier_chain (twoCharts i).2)) :=
      Finite.of_surjective _ (proj_surj _ _)
    exact Finite.compactSpace
  have hChartT2 : ∀ i : Fin 2, T2Space
      (Space (genericExists_of_isOpen H (twoCharts i).2)
        (generizationsChain_of_isOpen threeSier_chain (twoCharts i).2)) := fun i ↦
    T2Space.of_injective_continuous (openChartQuotientMap_injective H threeSier_chain (twoCharts i).2)
      (openChartQuotientMap H threeSier_chain (twoCharts i).2).continuous
  have hChartDim : ∀ i : Fin 2, HasCoveringDimLE
      (Space (genericExists_of_isOpen H (twoCharts i).2)
        (generizationsChain_of_isOpen threeSier_chain (twoCharts i).2)) 0 := fun i ↦ by
    have : Finite (Space (genericExists_of_isOpen H (twoCharts i).2)
        (generizationsChain_of_isOpen threeSier_chain (twoCharts i).2)) :=
      Finite.of_surjective _ (proj_surj _ _)
    have := hChartT2 i
    exact hasCoveringDimLE_zero_of_finite_t2
  have hMain := isToposCellLike_spectralValuativeQuotient_of_finite_open_charts
    threeSier_chain twoCharts twoCharts_cover hChartComp (fun _ ↦ 0) hChartDim
  have hSupZero : (Finset.univ.sup (fun _ : Fin 2 ↦ (0 : ℕ))) = 0 := by decide
  rw [hSupZero] at hMain
  have hClosed0 : IsClosedEmbedding (openChartQuotientMap H threeSier_chain chart0.2) := by
    have := hChartComp 0
    exact isClosedEmbedding_openChartQuotientMap H threeSier_chain chart0.2
  have hFstSep : ∀ a b : ThreeSier, (ContinuousMap.fst : C(ThreeSier, Fin 3)) a =
      (ContinuousMap.fst : C(ThreeSier, Fin 3)) b → proj H threeSier_chain a = proj H threeSier_chain b := by
    intro a b hab
    have h1 : proj H threeSier_chain (a.1, True) = proj H threeSier_chain a :=
      proj_spec H threeSier_chain ((threeSier_spec_iff _ _).mpr ⟨rfl, sier_spec a.2⟩)
    have h2 : proj H threeSier_chain (b.1, True) = proj H threeSier_chain b :=
      proj_spec H threeSier_chain ((threeSier_spec_iff _ _).mpr ⟨rfl, sier_spec b.2⟩)
    rw [← h1, ← h2]
    exact congrArg (fun k ↦ proj H threeSier_chain (k, True)) hab
  have hFstCellLike : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(ThreeSier, Fin 3)))) :=
    isToposCellLike_of_separating_surjective_t2 threeSier_chain
      (ContinuousMap.fst : C(ThreeSier, Fin 3)) (fun k ↦ ⟨(k, True), rfl⟩) hFstSep
      hasCoveringDimLE_zero_of_finite_t2
  exact ⟨not_t2_threeSier, hNotSatMem, hNotSatNotMem, hClosed0, hMain.1, hMain.2, hFstCellLike⟩

/-! ### 4. Negative control: openness cannot be dropped for maximal-generization agreement -/

/-- Negative control: on Sierpiński space `Prop`, the closed singleton `S = {False}` is not open
(not closed under generizations). Its intrinsic maximal generization `False` differs from its
ambient maximal generization `True`, showing the openness hypothesis in `val_center_open_eq` and
`openChartQuotientMap` cannot be dropped. -/
example :
    ¬ IsOpen ({False} : Set Prop) ∧
      ∃ (HS : GenericExists ({False} : Set Prop)) (LS : GenerizationsChain ({False} : Set Prop)),
        (SpectralValuativeQuotient.center HS LS ⟨False, rfl⟩).1 ≠
          SpectralValuativeQuotient.center sier_sober sier_chain False := by
  have hNotOpen : ¬ IsOpen ({False} : Set Prop) := by
    intro hO
    have hMem : True ∈ ({False} : Set Prop) := (sier_spec False).mem_open hO rfl
    exact true_ne_false hMem
  have HS : GenericExists ({False} : Set Prop) := fun s hs _ ↦ by
    obtain ⟨x, hx⟩ := hs.nonempty
    refine ⟨x, ?_⟩
    ext y
    have hyx : y = x := Subtype.ext (y.2.trans x.2.symm)
    subst hyx
    simp [hx]
  have LS : GenerizationsChain ({False} : Set Prop) := fun {x a b} _ _ ↦ by
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    exact Or.inl (hab ▸ specializes_rfl)
  refine ⟨hNotOpen, HS, LS, ?_⟩
  have hAmbient : SpectralValuativeQuotient.center sier_sober sier_chain False = True := by
    symm
    exact center_unique sier_sober sier_chain False True (sier_spec False) (fun a _ ↦ sier_spec a)
  rw [hAmbient]
  have hSub : (SpectralValuativeQuotient.center HS LS ⟨False, rfl⟩).1 = False :=
    (SpectralValuativeQuotient.center HS LS ⟨False, rfl⟩).2
  rw [hSub]
  exact fun h ↦ true_ne_false h.symm

end

end SpectralValuativeCellLikeExamples
