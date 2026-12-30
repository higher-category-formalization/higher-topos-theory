module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import Mathlib.Topology.Spectral.ConstructibleTopology

import Mathlib.Topology.WithTopology

/-!
# Pro-open subspaces of spectral spaces cut out by compact-open filters

This module provides the topological part of the pro-open inverse-image receiver on Hub
[#4112](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112),
a prerequisite towards
[HTT Remark 7.3.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804) (printed p. 786).
It follows Yonoha's plan in [Hub #4112](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112) (§1 of the issue body).

Let `X` be a spectral space. A `CompactOpenFilter X` is a nonempty family `𝓕` of compact opens of
`X` that is closed under binary intersections and upward closed among compact opens. The improper
filter of all compact opens is allowed. Its *core* `T = ⋂ 𝓕` is the corresponding pro-open
subspace.

## Main results

- `CompactOpenFilter.exists_mem_disjoint`: every set that is closed in the constructible (patch)
  topology and disjoint from `T` is disjoint from a single member of `𝓕`.
- `CompactOpenFilter.mem_iff_core_subset`: a compact open lies in `𝓕` if and only if it contains
  `T`. Hence `N_X(T) = 𝓕` (`CompactOpenFilter.mem_nbhds_core_iff`).
- `CompactOpenFilter.isOpen_isCompact_iff_exists_trace`: the compact opens of `T` are exactly the
  traces of the compact opens of `X`. `CompactOpenFilter.exists_trace_subset` chooses the ambient
  compact open inside any prescribed open neighbourhood.
- `CompactOpenFilter.spectralSpace_core`: `T` is spectral in the subspace topology, and
  `CompactOpenFilter.isSpectralMap_val` says the inclusion is a spectral map.
- `nbhds`, `directedOn_nbhds` and `exists_mem_nbhds_subset`: for compact `K ⊆ X` the compact-open
  neighbourhoods `N_X(K)` are directed under shrinking and cofinal among all open neighbourhoods.
- `CompactOpenFilter.exists_mem_simultaneous_shrink`: one member of `𝓕` removes all the finitely
  many bad overlap loci at once. `CompactOpenFilter.exists_simultaneous_lift` lifts a finite
  compact-open cover family of `T` to ambient compact opens whose union and overlaps lie in any
  prescribed open neighbourhoods. This is a lifting lemma. The filteredness of the lifted-tuple
  index `D` of the issue, and the cofinality of `D` that it gives, are left for part (b).

## Proof

Compact opens and their complements are clopen in the constructible topology, which is compact for
spectral spaces (`compactSpace_withConstructibleTopology`) and finer than the original topology.
Thus `T` and the traces `V ∩ T` are patch closed, hence compact. A patch-closed set disjoint from
`T` is disjoint from a member of the directed family `𝓕` by compactness. Quasi-sobriety of `T`
uses that the generic point of the closure of an irreducible subset of `T` lies in every open set
containing `T`.

## Scope

The space-valued colimit formula (b) of Hub #4112, which compares `colim_{U ∈ N_X(K)} F(U)` with
`(sheafPullback j F)(K)`, is not proved here. This module provides only its topological inputs.

`exists_mem_disjoint`, `mem_iff_core_subset`, `empty_mem_iff` and
`exists_mem_simultaneous_shrink` are adapted from `exists_shrink`, `filter_mem_iff`,
`empty_mem_iff` and `simultaneous_shrink` in
[Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843).
That draft works in an abstract compact space with a filter of clopens. Here it is restated for
compact-open filters of a spectral space and its constructible topology.
-/

public section

open Set TopologicalSpace Topology

universe u

namespace HigherToposTheory.ProOpenSheafRestriction

variable {X : Type u} [TopologicalSpace X]

/-! ### The constructible topology of a spectral space -/

/-- In a prespectral space the constructible topology is finer than the original topology. -/
theorem constructibleTopology_le [PrespectralSpace X] :
    constructibleTopology X ≤ ‹TopologicalSpace X› := by
  rw [TopologicalSpace.le_def]
  intro s hs
  rw [PrespectralSpace.isTopologicalBasis.open_eq_sUnion' hs]
  exact @isOpen_sUnion X (constructibleTopology X) _ fun t ht ↦
    ht.1.2.isOpen_constructibleTopology_of_isOpen ht.1.1

/-- A spectral space is compact in its constructible topology. -/
theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace (WithConstructibleTopology X) X _ (constructibleTopology X)
    _ (WithTopology.continuous_ofTopology _) _ (WithTopology.ofTopology_surjective _)

/-- A patch-closed subset of a spectral space is compact in the original topology. -/
theorem isCompact_of_isClosed_constructibleTopology [SpectralSpace X] {C : Set X}
    (hC : IsClosed[constructibleTopology X] C) : IsCompact C := by
  have := compactSpace_constructibleTopology (X := X)
  have h := @IsClosed.isCompact X (constructibleTopology X) C _ hC
  simpa using @IsCompact.image X X (constructibleTopology X) _ C id h
    (continuous_id_of_le constructibleTopology_le)

/-! ### Compact-open neighbourhoods -/

/-- The compact-open neighbourhoods `N_X(K)` of a subset `K ⊆ X`. -/
def nbhds (K : Set X) : Set (CompactOpen X) := {U | K ⊆ (U.1 : Set X)}

theorem mem_nbhds {K : Set X} {U : CompactOpen X} : U ∈ nbhds K ↔ K ⊆ (U.1 : Set X) := Iff.rfl

/-- `N_X(K)` is nonempty when `X` is compact. -/
theorem nbhds_nonempty [CompactSpace X] (K : Set X) : (nbhds K).Nonempty :=
  ⟨⊤, subset_univ K⟩

/-- `N_X(K)` is directed under shrinking. -/
theorem directedOn_nbhds [QuasiSeparatedSpace X] (K : Set X) :
    DirectedOn (· ≥ ·) (nbhds K) := fun U hU V hV ↦
  ⟨U ⊓ V, subset_inter hU hV, inf_le_left, inf_le_right⟩

/-- `N_X(K)` is cofinal among all open neighbourhoods of a compact `K`. -/
theorem exists_mem_nbhds_subset [PrespectralSpace X] {K W : Set X} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) : ∃ U ∈ nbhds K, (U.1 : Set X) ⊆ W := by
  obtain ⟨V, hVc, hVo, hKV, hVW⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hK hW hKW
  exact ⟨⟨⟨V, hVo⟩, hVc⟩, hKV, hVW⟩

/-! ### Compact-open filters -/

/-- A nonempty, finite-intersection-closed and upward-closed family of compact opens. Its
intersection is the pro-open subspace `CompactOpenFilter.core`. The improper filter is allowed.

For quasi-separated `X` this is equivalent to Mathlib's
`Order.PFilter (TopologicalSpace.CompactOpens X)`. Closure under binary intersections then amounts
to directedness under shrinking, given upward closure. This comparison is not formalized here. -/
structure CompactOpenFilter (X : Type u) [TopologicalSpace X] where
  /-- The compact opens belonging to the filter. -/
  carrier : Set (Set X)
  isOpen_of_mem : ∀ U ∈ carrier, IsOpen U
  isCompact_of_mem : ∀ U ∈ carrier, IsCompact U
  nonempty : carrier.Nonempty
  inter_mem : ∀ U ∈ carrier, ∀ V ∈ carrier, U ∩ V ∈ carrier
  mem_of_subset : ∀ U ∈ carrier, ∀ V : Set X, IsOpen V → IsCompact V → U ⊆ V → V ∈ carrier

namespace CompactOpenFilter

variable (𝓕 : CompactOpenFilter X)

/-- The pro-open subspace `T = ⋂ 𝓕` cut out by a compact-open filter. -/
def core : Set X := ⋂₀ 𝓕.carrier

theorem core_subset {U : Set X} (hU : U ∈ 𝓕.carrier) : 𝓕.core ⊆ U := sInter_subset_of_mem hU

theorem mem_core {x : X} : x ∈ 𝓕.core ↔ ∀ U ∈ 𝓕.carrier, x ∈ U := mem_sInter

/-- The members of `𝓕` are directed under shrinking. -/
theorem directed_val :
    Directed (· ⊇ ·) (fun U : 𝓕.carrier ↦ (U : Set X)) := fun U V ↦
  ⟨⟨U.1 ∩ V.1, 𝓕.inter_mem _ U.2 _ V.2⟩, inter_subset_left, inter_subset_right⟩

/-- The core is closed in the constructible topology. -/
theorem isClosed_constructibleTopology_core : IsClosed[constructibleTopology X] 𝓕.core :=
  @isClosed_sInter X (constructibleTopology X) _ fun U hU ↦
    (𝓕.isCompact_of_mem U hU).isClosed_constructibleTopology_of_isOpen (𝓕.isOpen_of_mem U hU)

variable [SpectralSpace X]

/-- Patch compactness: a patch-closed set disjoint from the core is disjoint from a single member
of the filter.

Adapted from `exists_shrink` in [Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843). -/
theorem exists_mem_disjoint {C : Set X} (hC : IsClosed[constructibleTopology X] C)
    (h : Disjoint C 𝓕.core) : ∃ U ∈ 𝓕.carrier, Disjoint C U := by
  have := compactSpace_constructibleTopology (X := X)
  have := 𝓕.nonempty.to_subtype
  obtain ⟨i, hi⟩ := @IsCompact.elim_directed_family_closed X (constructibleTopology X) C
    𝓕.carrier _ (@IsClosed.isCompact X (constructibleTopology X) C _ hC) (fun U ↦ U.1)
    (fun U ↦ (𝓕.isCompact_of_mem U.1 U.2).isClosed_constructibleTopology_of_isOpen
      (𝓕.isOpen_of_mem U.1 U.2))
    (by simpa only [core, sInter_eq_iInter] using h) 𝓕.directed_val
  exact ⟨i.1, i.2, hi⟩

/-- The core is compact. -/
theorem isCompact_core : IsCompact 𝓕.core :=
  isCompact_of_isClosed_constructibleTopology 𝓕.isClosed_constructibleTopology_core

/-- The trace of a compact open of `X` on the core is compact. -/
theorem isCompact_inter_core {V : Set X} (hVo : IsOpen V) (hVc : IsCompact V) :
    IsCompact (V ∩ 𝓕.core) :=
  isCompact_of_isClosed_constructibleTopology <|
    @IsClosed.inter X _ _ (constructibleTopology X)
      (hVc.isClosed_constructibleTopology_of_isOpen hVo) 𝓕.isClosed_constructibleTopology_core

/-- A compact open lies in the filter if and only if it contains the core.

Adapted from `filter_mem_iff` in [Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843). -/
theorem mem_iff_core_subset {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
    U ∈ 𝓕.carrier ↔ 𝓕.core ⊆ U := by
  refine ⟨𝓕.core_subset, fun h ↦ ?_⟩
  have hC : IsClosed[constructibleTopology X] Uᶜ :=
    @IsOpen.isClosed_compl X (constructibleTopology X) U
      (hUc.isOpen_constructibleTopology_of_isOpen hUo)
  obtain ⟨V, hV, hd⟩ := 𝓕.exists_mem_disjoint hC (disjoint_compl_left_iff_subset.mpr h)
  exact 𝓕.mem_of_subset V hV U hUo hUc (disjoint_compl_left_iff_subset.mp hd)

/-- `N_X(T) = 𝓕`: the compact-open neighbourhoods of the core are exactly the members of `𝓕`. -/
theorem mem_nbhds_core_iff (U : CompactOpen X) :
    U ∈ nbhds 𝓕.core ↔ (U.1 : Set X) ∈ 𝓕.carrier :=
  (𝓕.mem_iff_core_subset U.1.isOpen U.2).symm

/-- The core is empty if and only if the filter is improper.

Adapted from `empty_mem_iff` in [Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843). -/
theorem empty_mem_iff : ∅ ∈ 𝓕.carrier ↔ 𝓕.core = ∅ := by
  rw [𝓕.mem_iff_core_subset isOpen_empty isCompact_empty, subset_empty_iff]

/-! ### Compact opens of the core are traces -/

/-- Every compact open of the core is the trace of a compact open of `X` lying in any prescribed
ambient open neighbourhood. -/
theorem exists_trace_subset {K : Set 𝓕.core} (hKo : IsOpen K) (hKc : IsCompact K) {W : Set X}
    (hW : IsOpen W) (hKW : ((↑) '' K : Set X) ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ W ∧ (↑) ⁻¹' V = K := by
  obtain ⟨W₀, hW₀, rfl⟩ := isOpen_induced_iff.mp hKo
  have hsub : ((↑) '' ((↑) ⁻¹' W₀ : Set 𝓕.core) : Set X) ⊆ W ∩ W₀ :=
    subset_inter hKW (image_preimage_subset _ _)
  obtain ⟨V, hVc, hVo, hKV, hVW⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (Subtype.isCompact_iff.mp hKc) (hW.inter hW₀) hsub
  refine ⟨V, hVo, hVc, hVW.trans inter_subset_left, ?_⟩
  refine Subset.antisymm (fun x hx ↦ (hVW hx).2) fun x hx ↦ hKV ⟨x, hx, rfl⟩

/-- The trace of a compact open of `X` is a compact open of the core. -/
theorem isOpen_isCompact_trace {V : Set X} (hVo : IsOpen V) (hVc : IsCompact V) :
    IsOpen ((↑) ⁻¹' V : Set 𝓕.core) ∧ IsCompact ((↑) ⁻¹' V : Set 𝓕.core) := by
  refine ⟨hVo.preimage continuous_subtype_val, Subtype.isCompact_iff.mpr ?_⟩
  rw [Subtype.image_preimage_coe, inter_comm]
  exact 𝓕.isCompact_inter_core hVo hVc

/-- The compact opens of the core are exactly the traces of the compact opens of `X`. -/
theorem isOpen_isCompact_iff_exists_trace {K : Set 𝓕.core} :
    IsOpen K ∧ IsCompact K ↔ ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ (↑) ⁻¹' V = K := by
  refine ⟨fun ⟨hKo, hKc⟩ ↦ ?_, ?_⟩
  · obtain ⟨V, hVo, hVc, -, hV⟩ := 𝓕.exists_trace_subset hKo hKc isOpen_univ (subset_univ _)
    exact ⟨V, hVo, hVc, hV⟩
  · rintro ⟨V, hVo, hVc, rfl⟩
    exact 𝓕.isOpen_isCompact_trace hVo hVc

/-- The inclusion of the core is a spectral map. -/
theorem isSpectralMap_val : IsSpectralMap ((↑) : 𝓕.core → X) where
  toContinuous := continuous_subtype_val
  isCompact_preimage_of_isOpen _ hVo hVc := (𝓕.isOpen_isCompact_trace hVo hVc).2

/-! ### The core is spectral -/

/-- The core is quasi-sober: the generic point of the closure of an irreducible subset lies in
every member of the filter. -/
theorem quasiSober_core : QuasiSober 𝓕.core where
  sober {S} hS hS' := by
    let f : 𝓕.core → X := (↑)
    have hf : IsEmbedding f := IsEmbedding.subtypeVal
    have hS'' := hS.image f continuous_subtype_val.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober hS''.closure isClosed_closure
    obtain ⟨T, hT, rfl⟩ := hf.isInducing.isClosed_iff.mp hS'
    have hxT : x ∈ T := by
      rw [← hT.closure_eq]
      exact closure_mono (image_preimage_subset _ _) hx.mem
    have hxcore : x ∈ 𝓕.core := (𝓕.mem_core).mpr fun U hU ↦ by
      rw [hx.mem_open_set_iff (𝓕.isOpen_of_mem U hU)]
      obtain ⟨y, hy⟩ := hS''.1
      exact ⟨y, subset_closure hy, by
        obtain ⟨z, -, rfl⟩ := hy
        exact 𝓕.core_subset hU z.2⟩
    refine ⟨⟨x, hxcore⟩, ?_⟩
    change _ = _
    rw [hf.closure_eq_preimage_closure_image, image_singleton, show _ = _ from hx]
    apply image_injective.mpr hf.injective
    ext z
    simp only [image_preimage_eq_inter_range, mem_inter_iff, and_congr_left_iff]
    exact fun hy ↦ ⟨fun h ↦ hT.closure_eq ▸ closure_mono inter_subset_left h,
      fun h ↦ subset_closure ⟨h, hy⟩⟩

/-- The core is quasi-separated, since compact opens of the core are traces. -/
theorem quasiSeparatedSpace_core : QuasiSeparatedSpace 𝓕.core where
  inter_isCompact U V hUo hUc hVo hVc := by
    obtain ⟨U', hU'o, hU'c, rfl⟩ := 𝓕.isOpen_isCompact_iff_exists_trace.mp ⟨hUo, hUc⟩
    obtain ⟨V', hV'o, hV'c, rfl⟩ := 𝓕.isOpen_isCompact_iff_exists_trace.mp ⟨hVo, hVc⟩
    rw [← preimage_inter]
    exact (𝓕.isOpen_isCompact_trace (hU'o.inter hV'o)
      (QuasiSeparatedSpace.inter_isCompact U' V' hU'o hU'c hV'o hV'c)).2

/-- The pro-open subspace cut out by a compact-open filter is spectral. -/
theorem spectralSpace_core : SpectralSpace 𝓕.core where
  __ : CompactSpace 𝓕.core := isCompact_iff_compactSpace.mp 𝓕.isCompact_core
  __ := 𝓕.quasiSober_core
  __ := 𝓕.quasiSeparatedSpace_core
  __ := PrespectralSpace.of_isInducing _ IsInducing.subtypeVal 𝓕.isSpectralMap_val

/-! ### Simultaneous shrinking -/

/-- One member `U` of the filter removes all finitely many bad overlap loci at once. If the trace
on the core of each finite overlap `⋂_{i ∈ A j} V i` lies in the compact open `Q j`, then after
intersecting every `V i` with `U` the overlaps themselves lie in `Q j`. The traces of the `V i` on
the core do not change.

Adapted from [Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843). -/
theorem exists_mem_simultaneous_shrink {I : Type*} {J : Type*} [Finite J] (V : I → Set X)
    (hVo : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsCompact (V i)) (A : J → Finset I)
    (Q : J → Set X) (hQo : ∀ j, IsOpen (Q j)) (hQc : ∀ j, IsCompact (Q j))
    (htrace : ∀ j, (⋂ i ∈ A j, V i) ∩ 𝓕.core ⊆ Q j) :
    ∃ U ∈ 𝓕.carrier, (∀ i, IsOpen (V i ∩ U) ∧ IsCompact (V i ∩ U)) ∧
      (∀ i, V i ∩ U ∩ 𝓕.core = V i ∩ 𝓕.core) ∧
      ∀ j, (A j).Nonempty → (⋂ i ∈ A j, V i ∩ U) ⊆ Q j := by
  let bad : Set X := ⋃ j, (⋂ i ∈ A j, V i) \ Q j
  have hbad : IsClosed[constructibleTopology X] bad := by
    refine @isClosed_iUnion_of_finite X J (constructibleTopology X) _ _ fun j ↦ ?_
    refine @IsClosed.sdiff X _ _ (constructibleTopology X) ?_
      ((hQc j).isOpen_constructibleTopology_of_isOpen (hQo j))
    exact @isClosed_biInter X I (constructibleTopology X) _ _ fun i _ ↦
      (hVc i).isClosed_constructibleTopology_of_isOpen (hVo i)
  have hdisj : Disjoint bad 𝓕.core := by
    rw [Set.disjoint_left]
    intro x hx hxc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hj.2 (htrace j ⟨hj.1, hxc⟩)
  obtain ⟨U, hU, hd⟩ := 𝓕.exists_mem_disjoint hbad hdisj
  have hUo := 𝓕.isOpen_of_mem U hU
  refine ⟨U, hU, fun i ↦ ⟨(hVo i).inter hUo, ?_⟩, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · exact QuasiSeparatedSpace.inter_isCompact _ _ (hVo i) (hVc i) hUo (𝓕.isCompact_of_mem U hU)
  · rw [inter_assoc, inter_eq_right.mpr (𝓕.core_subset hU)]
  · intro x hx
    simp only [mem_iInter, mem_inter_iff] at hx
    obtain ⟨i₀, hi₀⟩ := hj
    by_contra hq
    refine Set.disjoint_left.mp hd (mem_iUnion.mpr ⟨j, ?_, hq⟩) (hx i₀ hi₀).2
    simp only [mem_iInter]
    exact fun i hi ↦ (hx i hi).1

/-- Lifting of tuples. A finite family `K` of compact opens of the core lifts to ambient
compact opens `U i` with `U i ∩ T = K i`, whose union lies in any prescribed open neighbourhood `W`
of `⋃ K i` and whose overlaps `⋂_{i ∈ S} U i` lie in any prescribed open neighbourhoods `W' S` of
the overlaps `⋂_{i ∈ S} K i`, for all nonempty `S`. Empty overlaps are allowed.

This is a lifting lemma only. The filteredness of the index of such tuples under simultaneous
shrinking is left for part (b) of Hub #4112. -/
theorem exists_simultaneous_lift {I : Type*} [Finite I] (K : I → Set 𝓕.core)
    (hKo : ∀ i, IsOpen (K i)) (hKc : ∀ i, IsCompact (K i)) {W : Set X} (hW : IsOpen W)
    (hKW : ∀ i, ((↑) '' K i : Set X) ⊆ W) (W' : Finset I → Set X) (hW' : ∀ S, IsOpen (W' S))
    (hKW' : ∀ S : Finset I, S.Nonempty → ((↑) '' (⋂ i ∈ S, K i) : Set X) ⊆ W' S) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ IsCompact (U i)) ∧
      (∀ i, ((↑) ⁻¹' U i : Set 𝓕.core) = K i) ∧ (⋃ i, U i) ⊆ W ∧
      ∀ S : Finset I, S.Nonempty → (⋂ i ∈ S, U i) ⊆ W' S := by
  have : Fintype I := Fintype.ofFinite I
  choose V hVo hVc hVW hVK using fun i ↦ 𝓕.exists_trace_subset (hKo i) (hKc i) hW (hKW i)
  -- Shrink each prescribed overlap neighbourhood to a compact open one.
  have hQ : ∀ S : {S : Finset I // S.Nonempty}, ∃ Q : Set X, IsOpen Q ∧ IsCompact Q ∧
      Q ⊆ W' S.1 ∧ (⋂ i ∈ S.1, V i) ∩ 𝓕.core ⊆ Q := by
    intro S
    have hc : IsCompact ((⋂ i ∈ S.1, V i) ∩ 𝓕.core) := by
      refine isCompact_of_isClosed_constructibleTopology ?_
      refine @IsClosed.inter X _ _ (constructibleTopology X) ?_
        𝓕.isClosed_constructibleTopology_core
      exact @isClosed_biInter X I (constructibleTopology X) _ _ fun i _ ↦
        (hVc i).isClosed_constructibleTopology_of_isOpen (hVo i)
    have hsub : (⋂ i ∈ S.1, V i) ∩ 𝓕.core ⊆ W' S.1 := by
      rintro x ⟨hx, hxc⟩
      refine hKW' S.1 S.2 ⟨⟨x, hxc⟩, ?_, rfl⟩
      simp only [mem_iInter] at hx ⊢
      intro i hi
      rw [← hVK i]
      exact hx i hi
    obtain ⟨Q, hQc, hQo, hQ₁, hQ₂⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between hc (hW' S.1) hsub
    exact ⟨Q, hQo, hQc, hQ₂, hQ₁⟩
  choose Q hQo hQc hQW hQ using hQ
  obtain ⟨U, hU, hUV, -, hUQ⟩ :=
    𝓕.exists_mem_simultaneous_shrink V hVo hVc (fun S ↦ S.1) Q hQo hQc hQ
  refine ⟨fun i ↦ V i ∩ U, hUV, fun i ↦ ?_, ?_, fun S hS ↦ (hUQ ⟨S, hS⟩ hS).trans (hQW _)⟩
  · rw [preimage_inter, hVK i, inter_eq_left]
    exact fun x _ ↦ 𝓕.core_subset hU x.2
  · exact iUnion_subset fun i ↦ inter_subset_left.trans (hVW i)

end CompactOpenFilter

end HigherToposTheory.ProOpenSheafRestriction
