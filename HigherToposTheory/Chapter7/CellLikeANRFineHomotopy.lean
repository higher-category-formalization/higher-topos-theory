module

public import HigherToposTheory.Chapter7.CellLikeANRGeometry
public import HigherToposTheory.Chapter7.CellLikeANRHaver

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Fine-homotopy foundations, Haver Lemma 2, and locally finite nerve domination

This module develops the geometric and point-set foundations for W. E. Haver, *Mappings between
ANRs that are fine homotopy equivalences*, Pacific J. Math. 58 (1975), pp. 457–461, specialized to
locally compact, `σ`-compact ANRs:

1. **Open covers, barycentric refinements, and star-refinements**
   (`exists_isBarycentricRefinement_of_metrizable`, `exists_isStarRefinement_of_metrizable`):
   every open cover of a metrizable space admits an open star-refinement (via two barycentric
   refinements constructed from locally finite refinements with closures inside cover members).
2. **Haver (1975), Lemma 2** (`exists_isUVInfinityStarRefinement`,
   `exists_isUVInfinityStarRefinement_chain`): for every closed `UV^∞`-mapping `p : C(X, Y)` onto a
   metrizable space `Y` and every open cover `α` of `Y`, there is an open cover `β` such that for
   each `B ∈ β` there exists `A ∈ α` with `CoverStar B β ⊆ A` and
   `p ⁻¹' CoverStar B β ↪ p ⁻¹' A` null-homotopic in `p ⁻¹' A`.
3. **ANR close-maps-are-`α`-homotopic** (`exists_cover_homotopic_of_close_anr`): using the closed
   embedding of a locally compact, `σ`-compact ANR `Y` into the convex space
   `ULift ((ℕ → I) × ℝ)` (`CellLikeANRGeometry.exists_isClosedEmbedding_hilbertCubeProdReal`),
   every open cover `α` of `Y` admits an open cover `β` such that any two `β`-close maps into `Y`
   are `α`-homotopic.
4. **Locally finite simplicial complexes and nerve domination**
   (`LocallyFiniteComplex`, `LocallyFiniteComplex.continuous_of_continuousOn_closedSimplex`,
   `exists_locallyFinite_nerve_domination_anr`): for every locally compact, `σ`-compact ANR `Y`
   and open cover `α` of `Y`, there exist a locally finite abstract simplicial complex `K` on `ℕ`,
   a partition-of-unity map `ψ : C(Y, K.Realization)`, and a continuous map
   `h : C(K.Realization, Y)` such that every closed simplex `|σ|` of `K` maps into some member of
   `α` and `h.comp ψ` is `α`-homotopic to `id_Y`.
-/

public section

open TopologicalSpace Topology Set
open HigherToposTheory.CellLikeANRGeometry
open HigherToposTheory.CellLikeANRHaver
open scoped unitInterval BigOperators

universe u v

namespace HigherToposTheory.CellLikeANRFineHomotopy

noncomputable section

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Open covers, star-refinements, and limited homotopies -/

section OpenCovers

variable {Y : Type u} [TopologicalSpace Y]

/-- An open cover of `Y` as a family of open subsets whose union is `Set.univ`. -/
@[expose] def IsOpenCover (α : Set (Set Y)) : Prop :=
  (∀ U ∈ α, IsOpen U) ∧ ⋃₀ α = Set.univ

/-- The star `St(S, α)` of a subset `S ⊆ Y` with respect to a family `α` of subsets of `Y`. -/
@[expose] def CoverStar (S : Set Y) (α : Set (Set Y)) : Set Y :=
  ⋃₀ {U ∈ α | (S ∩ U).Nonempty}

/-- `β` refines `α` if every member of `β` is contained in some member of `α`. -/
@[expose] def IsRefinement (β α : Set (Set Y)) : Prop :=
  ∀ V ∈ β, ∃ U ∈ α, V ⊆ U

/-- `β` barycentrically refines `α` if for every point `y : Y`, the star of `{y}` in `β` is
contained in some member of `α`. -/
@[expose] def IsBarycentricRefinement (β α : Set (Set Y)) : Prop :=
  ∀ y : Y, ∃ U ∈ α, CoverStar {y} β ⊆ U

/-- `β` star-refines `α` if for every `V ∈ β`, the star `St(V, β)` is contained in some member
of `α`. -/
@[expose] def IsStarRefinement (β α : Set (Set Y)) : Prop :=
  ∀ V ∈ β, ∃ U ∈ α, CoverStar V β ⊆ U

/-- Two continuous maps `f, g : C(Z, Y)` are `α`-close if for every `z : Z`, `f z` and `g z` lie
in a common member of `α`. -/
@[expose] def MapsClose {Z : Type v} [TopologicalSpace Z]
    (f g : C(Z, Y)) (α : Set (Set Y)) : Prop :=
  ∀ z : Z, ∃ U ∈ α, f z ∈ U ∧ g z ∈ U

omit [TopologicalSpace Y] in
theorem mem_coverStar_iff {S : Set Y} {α : Set (Set Y)} {y : Y} :
    y ∈ CoverStar S α ↔ ∃ U ∈ α, (S ∩ U).Nonempty ∧ y ∈ U := by
  simp [CoverStar, and_assoc]

omit [TopologicalSpace Y] in
theorem subset_coverStar_of_mem {V : Set Y} {α : Set (Set Y)} (hV : V ∈ α) :
    V ⊆ CoverStar V α := by
  intro y hy
  exact mem_coverStar_iff.2 ⟨V, hV, ⟨y, hy, hy⟩, hy⟩

omit [TopologicalSpace Y] in
theorem coverStar_mono {S₁ S₂ : Set Y} {α : Set (Set Y)} (hS : S₁ ⊆ S₂) :
    CoverStar S₁ α ⊆ CoverStar S₂ α := by
  intro y hy
  obtain ⟨U, hU, ⟨x, hx1, hxU⟩, hyU⟩ := mem_coverStar_iff.1 hy
  exact mem_coverStar_iff.2 ⟨U, hU, ⟨x, hS hx1, hxU⟩, hyU⟩

omit [TopologicalSpace Y] in
theorem IsRefinement.trans {γ β α : Set (Set Y)}
    (h1 : IsRefinement γ β) (h2 : IsRefinement β α) : IsRefinement γ α := by
  intro W hW
  obtain ⟨V, hV, hWV⟩ := h1 W hW
  obtain ⟨U, hU, hVU⟩ := h2 V hV
  exact ⟨U, hU, hWV.trans hVU⟩

omit [TopologicalSpace Y] in
theorem IsStarRefinement.isRefinement {β α : Set (Set Y)} (h : IsStarRefinement β α) :
    IsRefinement β α := by
  intro V hV
  obtain ⟨U, hU, hStar⟩ := h V hV
  exact ⟨U, hU, (subset_coverStar_of_mem hV).trans hStar⟩

omit [TopologicalSpace Y] in
theorem IsStarRefinement.trans_isRefinement {γ β α : Set (Set Y)}
    (h1 : IsStarRefinement γ β) (h2 : IsRefinement β α) : IsStarRefinement γ α := by
  intro W hW
  obtain ⟨V, hV, hWV⟩ := h1 W hW
  obtain ⟨U, hU, hVU⟩ := h2 V hV
  exact ⟨U, hU, hWV.trans hVU⟩

omit [TopologicalSpace Y] in
theorem IsRefinement.star_refinement_of_isStarRefinement {γ β α : Set (Set Y)}
    (h1 : IsRefinement γ β) (h2 : IsStarRefinement β α) : IsStarRefinement γ α := by
  intro W hW
  obtain ⟨V, hV, hWV⟩ := h1 W hW
  obtain ⟨U, hU, hVU⟩ := h2 V hV
  refine ⟨U, hU, fun y hy ↦ hVU ?_⟩
  obtain ⟨W', hW', ⟨x, hxW, hxW'⟩, hyW'⟩ := mem_coverStar_iff.1 hy
  obtain ⟨V', hV', hW'V'⟩ := h1 W' hW'
  exact mem_coverStar_iff.2 ⟨V', hV', ⟨x, hWV hxW, hW'V' hxW'⟩, hW'V' hyW'⟩

omit [TopologicalSpace Y] in
theorem IsBarycentricRefinement.star_of_comp {γ β α : Set (Set Y)}
    (hγβ : IsBarycentricRefinement γ β) (hβα : IsBarycentricRefinement β α)
    (hα_ne : α.Nonempty) : IsStarRefinement γ α := by
  intro G hG
  by_cases hGne : G.Nonempty
  · obtain ⟨x, hxG⟩ := hGne
    obtain ⟨A, hA, hStx⟩ := hβα x
    refine ⟨A, hA, fun y hy ↦ hStx ?_⟩
    obtain ⟨G', hG', ⟨z, hzG, hzG'⟩, hyG'⟩ := mem_coverStar_iff.1 hy
    obtain ⟨B, hB, hStz⟩ := hγβ z
    have hxB : x ∈ B := hStz (mem_coverStar_iff.2 ⟨G, hG, ⟨z, rfl, hzG⟩, hxG⟩)
    have hyB : y ∈ B := hStz (mem_coverStar_iff.2 ⟨G', hG', ⟨z, rfl, hzG'⟩, hyG'⟩)
    exact mem_coverStar_iff.2 ⟨B, hB, ⟨x, rfl, hxB⟩, hyB⟩
  · obtain ⟨A, hA⟩ := hα_ne
    refine ⟨A, hA, fun y hy ↦ ?_⟩
    obtain ⟨G', _, ⟨z, hzG, _⟩, _⟩ := mem_coverStar_iff.1 hy
    exact (hGne ⟨z, hzG⟩).elim

theorem IsOpenCover.preimage {X : Type u} [TopologicalSpace X] (p : C(X, Y))
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    IsOpenCover ((fun U ↦ p ⁻¹' U) '' α) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact (hα.1 U hU).preimage p.continuous
  · ext x
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨U, hU, hpxU⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ (p x))
      exact Set.mem_sUnion.2 ⟨p ⁻¹' U, ⟨U, hU, rfl⟩, hpxU⟩

theorem MapsClose.symm {Z : Type v} [TopologicalSpace Z] {f g : C(Z, Y)} {α : Set (Set Y)}
    (h : MapsClose f g α) : MapsClose g f α := fun z ↦ by
  obtain ⟨U, hU, hf, hg⟩ := h z
  exact ⟨U, hU, hg, hf⟩

theorem MapsClose.mono {Z : Type v} [TopologicalSpace Z] {f g : C(Z, Y)} {β α : Set (Set Y)}
    (h : MapsClose f g β) (hβα : IsRefinement β α) : MapsClose f g α := fun z ↦ by
  obtain ⟨V, hV, hf, hg⟩ := h z
  obtain ⟨U, hU, hVU⟩ := hβα V hV
  exact ⟨U, hU, hVU hf, hVU hg⟩

theorem MapsClose.trans_of_isStarRefinement {Z : Type v} [TopologicalSpace Z]
    {f g h : C(Z, Y)} {β α : Set (Set Y)}
    (h1 : MapsClose f g β) (h2 : MapsClose g h β) (hStar : IsStarRefinement β α) :
    MapsClose f h α := fun z ↦ by
  obtain ⟨V₁, hV₁, hf, hg₁⟩ := h1 z
  obtain ⟨V₂, hV₂, hg₂, hh⟩ := h2 z
  obtain ⟨U, hU, hSt⟩ := hStar V₁ hV₁
  refine ⟨U, hU, hSt (subset_coverStar_of_mem hV₁ hf),
    hSt (mem_coverStar_iff.2 ⟨V₂, hV₂, ⟨g z, hg₁, hg₂⟩, hh⟩)⟩

theorem homotopyLimitedBy_mono {A : Type u} [TopologicalSpace A] {f g : C(A, Y)}
    {H : f.Homotopy g} {β α : Set (Set Y)}
    (hH : HomotopyLimitedBy H β) (hβα : IsRefinement β α) :
    HomotopyLimitedBy H α := fun a ↦ by
  obtain ⟨V, hV, htrack⟩ := hH a
  obtain ⟨U, hU, hVU⟩ := hβα V hV
  exact ⟨U, hU, fun t ↦ hVU (htrack t)⟩

theorem homotopyLimitedBy_symm {A : Type u} [TopologicalSpace A] {f g : C(A, Y)}
    {H : f.Homotopy g} {α : Set (Set Y)} (hH : HomotopyLimitedBy H α) :
    HomotopyLimitedBy H.symm α := fun a ↦ by
  obtain ⟨U, hU, htrack⟩ := hH a
  exact ⟨U, hU, fun t ↦ htrack (unitInterval.symm t)⟩

theorem homotopyLimitedBy_trans_of_isStarRefinement {A : Type u} [TopologicalSpace A]
    {f g h : C(A, Y)} {H₁ : f.Homotopy g} {H₂ : g.Homotopy h} {β α : Set (Set Y)}
    (h1 : HomotopyLimitedBy H₁ β) (h2 : HomotopyLimitedBy H₂ β)
    (hStar : IsStarRefinement β α) :
    HomotopyLimitedBy (H₁.trans H₂) α := fun a ↦ by
  obtain ⟨V₁, hV₁, ht1⟩ := h1 a
  obtain ⟨V₂, hV₂, ht2⟩ := h2 a
  obtain ⟨U, hU, hSt⟩ := hStar V₁ hV₁
  have hg₁ : g a ∈ V₁ := by simpa [H₁.apply_one a] using ht1 1
  have hg₂ : g a ∈ V₂ := by simpa [H₂.apply_zero a] using ht2 0
  refine ⟨U, hU, fun t ↦ ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · exact hSt (subset_coverStar_of_mem hV₁ (ht1 _))
  · exact hSt (mem_coverStar_iff.2 ⟨V₂, hV₂, ⟨g a, hg₁, hg₂⟩, ht2 _⟩)

/-- Every open cover of a metrizable space admits a barycentric open refinement. -/
theorem exists_isBarycentricRefinement_of_metrizable [MetrizableSpace Y]
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ β : Set (Set Y), IsOpenCover β ∧ IsBarycentricRefinement β α := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  have : ParacompactSpace Y := inferInstance
  have hBall : ∀ y : Y, ∃ A ∈ α, ∃ r : ℝ, 0 < r ∧ Metric.closedBall y r ⊆ A := fun y ↦ by
    obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ y)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hα.1 A hA) y hyA
    exact ⟨A, hA, ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose A hA r hr hclBall using hBall
  obtain ⟨ι, W, hW_open, hW_cover, hW_lf, hW_ref⟩ :=
    ParacompactSpace.locallyFinite_refinement Y (fun y ↦ Metric.ball y (r y))
      (fun y ↦ Metric.isOpen_ball) (by
        rw [Set.eq_univ_iff_forall]
        intro y
        exact Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (hr y)⟩)
  choose idx hW_sub using hW_ref
  have hClSub : ∀ i : ι, closure (W i) ⊆ A (idx i) := fun i ↦
    (closure_minimal ((hW_sub i).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans
      (hclBall (idx i))
  have hCl_lf : LocallyFinite (fun i : ι ↦ closure (W i)) := hW_lf.closure
  let Iset : Y → Set ι := fun y ↦ {i : ι | y ∈ closure (W i)}
  have hIset_fin : ∀ y : Y, (Iset y).Finite := fun y ↦ by
    obtain ⟨O, hO_nhds, hO_fin⟩ := hCl_lf y
    exact hO_fin.subset fun i hi ↦ ⟨y, hi, mem_of_mem_nhds hO_nhds⟩
  let V : Y → Set Y := fun y ↦
    (⋂ i ∈ Iset y, A (idx i)) \ (⋃ i ∈ (Iset y)ᶜ, closure (W i))
  have hV_open : ∀ y : Y, IsOpen (V y) := fun y ↦ by
    have hOpen1 : IsOpen (⋂ i ∈ Iset y, A (idx i)) :=
      (hIset_fin y).isOpen_biInter fun i _ ↦ hα.1 _ (hA (idx i))
    have hClosed2 : IsClosed (⋃ i ∈ (Iset y)ᶜ, closure (W i)) := by
      rw [Set.biUnion_eq_iUnion]
      exact (hCl_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
    exact hOpen1.sdiff hClosed2
  have hyV : ∀ y : Y, y ∈ V y := fun y ↦ by
    refine ⟨Set.mem_iInter₂.2 fun i hi ↦ hClSub i hi, ?_⟩
    intro hmem
    obtain ⟨i, hi, hycl⟩ := Set.mem_iUnion₂.1 hmem
    exact hi hycl
  refine ⟨Set.range V, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hV_open y
  · ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.2 ⟨V y, ⟨y, rfl⟩, hyV y⟩⟩
  · intro z
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ z)
    refine ⟨A (idx i₀), hA (idx i₀), fun x hx ↦ ?_⟩
    obtain ⟨U, ⟨y, rfl⟩, ⟨w, hw1, hwV⟩, hxV⟩ := mem_coverStar_iff.1 hx
    have hwz : w = z := hw1
    subst hwz
    have hi₀_mem : i₀ ∈ Iset y := by
      by_contra hnot
      exact hwV.2 (Set.mem_iUnion₂.2 ⟨i₀, hnot, subset_closure hi₀⟩)
    exact Set.mem_iInter₂.1 hxV.1 i₀ hi₀_mem

/-- Every open cover of a metrizable space admits an open star-refinement. -/
theorem exists_isStarRefinement_of_metrizable [MetrizableSpace Y]
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ β : Set (Set Y), IsOpenCover β ∧ IsStarRefinement β α := by
  by_cases hα_ne : α.Nonempty
  · obtain ⟨γ, hγ_cov, hγα⟩ := exists_isBarycentricRefinement_of_metrizable hα
    obtain ⟨β, hβ_cov, hβγ⟩ := exists_isBarycentricRefinement_of_metrizable hγ_cov
    exact ⟨β, hβ_cov, hβγ.star_of_comp hγα hα_ne⟩
  · have hα_empty : α = ∅ := Set.not_nonempty_iff_eq_empty.1 hα_ne
    have hEmptyY : IsEmpty Y := by
      refine ⟨fun y ↦ ?_⟩
      have : y ∈ ⋃₀ α := hα.2.symm ▸ Set.mem_univ y
      rw [hα_empty, Set.sUnion_empty] at this
      exact this
    exact ⟨∅, ⟨fun _ h ↦ h.elim, by rw [Set.sUnion_empty]; exact Set.eq_univ_of_forall fun y ↦ (IsEmpty.false y).elim⟩,
      fun _ h ↦ h.elim⟩

end OpenCovers

/-! ### 2. Haver (1975), Lemma 2: `UV^∞` star-refinements -/

section HaverLemma2

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `β` is a `UV^∞` star-refinement of `α` with respect to `p : C(X, Y)` if for every `B ∈ β`,
there exists `A ∈ α` containing `CoverStar B β` such that the inclusion
`p ⁻¹' CoverStar B β ↪ p ⁻¹' A` is null-homotopic in `p ⁻¹' A`. -/
@[expose] def IsUVInfinityStarRefinement (p : C(X, Y)) (β α : Set (Set Y)) : Prop :=
  ∀ B ∈ β, ∃ A ∈ α, ∃ hBA : CoverStar B β ⊆ A,
    NullHomotopicIn (p ⁻¹' CoverStar B β) (p ⁻¹' A) (Set.preimage_mono hBA)

theorem IsUVInfinityStarRefinement.isStarRefinement {p : C(X, Y)} {β α : Set (Set Y)}
    (h : IsUVInfinityStarRefinement p β α) : IsStarRefinement β α := fun B hB ↦ by
  obtain ⟨A, hA, hBA, -⟩ := h B hB
  exact ⟨A, hA, hBA⟩

theorem nullHomotopicIn_mono {V₁ V₂ U : Set X} {h1 : V₁ ⊆ V₂} {h2 : V₂ ⊆ U}
    (hNull : NullHomotopicIn V₂ U h2) :
    NullHomotopicIn V₁ U (h1.trans h2) := by
  obtain ⟨u₀, hHom⟩ := hNull
  refine ⟨u₀, ?_⟩
  let incl : C(V₁, V₂) := ⟨fun v ↦ ⟨v.1, h1 v.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hComp : (⟨fun v : V₁ ↦ ⟨v.1, (h1.trans h2) v.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(V₁, U)) =
      (⟨fun v : V₂ ↦ ⟨v.1, h2 v.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(V₂, U)).comp incl :=
    rfl
  have hConst : (ContinuousMap.const V₁ u₀) = (ContinuousMap.const V₂ u₀).comp incl := rfl
  rw [hComp, hConst]
  exact hHom.comp (ContinuousMap.Homotopic.refl incl)

/-- **Haver (1975), Lemma 2.** For every closed `UV^∞`-mapping `p : C(X, Y)` onto a metrizable
space `Y` and every open cover `α` of `Y`, there exists an open cover `β` of `Y` that is a
`UV^∞` star-refinement of `α`. -/
theorem exists_isUVInfinityStarRefinement [MetrizableSpace Y]
    {p : C(X, Y)} (hp_closed : IsClosedMap p) (hUV : IsUVInfinityMap p)
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ β : Set (Set Y), IsOpenCover β ∧ IsUVInfinityStarRefinement p β α := by
  have hFiber : ∀ y : Y, ∃ A ∈ α, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∃ hWA : W ⊆ A, NullHomotopicIn (p ⁻¹' W) (p ⁻¹' A) (Set.preimage_mono hWA) := by
    intro y
    obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ y)
    have hPreOpen : IsOpen (p ⁻¹' A) := (hα.1 A hA).preimage p.continuous
    have hFibSub : p ⁻¹' {y} ⊆ p ⁻¹' A := fun x hx ↦ by
      change p x ∈ A; rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; rwa [hx]
    obtain ⟨V, hV_open, hFibV, hVA, hNullV⟩ := (hUV.2 y).2 (p ⁻¹' A) hPreOpen hFibSub
    let W : Set Y := (p '' Vᶜ)ᶜ ∩ A
    have hW_open : IsOpen W :=
      (hp_closed Vᶜ hV_open.isClosed_compl).isOpen_compl.inter (hα.1 A hA)
    have hyW : y ∈ W := by
      refine ⟨?_, hyA⟩
      rintro ⟨x, hxVc, hpxy⟩
      exact hxVc (hFibV hpxy)
    have hPreW : p ⁻¹' W ⊆ V := fun x hx ↦ by
      by_contra hnot
      exact hx.1 ⟨x, hnot, rfl⟩
    have hWA : W ⊆ A := Set.inter_subset_right
    refine ⟨A, hA, W, hW_open, hyW, hWA, nullHomotopicIn_mono (h1 := hPreW) (h2 := hVA) hNullV⟩
  choose A hA W hW_open hyW hWA hNullW using hFiber
  have hW_cov : IsOpenCover (Set.range W) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; exact hW_open y
    · ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.2 ⟨W y, ⟨y, rfl⟩, hyW y⟩⟩
  obtain ⟨β, hβ_cov, hβ_star⟩ := exists_isStarRefinement_of_metrizable hW_cov
  refine ⟨β, hβ_cov, fun B hB ↦ ?_⟩
  obtain ⟨_, ⟨y, rfl⟩, hStW⟩ := hβ_star B hB
  refine ⟨A y, hA y, hStW.trans (hWA y),
    nullHomotopicIn_mono (h1 := Set.preimage_mono hStW) (h2 := Set.preimage_mono (hWA y)) (hNullW y)⟩

/-- Iterating Haver's Lemma 2 produces a descending sequence of open covers `𝒰 : ℕ → Set (Set Y)`
starting at `𝒰 0 = α` where each `𝒰 (n + 1)` is a `UV^∞` star-refinement of `𝒰 n`. -/
theorem exists_isUVInfinityStarRefinement_chain [MetrizableSpace Y]
    {p : C(X, Y)} (hp_closed : IsClosedMap p) (hUV : IsUVInfinityMap p)
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ 𝒰 : ℕ → Set (Set Y), 𝒰 0 = α ∧ (∀ n, IsOpenCover (𝒰 n)) ∧
      ∀ n, IsUVInfinityStarRefinement p (𝒰 (n + 1)) (𝒰 n) := by
  let step : {β : Set (Set Y) // IsOpenCover β} → {γ : Set (Set Y) // IsOpenCover γ} :=
    fun β ↦
      let h := exists_isUVInfinityStarRefinement hp_closed hUV β.2
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → {β : Set (Set Y) // IsOpenCover β} :=
    Nat.rec ⟨α, hα⟩ (fun _ prev ↦ step prev)
  refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2, fun n ↦ ?_⟩
  exact (exists_isUVInfinityStarRefinement hp_closed hUV (seq n).2).choose_spec.2

end HaverLemma2

/-! ### 3. Convex geometry in `ULift ((ℕ → I) × ℝ)` and ANR close-maps homotopy -/

section ConvexHilbertProd

/-- Ambient locally compact convex model space `ULift.{u} ((ℕ → I) × ℝ)`. -/
private abbrev AmbientE : Type u := ULift.{u} ((ℕ → I) × ℝ)

/-- Basic convex open box in `AmbientE.{u}` controlled by the first `N` coordinates and the real
coordinate. -/
private def hilbertBox (N : ℕ) (e₀ : AmbientE.{u}) (δ : ℝ) : Set AmbientE.{u} :=
  {e : AmbientE.{u} |
    (∀ i : Fin N, abs ((e.down.1 i.1 : ℝ) - (e₀.down.1 i.1 : ℝ)) < δ) ∧
      abs (e.down.2 - e₀.down.2) < δ}

private theorem isOpen_hilbertBox (N : ℕ) (e₀ : AmbientE.{u}) (δ : ℝ) :
    IsOpen (hilbertBox N e₀ δ) := by
  have h1 : IsOpen {e : AmbientE.{u} |
      ∀ i : Fin N, abs ((e.down.1 i.1 : ℝ) - (e₀.down.1 i.1 : ℝ)) < δ} := by
    have hEq : {e : AmbientE.{u} |
        ∀ i : Fin N, abs ((e.down.1 i.1 : ℝ) - (e₀.down.1 i.1 : ℝ)) < δ} =
        ⋂ i : Fin N, {e : AmbientE.{u} |
          abs ((e.down.1 i.1 : ℝ) - (e₀.down.1 i.1 : ℝ)) < δ} := by
      ext e; simp
    rw [hEq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    exact isOpen_lt
      (((continuous_subtype_val.comp ((continuous_apply i.1).comp
        (continuous_fst.comp continuous_uliftDown))).sub continuous_const).abs)
      continuous_const
  have h2 : IsOpen {e : AmbientE.{u} | abs (e.down.2 - e₀.down.2) < δ} :=
    isOpen_lt (((continuous_snd.comp continuous_uliftDown).sub continuous_const).abs) continuous_const
  exact h1.inter h2

private theorem mem_hilbertBox_self {N : ℕ} {e₀ : AmbientE.{u}} {δ : ℝ} (hδ : 0 < δ) :
    e₀ ∈ hilbertBox N e₀ δ := by
  refine ⟨fun _ ↦ ?_, ?_⟩ <;> simpa using hδ

private theorem exists_hilbertBox_subset {W : Set AmbientE.{u}} {e₀ : AmbientE.{u}}
    (hW : IsOpen W) (he₀ : e₀ ∈ W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ hilbertBox N e₀ δ ⊆ W := by
  let W' : Set ((ℕ → I) × ℝ) := ULift.up ⁻¹' W
  have hW' : IsOpen W' := hW.preimage continuous_uliftUp
  have hmem : e₀.down ∈ W' := he₀
  have hProdNhds : W' ∈ 𝓝 e₀.down.1 ×ˢ 𝓝 e₀.down.2 := by
    rw [← nhds_prod_eq]
    exact hW'.mem_nhds hmem
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hProdSub⟩ := Filter.mem_prod_iff.1 hProdNhds
  obtain ⟨δ₂, hδ₂_pos, hBall₂⟩ := Metric.mem_nhds_iff.1 hU₂_nhds
  have hU₁_pi : U₁ ∈ Filter.pi (fun n ↦ 𝓝 (e₀.down.1 n)) := by
    rw [← nhds_pi]
    exact hU₁_nhds
  obtain ⟨s, hs_fin, O, hO_nhds, hPiSub⟩ := Filter.mem_pi.1 hU₁_pi
  have hCoordRad : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ (n ∈ s → Metric.ball (e₀.down.1 n) ε ⊆ O n) := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.1 (hO_nhds n)
      exact ⟨ε, hε, fun _ ↦ hSub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hn h).elim⟩
  choose ε hε_pos hε_sub using hCoordRad
  let sFin : Finset ℕ := hs_fin.toFinset
  let N : ℕ := sFin.sup id + 1
  let rads : Finset ℝ := insert δ₂ (sFin.image ε)
  have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := rads.min' hrads_ne
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff rads hrads_ne).2 fun r hr ↦ ?_
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact hδ₂_pos
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hr'
      exact hε_pos n
  have hδ_le_δ₂ : δ ≤ δ₂ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_le_ε : ∀ n ∈ s, δ ≤ ε n := fun n hn ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hs_fin.mem_toFinset.2 hn)))
  refine ⟨N, δ, hδ_pos, fun e he ↦ ?_⟩
  have h1 : e.down.1 ∈ U₁ := by
    refine hPiSub fun n hn ↦ hε_sub n hn ?_
    have hn_lt : n < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hs_fin.mem_toFinset.2 hn))
    have hlt := he.1 ⟨n, hn_lt⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hlt.trans_le (hδ_le_ε n hn)
  have h2 : e.down.2 ∈ U₂ := by
    refine hBall₂ ?_
    rw [Metric.mem_ball, Real.dist_eq]
    exact he.2.trans_le hδ_le_δ₂
  exact hProdSub ⟨h1, h2⟩

/-- Straight-line interpolation in `AmbientE.{u}`. -/
private def hilbertLerp (e₁ e₂ : AmbientE.{u}) (t : I) : AmbientE.{u} :=
  ULift.up
    (fun n ↦ ⟨(1 - (t : ℝ)) * (e₁.down.1 n : ℝ) + (t : ℝ) * (e₂.down.1 n : ℝ), by
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have h1 : (0 : ℝ) ≤ e₁.down.1 n := (e₁.down.1 n).2.1
      have h2 : (e₁.down.1 n : ℝ) ≤ 1 := (e₁.down.1 n).2.2
      have h3 : (0 : ℝ) ≤ e₂.down.1 n := (e₂.down.1 n).2.1
      have h4 : (e₂.down.1 n : ℝ) ≤ 1 := (e₂.down.1 n).2.2
      constructor <;> nlinarith⟩,
     (1 - (t : ℝ)) * e₁.down.2 + (t : ℝ) * e₂.down.2)

private theorem hilbertLerp_zero (e₁ e₂ : AmbientE.{u}) : hilbertLerp e₁ e₂ 0 = e₁ := by
  apply ULift.ext
  apply Prod.ext
  · funext n; apply Subtype.ext; simp [hilbertLerp]
  · simp [hilbertLerp]

private theorem hilbertLerp_one (e₁ e₂ : AmbientE.{u}) : hilbertLerp e₁ e₂ 1 = e₂ := by
  apply ULift.ext
  apply Prod.ext
  · funext n; apply Subtype.ext; simp [hilbertLerp]
  · simp [hilbertLerp]

private theorem continuous_hilbertLerp {Z : Type*} [TopologicalSpace Z]
    {f g : Z → AmbientE.{u}} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : I × Z ↦ hilbertLerp (f p.2) (g p.2) p.1) := by
  refine continuous_uliftUp.comp (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun n ↦ Continuous.subtype_mk ?_ _
    have ht : Continuous (fun p : I × Z ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hf_n : Continuous (fun p : I × Z ↦ ((f p.2).down.1 n : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply n).comp
        (continuous_fst.comp (continuous_uliftDown.comp (hf.comp continuous_snd))))
    have hg_n : Continuous (fun p : I × Z ↦ ((g p.2).down.1 n : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply n).comp
        (continuous_fst.comp (continuous_uliftDown.comp (hg.comp continuous_snd))))
    exact ((continuous_const.sub ht).mul hf_n).add (ht.mul hg_n)
  · have ht : Continuous (fun p : I × Z ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hf_r : Continuous (fun p : I × Z ↦ (f p.2).down.2) :=
      continuous_snd.comp (continuous_uliftDown.comp (hf.comp continuous_snd))
    have hg_r : Continuous (fun p : I × Z ↦ (g p.2).down.2) :=
      continuous_snd.comp (continuous_uliftDown.comp (hg.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hf_r).add (ht.mul hg_r)

private theorem hilbertLerp_mem_hilbertBox {N : ℕ} {e₀ e₁ e₂ : AmbientE.{u}} {δ : ℝ}
    (h1 : e₁ ∈ hilbertBox N e₀ δ) (h2 : e₂ ∈ hilbertBox N e₀ δ) (t : I) :
    hilbertLerp e₁ e₂ t ∈ hilbertBox N e₀ δ := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h_aux : ∀ a b c : ℝ, abs (a - c) < δ → abs (b - c) < δ →
      abs (((1 - (t : ℝ)) * a + (t : ℝ) * b) - c) < δ := by
    intro a b c ha hb
    have hEq : (1 - (t : ℝ)) * a + (t : ℝ) * b - c =
        (1 - (t : ℝ)) * (a - c) + (t : ℝ) * (b - c) := by ring
    rw [hEq]
    calc abs ((1 - (t : ℝ)) * (a - c) + (t : ℝ) * (b - c))
        ≤ abs ((1 - (t : ℝ)) * (a - c)) + abs ((t : ℝ) * (b - c)) := abs_add_le _ _
      _ = (1 - (t : ℝ)) * abs (a - c) + (t : ℝ) * abs (b - c) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
      _ < (1 - (t : ℝ)) * δ + (t : ℝ) * δ := by
          by_cases hteq : (t : ℝ) = 0
          · rw [hteq]; linarith
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm hteq)
            have h1le : (1 - (t : ℝ)) * abs (a - c) ≤ (1 - (t : ℝ)) * δ :=
              mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 ht1)
            have h2lt : (t : ℝ) * abs (b - c) < (t : ℝ) * δ :=
              mul_lt_mul_of_pos_left hb htpos
            linarith
      _ = δ := by ring
  exact ⟨fun i ↦ h_aux _ _ _ (h1.1 i) (h2.1 i), h_aux _ _ _ h1.2 h2.2⟩

/-- Finite convex combination in `AmbientE.{u}` over a `Finset`. -/
private def hilbertFinsetComb {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (v : ι → AmbientE.{u}) : AmbientE.{u} :=
  ULift.up
    (fun n ↦ ⟨∑ i ∈ s, w i * ((v i).down.1 n : ℝ), by
      constructor
      · exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) ((v i).down.1 n).2.1
      · calc ∑ i ∈ s, w i * ((v i).down.1 n : ℝ)
            ≤ ∑ i ∈ s, w i * 1 :=
              Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left ((v i).down.1 n).2.2 (hw0 i hi)
          _ = ∑ i ∈ s, w i := by simp
          _ = 1 := hw1⟩,
     ∑ i ∈ s, w i * (v i).down.2)

private theorem hilbertFinsetComb_mem_hilbertBox {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {hw0 : ∀ i ∈ s, 0 ≤ w i} {hw1 : ∑ i ∈ s, w i = 1} {v : ι → AmbientE.{u}}
    {N : ℕ} {e₀ : AmbientE.{u}} {δ : ℝ}
    (hv : ∀ i ∈ s, w i ≠ 0 → v i ∈ hilbertBox N e₀ δ) :
    hilbertFinsetComb s w hw0 hw1 v ∈ hilbertBox N e₀ δ := by
  have h_aux : ∀ (a : ι → ℝ) (c : ℝ), (∀ i ∈ s, w i ≠ 0 → abs (a i - c) < δ) →
      abs ((∑ i ∈ s, w i * a i) - c) < δ := by
    intro a c ha
    have hEq : (∑ i ∈ s, w i * a i) - c = ∑ i ∈ s, w i * (a i - c) := by
      calc (∑ i ∈ s, w i * a i) - c
          = (∑ i ∈ s, w i * a i) - (∑ i ∈ s, w i) * c := by rw [hw1, one_mul]
        _ = (∑ i ∈ s, w i * a i) - ∑ i ∈ s, w i * c := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * a i - w i * c) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i ∈ s, w i * (a i - c) := Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hEq]
    have hTri : abs (∑ i ∈ s, w i * (a i - c)) ≤ ∑ i ∈ s, abs (w i * (a i - c)) :=
      Finset.abs_sum_le_sum_abs _ _
    have hExistsPos : ∃ i ∈ s, 0 < w i := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hw0 i hi)
      linarith
    obtain ⟨i₀, hi₀s, hi₀pos⟩ := hExistsPos
    have hLt : ∑ i ∈ s, abs (w i * (a i - c)) < ∑ i ∈ s, w i * δ := by
      refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀s, ?_⟩
      · rw [abs_mul, abs_of_nonneg (hw0 i hi)]
        by_cases hwi : w i = 0
        · simp [hwi]
        · exact mul_le_mul_of_nonneg_left (ha i hi hwi).le (hw0 i hi)
      · rw [abs_mul, abs_of_nonneg (hw0 i₀ hi₀s)]
        exact mul_lt_mul_of_pos_left (ha i₀ hi₀s hi₀pos.ne') hi₀pos
    have hSumδ : ∑ i ∈ s, w i * δ = δ := by rw [← Finset.sum_mul, hw1, one_mul]
    linarith
  exact ⟨fun k ↦ h_aux (fun i ↦ ((v i).down.1 k.1 : ℝ)) _ (fun i hi hwi ↦ (hv i hi hwi).1 k),
    h_aux (fun i ↦ (v i).down.2) _ (fun i hi hwi ↦ (hv i hi hwi).2)⟩

/-- **ANR close-maps-are-`α`-homotopic.** For any locally compact, `σ`-compact ANR `Y` and any
open cover `α` of `Y`, there exists an open cover `β` of `Y` such that any two `β`-close
continuous maps `f, g : C(Z, Y)` are homotopic via a homotopy limited by `α`. -/
theorem exists_cover_homotopic_of_close_anr {Y : Type u} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [SigmaCompactSpace Y] (hY : IsAbsoluteNeighborhoodRetract Y)
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ β : Set (Set Y), IsOpenCover β ∧
      ∀ {Z : Type u} [TopologicalSpace Z] (f g : C(Z, Y)),
        MapsClose f g β → ∃ H : f.Homotopy g, HomotopyLimitedBy H α := by
  have : MetrizableSpace Y := hY.metrizableSpace
  have : MetrizableSpace AmbientE.{u} := Homeomorph.ulift.isEmbedding.metrizableSpace
  let : MetricSpace AmbientE.{u} := metrizableSpaceMetric AmbientE.{u}
  obtain ⟨j, hj⟩ := exists_isClosedEmbedding_hilbertCubeProdReal Y
  obtain ⟨O, hO_open, hO_range, r, hr⟩ := hY.2 AmbientE.{u} j hj
  have hBox : ∀ y : Y, ∃ A ∈ α, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
      ∃ hBO : hilbertBox N (j y) δ ⊆ O,
        ∀ e (he : e ∈ hilbertBox N (j y) δ), r ⟨e, hBO he⟩ ∈ A := by
    intro y
    obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ y)
    let W : Set AmbientE.{u} := Subtype.val '' (r ⁻¹' A)
    have hW_open : IsOpen W := hO_open.isOpenMap_subtype_val _ ((hα.1 A hA).preimage r.continuous)
    have hjyO : j y ∈ O := hO_range ⟨y, rfl⟩
    have hjyW : j y ∈ W := ⟨⟨j y, hjyO⟩, by change r ⟨j y, hjyO⟩ ∈ A; rwa [hr y hjyO], rfl⟩
    obtain ⟨N, δ, hδ, hSubW⟩ := exists_hilbertBox_subset hW_open hjyW
    have hBO : hilbertBox N (j y) δ ⊆ O := fun e he ↦ by
      obtain ⟨⟨e', he'O⟩, -, rfl⟩ := hSubW he
      exact he'O
    refine ⟨A, hA, N, δ, hδ, hBO, fun e he ↦ ?_⟩
    obtain ⟨⟨e', he'O⟩, hre', hEq⟩ := hSubW he
    have hSubEq : (⟨e, hBO he⟩ : O) = ⟨e', he'O⟩ := Subtype.ext hEq.symm
    rw [hSubEq]
    exact hre'
  choose A hA N δ hδ hBO hBA using hBox
  let V : Y → Set Y := fun y ↦ j ⁻¹' hilbertBox (N y) (j y) (δ y)
  have hV_open : ∀ y : Y, IsOpen (V y) := fun y ↦
    (isOpen_hilbertBox (N y) (j y) (δ y)).preimage hj.continuous
  refine ⟨Set.range V, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩; exact hV_open y
  · ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.2
      ⟨V y, ⟨y, rfl⟩, mem_hilbertBox_self (hδ y)⟩⟩
  · intro Z _ f g hClose
    have hMemO : ∀ p : I × Z, hilbertLerp (j (f p.2)) (j (g p.2)) p.1 ∈ O := fun ⟨t, z⟩ ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hfV, hgV⟩ := hClose z
      exact hBO y (hilbertLerp_mem_hilbertBox hfV hgV t)
    let H : f.Homotopy g :=
      { toFun := fun p ↦ r ⟨hilbertLerp (j (f p.2)) (j (g p.2)) p.1, hMemO p⟩
        continuous_toFun := r.continuous.comp
          ((continuous_hilbertLerp (hj.continuous.comp f.continuous)
            (hj.continuous.comp g.continuous)).subtype_mk hMemO)
        map_zero_left := fun z ↦ by
          have h0 : hilbertLerp (j (f z)) (j (g z)) 0 = j (f z) := hilbertLerp_zero _ _
          have hSub : (⟨hilbertLerp (j (f z)) (j (g z)) 0, hMemO (0, z)⟩ : O) =
              ⟨j (f z), h0 ▸ hMemO (0, z)⟩ := Subtype.ext h0
          change r ⟨hilbertLerp (j (f z)) (j (g z)) 0, hMemO (0, z)⟩ = f z
          rw [hSub]
          exact hr (f z) _
        map_one_left := fun z ↦ by
          have h1 : hilbertLerp (j (f z)) (j (g z)) 1 = j (g z) := hilbertLerp_one _ _
          have hSub : (⟨hilbertLerp (j (f z)) (j (g z)) 1, hMemO (1, z)⟩ : O) =
              ⟨j (g z), h1 ▸ hMemO (1, z)⟩ := Subtype.ext h1
          change r ⟨hilbertLerp (j (f z)) (j (g z)) 1, hMemO (1, z)⟩ = g z
          rw [hSub]
          exact hr (g z) _ }
    refine ⟨H, fun z ↦ ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, hfV, hgV⟩ := hClose z
    exact ⟨A y, hA y, fun t ↦ hBA y _ (hilbertLerp_mem_hilbertBox hfV hgV t)⟩

end ConvexHilbertProd

/-! ### 4. Locally finite abstract simplicial complexes and ANR nerve domination -/

section LocallyFiniteNerve

/-- A locally finite abstract simplicial complex on vertex type `V`: a downward-closed family of
nonempty finite subsets of `V` in which every vertex belongs to only finitely many simplices. -/
structure LocallyFiniteComplex (V : Type*) where
  simplices : Set (Finset V)
  nonempty_of_mem : ∀ {κ}, κ ∈ simplices → κ.Nonempty
  down_closed : ∀ {κ τ}, κ ∈ simplices → τ ⊆ κ → τ.Nonempty → τ ∈ simplices
  locally_finite : ∀ v : V, {κ ∈ simplices | v ∈ κ}.Finite

namespace LocallyFiniteComplex

variable {V : Type*} (K : LocallyFiniteComplex V)

/-- Geometric realization `|K|` of a locally finite simplicial complex `K`, equipped with the
subspace topology inside the product space `V → ℝ`. Because `K` is locally finite, this coincides
with the weak (CW) topology on closed simplices. -/
@[expose] def Realization : Set (V → ℝ) :=
  {f : V → ℝ | (∀ v, 0 ≤ f v) ∧ ∃ κ ∈ K.simplices, (∀ v, f v ≠ 0 → v ∈ κ) ∧ ∑ v ∈ κ, f v = 1}

/-- The closed geometric simplex `|σ| ⊆ |K|` associated to a finite vertex set `σ`. -/
@[expose] def closedSimplex (κ : Finset V) : Set K.Realization :=
  {x : K.Realization | ∀ v, x.1 v ≠ 0 → v ∈ κ}

/-- The finite set of simplices of `K` containing a given vertex `v`. -/
def starSimplices (v : V) : Finset (Finset V) :=
  (K.locally_finite v).toFinset

theorem mem_starSimplices {v : V} {κ : Finset V} :
    κ ∈ K.starSimplices v ↔ κ ∈ K.simplices ∧ v ∈ κ :=
  Set.Finite.mem_toFinset _

/-- Every point of `K.Realization` has at least one strictly positive barycentric coordinate. -/
theorem exists_pos_coord (x : K.Realization) : ∃ v : V, 0 < x.1 v := by
  obtain ⟨hnn, κ, -, -, hsum⟩ := x.2
  by_contra hnone
  push Not at hnone
  have h0 : ∑ v ∈ κ, x.1 v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ le_antisymm (hnone v) (hnn v)
  linarith

/-- For any `x ∈ |K|`, if `x.1` is supported in `σ`, then `∑ v ∈ σ, x.1 v = 1`. -/
theorem sum_eq_one_of_mem_closedSimplex {κ : Finset V} {x : K.Realization}
    (hx : x ∈ K.closedSimplex κ) : ∑ v ∈ κ, x.1 v = 1 := by
  classical
  obtain ⟨-, τ, -, hτ_supp, hτ_sum⟩ := x.2
  have h1 : ∑ v ∈ κ, x.1 v = ∑ v ∈ κ ∩ τ, x.1 v := by
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦ ?_).symm
    by_contra hne
    exact hnot (Finset.mem_inter.2 ⟨hv, hτ_supp v hne⟩)
  have h2 : ∑ v ∈ τ, x.1 v = ∑ v ∈ κ ∩ τ, x.1 v := by
    refine (Finset.sum_subset Finset.inter_subset_right fun v hv hnot ↦ ?_).symm
    by_contra hne
    exact hnot (Finset.mem_inter.2 ⟨hx v hne, hv⟩)
  linarith

theorem coord_le_one (x : K.Realization) (v : V) : x.1 v ≤ 1 := by
  obtain ⟨hnn, κ, -, hsupp, hsum⟩ := x.2
  by_cases hv : v ∈ κ
  · calc x.1 v ≤ ∑ w ∈ κ, x.1 w := Finset.single_le_sum (fun w _ ↦ hnn w) hv
      _ = 1 := hsum
  · have h0 : x.1 v = 0 := by
      by_contra hne
      exact hv (hsupp v hne)
    linarith

theorem isClosed_closedSimplex (κ : Finset V) : IsClosed (K.closedSimplex κ) := by
  have hEq : K.closedSimplex κ = ⋂ (v : V) (_ : v ∉ κ), {x : K.Realization | x.1 v = 0} := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iInter₂.2 fun v hv ↦ ?_
      by_contra hne
      exact hv (hx v hne)
    · intro hx v hne
      by_contra hv
      exact hne (Set.mem_iInter₂.1 hx v hv)
  rw [hEq]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

theorem isCompact_closedSimplex (κ : Finset V) : IsCompact (K.closedSimplex κ) := by
  classical
  let box : Set (V → ℝ) := Set.univ.pi fun v ↦ if v ∈ κ then Set.Icc (0 : ℝ) 1 else {0}
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun v ↦ by split_ifs <;> [exact isCompact_Icc; exact isCompact_singleton]
  have hFinClosed : IsClosed (Subtype.val '' K.closedSimplex κ) := by
    have hEq : Subtype.val '' K.closedSimplex κ =
        ⋃ τ ∈ κ.powerset.filter (fun τ ↦ τ ∈ K.simplices),
          box ∩ {f : V → ℝ | (∀ v, f v ≠ 0 → v ∈ τ) ∧ ∑ v ∈ τ, f v = 1} := by
      ext f
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hnn, τ, hτK, hτsupp, hτsum⟩ := x.2
        let τ' := κ ∩ τ
        have hτ'ne : τ'.Nonempty := by
          obtain ⟨v, hvpos⟩ := K.exists_pos_coord x
          exact ⟨v, Finset.mem_inter.2 ⟨hx v hvpos.ne', hτsupp v hvpos.ne'⟩⟩
        have hτ'K : τ' ∈ K.simplices := K.down_closed hτK Finset.inter_subset_right hτ'ne
        refine Set.mem_iUnion₂.2 ⟨τ', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_left, hτ'K⟩, ?_, ?_, ?_⟩
        · intro v _
          dsimp only
          split_ifs with hv
          · exact ⟨hnn v, K.coord_le_one x v⟩
          · change x.1 v = 0; by_contra hne; exact hv (hx v hne)
        · intro v hne
          exact Finset.mem_inter.2 ⟨hx v hne, hτsupp v hne⟩
        · rw [← hτsum]
          refine Finset.sum_subset Finset.inter_subset_right fun v hv hnot ↦ ?_
          by_contra hne
          exact hnot (Finset.mem_inter.2 ⟨hx v hne, hv⟩)
      · intro hf
        obtain ⟨τ, hτ, hfbox, hτsupp, hτsum⟩ := Set.mem_iUnion₂.1 hf
        obtain ⟨hτκ, hτK⟩ := Finset.mem_filter.1 hτ
        have hτκ' : τ ⊆ κ := Finset.mem_powerset.1 hτκ
        have hnn : ∀ v, 0 ≤ f v := fun v ↦ by
          have hv := hfbox v trivial
          dsimp only at hv
          split_ifs at hv with hmem
          · exact hv.1
          · exact le_of_eq (Set.mem_singleton_iff.1 hv).symm
        exact ⟨⟨f, hnn, τ, hτK, hτsupp, hτsum⟩, fun v hne ↦ hτκ' (hτsupp v hne), rfl⟩
    rw [hEq]
    refine (Finset.finite_toSet _).isClosed_biUnion fun τ _ ↦ ?_
    have hC1 : IsClosed {f : V → ℝ | ∀ v, f v ≠ 0 → v ∈ τ} := by
      have hS : {f : V → ℝ | ∀ v, f v ≠ 0 → v ∈ τ} =
          ⋂ (v : V) (_ : v ∉ τ), {f : V → ℝ | f v = 0} := by
        ext f; constructor
        · intro h; refine Set.mem_iInter₂.2 fun v hv ↦ by by_contra hne; exact hv (h v hne)
        · intro h v hne; by_contra hv; exact hne (Set.mem_iInter₂.1 h v hv)
      rw [hS]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply v) continuous_const
    have hC2 : IsClosed {f : V → ℝ | ∑ v ∈ τ, f v = 1} :=
      isClosed_eq (continuous_finset_sum_real τ (fun v (f : V → ℝ) ↦ f v) fun v _ ↦ continuous_apply v)
        continuous_const
    exact hbox_comp.isClosed.inter (hC1.inter hC2)
  have hSub : Subtype.val '' K.closedSimplex κ ⊆ box := by
    rintro _ ⟨x, hx, rfl⟩ v _
    dsimp only
    split_ifs with hv
    · exact ⟨x.2.1 v, K.coord_le_one x v⟩
    · change x.1 v = 0; by_contra hne; exact hv (hx v hne)
  exact IsEmbedding.subtypeVal.isCompact_iff.2 (hbox_comp.of_isClosed_subset hFinClosed hSub)

/-- **Pasting lemma on locally finite simplicial complexes.** A map `φ : |K| → Z` into any
topological space `Z` is continuous if (and only if) its restriction to every closed simplex
`|κ|` (`κ ∈ K.simplices`) is continuous. -/
theorem continuous_of_continuousOn_closedSimplex {Z : Type*} [TopologicalSpace Z]
    {φ : K.Realization → Z} (hφ : ∀ κ ∈ K.simplices, ContinuousOn φ (K.closedSimplex κ)) :
    Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨v₀, hv₀⟩ := K.exists_pos_coord x
  let U : Set K.Realization := {y : K.Realization | 0 < y.1 v₀}
  have hU_open : IsOpen U := isOpen_lt continuous_const ((continuous_apply v₀).comp continuous_subtype_val)
  have hxU : x ∈ U := hv₀
  let starUnion : Set K.Realization := ⋃ κ ∈ K.starSimplices v₀, K.closedSimplex κ
  have hU_sub : U ⊆ starUnion := fun y hy ↦ by
    obtain ⟨-, κ, hκK, hκsupp, -⟩ := y.2
    have hv₀κ : v₀ ∈ κ := hκsupp v₀ hy.ne'
    exact Set.mem_iUnion₂.2 ⟨κ, K.mem_starSimplices.2 ⟨hκK, hv₀κ⟩, hκsupp⟩
  have hContUnion : ContinuousOn φ starUnion := by
    have hInd : ∀ F : Finset (Finset V), (∀ κ ∈ F, κ ∈ K.simplices) →
        ContinuousOn φ (⋃ κ ∈ F, K.closedSimplex κ) := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty =>
        intro _; simp
      | insert a s ha ih =>
        intro hMem
        have hEq : (⋃ κ ∈ insert a s, K.closedSimplex κ) =
            K.closedSimplex a ∪ ⋃ κ ∈ s, K.closedSimplex κ := by
          ext y; simp
        rw [hEq]
        refine (hφ a (hMem a (Finset.mem_insert_self a s))).union_of_isClosed
          (ih fun κ hκ ↦ hMem κ (Finset.mem_insert_of_mem hκ))
          (K.isClosed_closedSimplex a)
          ((Finset.finite_toSet s).isClosed_biUnion fun κ _ ↦ K.isClosed_closedSimplex κ)
    exact hInd (K.starSimplices v₀) fun κ hκ ↦ (K.mem_starSimplices.1 hκ).1
  exact (hContUnion.mono hU_sub).continuousAt (hU_open.mem_nhds hxU)

/-- Local maximum dimension `D(σ) = max {τ.card - 1 | τ ∈ K.simplices, σ ⊆ τ}` of simplices
containing a nonempty simplex `κ` (or `0` if none). -/
def maxDim (κ : Finset V) : ℕ :=
  if hne : κ.Nonempty then
    (@Finset.filter _ (fun τ : Finset V ↦ κ ⊆ τ) (Classical.decPred _)
      (K.starSimplices hne.choose)).sup (fun τ ↦ τ.card - 1)
  else 0

theorem card_sub_one_le_maxDim {κ τ : Finset V} (hτ : τ ∈ K.simplices) (hκτ : κ ⊆ τ)
    (hκne : κ.Nonempty) : τ.card - 1 ≤ K.maxDim κ := by
  dsimp only [maxDim]
  rw [dite_eq_left hκne]
  refine Finset.le_sup (f := fun τ : Finset V ↦ τ.card - 1) ?_
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2
    ⟨K.mem_starSimplices.2 ⟨hτ, hκτ hκne.choose_spec⟩, hκτ⟩

theorem maxDim_anti {κ₁ κ₂ : Finset V} (h12 : κ₁ ⊆ κ₂) (h1ne : κ₁.Nonempty) :
    K.maxDim κ₂ ≤ K.maxDim κ₁ := by
  have h2ne : κ₂.Nonempty := h1ne.mono h12
  dsimp only [maxDim]
  rw [dite_eq_left h2ne, dite_eq_left h1ne]
  refine Finset.sup_le fun τ hτ ↦ ?_
  obtain ⟨hτStar, hκ₂τ⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hτ
  have hτK : τ ∈ K.simplices := (K.mem_starSimplices.1 hτStar).1
  refine Finset.le_sup (f := fun τ : Finset V ↦ τ.card - 1) ?_
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2
    ⟨K.mem_starSimplices.2 ⟨hτK, hκ₂τ (h12 h1ne.choose_spec)⟩, h12.trans hκ₂τ⟩

theorem maxDim_le {κ : Finset V} {d : ℕ}
    (h : ∀ τ ∈ K.simplices, κ ⊆ τ → τ.card - 1 ≤ d) : K.maxDim κ ≤ d := by
  dsimp only [maxDim]
  split_ifs with hne
  · refine Finset.sup_le fun τ hτ ↦ ?_
    obtain ⟨hτStar, hκτ⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hτ
    exact h τ (K.mem_starSimplices.1 hτStar).1 hκτ
  · exact Nat.zero_le d

end LocallyFiniteComplex

/-- **Locally finite nerve domination for locally compact, `σ`-compact ANRs.**
For every locally compact, `σ`-compact ANR `Y` and every open cover `α` of `Y`, there exist a
locally finite abstract simplicial complex `K` on `ℕ`, a continuous partition-of-unity map
`ψ : C(Y, K.Realization)`, and a continuous map `h : C(K.Realization, Y)` such that:
1. every closed simplex `|κ|` (`κ ∈ K.simplices`) maps under `h` into some member of `α`, and
2. `h.comp ψ` is homotopic to `id_Y` via a homotopy limited by `α`. -/
theorem exists_locallyFinite_nerve_domination_anr {Y : Type u} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [SigmaCompactSpace Y] (hY : IsAbsoluteNeighborhoodRetract Y)
    {α : Set (Set Y)} (hα : IsOpenCover α) :
    ∃ (K : LocallyFiniteComplex ℕ) (ψ : C(Y, K.Realization)) (h : C(K.Realization, Y)),
      (∀ κ ∈ K.simplices, ∃ A ∈ α, h '' K.closedSimplex κ ⊆ A) ∧
      ∃ H : (h.comp ψ).Homotopy (ContinuousMap.id Y), HomotopyLimitedBy H α := by
  have : MetrizableSpace Y := hY.metrizableSpace
  let : MetricSpace Y := metrizableSpaceMetric Y
  have : ParacompactSpace Y := inferInstance
  have : MetrizableSpace AmbientE.{u} := Homeomorph.ulift.isEmbedding.metrizableSpace
  let : MetricSpace AmbientE.{u} := metrizableSpaceMetric AmbientE.{u}
  obtain ⟨j, hj⟩ := exists_isClosedEmbedding_hilbertCubeProdReal Y
  obtain ⟨O, hO_open, hO_range, r, hr⟩ := hY.2 AmbientE.{u} j hj
  -- Step 1: For each `y : Y`, pick a convex box `B_y ⊆ O` with `r(B_y) ⊆ A_y ∈ α`.
  have hBox : ∀ y : Y, ∃ A ∈ α, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
      ∃ hBO : hilbertBox N (j y) δ ⊆ O,
        ∀ e (he : e ∈ hilbertBox N (j y) δ), r ⟨e, hBO he⟩ ∈ A := by
    intro y
    obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ y)
    let W : Set AmbientE.{u} := Subtype.val '' (r ⁻¹' A)
    have hW_open : IsOpen W := hO_open.isOpenMap_subtype_val _ ((hα.1 A hA).preimage r.continuous)
    have hjyO : j y ∈ O := hO_range ⟨y, rfl⟩
    have hjyW : j y ∈ W := ⟨⟨j y, hjyO⟩, by change r ⟨j y, hjyO⟩ ∈ A; rwa [hr y hjyO], rfl⟩
    obtain ⟨N, δ, hδ, hSubW⟩ := exists_hilbertBox_subset hW_open hjyW
    have hBO : hilbertBox N (j y) δ ⊆ O := fun e he ↦ by
      obtain ⟨⟨e', he'O⟩, -, rfl⟩ := hSubW he
      exact he'O
    refine ⟨A, hA, N, δ, hδ, hBO, fun e he ↦ ?_⟩
    obtain ⟨⟨e', he'O⟩, hre', hEq⟩ := hSubW he
    have hSubEq : (⟨e, hBO he⟩ : O) = ⟨e', he'O⟩ := Subtype.ext hEq.symm
    rw [hSubEq]
    exact hre'
  choose A hA N δ hδ hBO hBA using hBox
  let boxPre : Y → Set Y := fun y ↦ j ⁻¹' hilbertBox (N y) (j y) (δ y)
  have hBoxCov : IsOpenCover (Set.range boxPre) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; exact (isOpen_hilbertBox _ _ _).preimage hj.continuous
    · ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.2
        ⟨boxPre y, ⟨y, rfl⟩, mem_hilbertBox_self (hδ y)⟩⟩
  -- Step 2: Take a star-refinement `γ` of `{boxPre y}`, then refine by precompact open sets.
  obtain ⟨γ, hγ_cov, hγ_star⟩ := exists_isStarRefinement_of_metrizable hBoxCov
  have hPrecomp : ∀ y : Y, ∃ G ∈ γ, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ IsCompact (closure U) ∧ U ⊆ G := by
    intro y
    obtain ⟨G, hG, hyG⟩ := Set.mem_sUnion.1 (hγ_cov.2.symm ▸ Set.mem_univ y)
    obtain ⟨L, hL_comp, hyL_int, hLG⟩ :=
      exists_compact_between isCompact_singleton (hγ_cov.1 G hG) (Set.singleton_subset_iff.2 hyG)
    refine ⟨G, hG, interior L, isOpen_interior, hyL_int rfl,
      hL_comp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL_comp.isClosed),
      interior_subset.trans hLG⟩
  choose Gy hGy Uy hUy_open hyUy hUy_comp hUy_sub using hPrecomp
  obtain ⟨ι, W₀, hW₀_open, hW₀_cover, hW₀_lf, hW₀_ref⟩ :=
    ParacompactSpace.locallyFinite_refinement Y Uy hUy_open (by
      rw [Set.eq_univ_iff_forall]; intro y; exact Set.mem_iUnion.2 ⟨y, hyUy y⟩)
  -- Step 3: Index the nonempty members of `W₀` by `ℕ` using `σ`-compactness.
  let NonemptyIdx := {i : ι // (W₀ i).Nonempty}
  have hNonemptyIdx_countable : Countable NonemptyIdx := by
    have hSub : Set.univ = ⋃ n : ℕ, {i : NonemptyIdx | (W₀ i.1 ∩ compactCovering Y n).Nonempty} := by
      ext ⟨i, ⟨y, hy⟩⟩
      refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (iUnion_compactCovering Y ▸ Set.mem_univ y)
      exact Set.mem_iUnion.2 ⟨n, ⟨y, hy, hn⟩⟩
    have hFin : ∀ n : ℕ, {i : NonemptyIdx | (W₀ i.1 ∩ compactCovering Y n).Nonempty}.Finite := fun n ↦ by
      have hComp := isCompact_compactCovering Y n
      have hFin_ι : {i : ι | (W₀ i ∩ compactCovering Y n).Nonempty}.Finite := by
        have hLocal : ∀ y : Y, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ {i : ι | (W₀ i ∩ O).Nonempty}.Finite := by
          intro y
          obtain ⟨O, hO_nhds, hO_fin⟩ := hW₀_lf y
          obtain ⟨O', hO'O, hO'_open, hyO'⟩ := mem_nhds_iff.1 hO_nhds
          exact ⟨O', hO'_open, hyO', hO_fin.subset fun i hi ↦ hi.mono (Set.inter_subset_inter_right _ hO'O)⟩
        choose O hO_open hyO hO_fin using hLocal
        obtain ⟨F, hF⟩ := hComp.elim_finite_subcover O hO_open fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyO y⟩
        refine (F.finite_toSet.biUnion fun y _ ↦ hO_fin y).subset fun i hi ↦ ?_
        obtain ⟨x, hxW, hxK⟩ := hi
        obtain ⟨y, hyF, hxO⟩ := Set.mem_iUnion₂.1 (hF hxK)
        exact Set.mem_iUnion₂.2 ⟨y, hyF, ⟨x, hxW, hxO⟩⟩
      exact hFin_ι.preimage Subtype.val_injective.injOn
    have hCountSet : (Set.univ : Set NonemptyIdx).Countable := by
      rw [hSub]
      exact Set.countable_iUnion fun n ↦ (hFin n).countable
    exact Set.countable_univ_iff.1 hCountSet
  obtain ⟨enc, henc_inj⟩ := @Countable.exists_injective_nat NonemptyIdx hNonemptyIdx_countable
  classical
  let W : ℕ → Set Y := fun n ↦
    if h : ∃ i : NonemptyIdx, enc i = n then W₀ h.choose.1 else ∅
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ by
    dsimp only [W]; split_ifs; exact hW₀_open _; exact isOpen_empty
  have hW_cover : ⋃ n : ℕ, W n = Set.univ := by
    ext y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hW₀_cover.symm ▸ Set.mem_univ y)
    let i' : NonemptyIdx := ⟨i, ⟨y, hi⟩⟩
    refine Set.mem_iUnion.2 ⟨enc i', ?_⟩
    dsimp only [W]
    rw [dite_eq_left ⟨i', rfl⟩]
    have hEq : (⟨i', rfl⟩ : ∃ k : NonemptyIdx, enc k = enc i').choose = i' :=
      henc_inj (⟨i', rfl⟩ : ∃ k : NonemptyIdx, enc k = enc i').choose_spec
    rw [hEq]
    exact hi
  have hW_lf : LocallyFinite W := fun y ↦ by
    obtain ⟨U, hU_nhds, hU_fin⟩ := hW₀_lf y
    refine ⟨U, hU_nhds, ?_⟩
    have hSub : {n : ℕ | (W n ∩ U).Nonempty} ⊆
        (fun i : NonemptyIdx ↦ enc i) '' {i : NonemptyIdx | (W₀ i.1 ∩ U).Nonempty} := by
      intro n hn
      change ((if h : ∃ i : NonemptyIdx, enc i = n then W₀ h.choose.1 else ∅) ∩ U).Nonempty at hn
      split_ifs at hn with h
      · exact ⟨h.choose, hn, h.choose_spec⟩
      · simp at hn
    exact ((hU_fin.preimage Subtype.val_injective.injOn).image _).subset hSub
  have hW_precomp : ∀ n : ℕ, IsCompact (closure (W n)) := fun n ↦ by
    dsimp only [W]
    split_ifs with h
    · obtain ⟨y, hy⟩ := hW₀_ref h.choose.1
      exact (hUy_comp y).of_isClosed_subset isClosed_closure
        (closure_minimal (hy.trans subset_closure) isClosed_closure)
    · rw [closure_empty]; exact isCompact_empty
  have hW_ref_γ : ∀ n : ℕ, (W n).Nonempty → ∃ G ∈ γ, W n ⊆ G := fun n hn ↦ by
    dsimp only [W] at hn ⊢
    split_ifs at hn ⊢ with h
    · obtain ⟨y, hy⟩ := hW₀_ref h.choose.1
      exact ⟨Gy y, hGy y, hy.trans (hUy_sub y)⟩
    · exact (Set.not_nonempty_empty hn).elim
  -- Step 4: Nerve `K : LocallyFiniteComplex ℕ` is locally finite because each `closure (W n)` is compact!
  have hStarFin : ∀ n : ℕ, {m : ℕ | (W n ∩ W m).Nonempty}.Finite := fun n ↦ by
    have hComp := hW_precomp n
    have hLocal : ∀ y : Y, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ {m : ℕ | (W m ∩ O).Nonempty}.Finite := by
      intro y
      obtain ⟨O, hO_nhds, hO_fin⟩ := hW_lf y
      obtain ⟨O', hO'O, hO'_open, hyO'⟩ := mem_nhds_iff.1 hO_nhds
      exact ⟨O', hO'_open, hyO', hO_fin.subset fun m hm ↦ hm.mono (Set.inter_subset_inter_right _ hO'O)⟩
    choose O hO_open hyO hO_fin using hLocal
    obtain ⟨F, hF⟩ := hComp.elim_finite_subcover O hO_open fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyO y⟩
    refine (F.finite_toSet.biUnion fun y _ ↦ hO_fin y).subset fun m hm ↦ ?_
    obtain ⟨x, hxWn, hxWm⟩ := hm
    obtain ⟨y, hyF, hxO⟩ := Set.mem_iUnion₂.1 (hF (subset_closure hxWn))
    exact Set.mem_iUnion₂.2 ⟨y, hyF, ⟨x, hxWm, hxO⟩⟩
  let K : LocallyFiniteComplex ℕ :=
    { simplices := {κ : Finset ℕ | κ.Nonempty ∧ (⋂ n ∈ κ, W n).Nonempty}
      nonempty_of_mem := fun h ↦ h.1
      down_closed := fun h hτκ hτne ↦
        ⟨hτne, h.2.mono fun y hy ↦ Set.mem_iInter₂.2 fun n hn ↦ Set.mem_iInter₂.1 hy n (hτκ hn)⟩
      locally_finite := fun n ↦ by
        let S : Finset ℕ := (hStarFin n).toFinset
        refine (Finset.finite_toSet S.powerset).subset fun κ hκ ↦ ?_
        rw [Finset.mem_coe, Finset.mem_powerset]
        intro m hm
        rw [Set.Finite.mem_toFinset]
        obtain ⟨y, hy⟩ := hκ.1.2
        exact ⟨y, Set.mem_iInter₂.1 hy n hκ.2, Set.mem_iInter₂.1 hy m hm⟩ }
  -- Step 5: Pick a vertex witness `v n ∈ W n` for every active vertex `n`, and verify every simplex
  -- lies in a single convex box `boxPre y`.
  have hSimplexBox : ∀ κ ∈ K.simplices, ∃ y : Y, ∀ n ∈ κ, W n ⊆ boxPre y := by
    intro κ hκ
    obtain ⟨n₀, hn₀κ⟩ := hκ.1
    obtain ⟨z, hz⟩ := hκ.2
    have hWn₀_ne : (W n₀).Nonempty := ⟨z, Set.mem_iInter₂.1 hz n₀ hn₀κ⟩
    obtain ⟨G₀, hG₀, hWn₀G₀⟩ := hW_ref_γ n₀ hWn₀_ne
    obtain ⟨_, ⟨y, rfl⟩, hStG₀⟩ := hγ_star G₀ hG₀
    refine ⟨y, fun n hnκ ↦ ?_⟩
    have hWn_ne : (W n).Nonempty := ⟨z, Set.mem_iInter₂.1 hz n hnκ⟩
    obtain ⟨G, hG, hWnG⟩ := hW_ref_γ n hWn_ne
    exact hWnG.trans fun x hx ↦ hStG₀ (mem_coverStar_iff.2
      ⟨G, hG, ⟨z, hWn₀G₀ (Set.mem_iInter₂.1 hz n₀ hn₀κ), hWnG (Set.mem_iInter₂.1 hz n hnκ)⟩, hx⟩)
  -- Vertex points `vPt n : AmbientE.{u}` (using `j (witness)` when `(W n).Nonempty`, else dummy).
  let dummyE : AmbientE.{u} := ULift.up (fun _ ↦ 0, 0)
  let vPt : ℕ → AmbientE.{u} := fun n ↦
    if h : (W n).Nonempty then j h.choose else dummyE
  have hvPt_mem : ∀ {n : ℕ} {y : Y}, (W n).Nonempty → W n ⊆ boxPre y →
      vPt n ∈ hilbertBox (N y) (j y) (δ y) := by
    intro n y hne hSub
    dsimp only [vPt]
    rw [dite_eq_left hne]
    exact hSub hne.choose_spec
  -- Step 6: Partition of unity `ψ : C(Y, K.Realization)`.
  let φ : ℕ → Y → ℝ := fun n y ↦
    if (W n)ᶜ.Nonempty then min 1 (Metric.infDist y (W n)ᶜ) else if y ∈ W n then 1 else 0
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦ by
    dsimp only [φ]
    split_ifs with hc
    · exact continuous_const.min (Metric.continuous_infDist_pt _)
    · have hWuniv : W n = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hc; exact hc
      simp only [hWuniv, Set.mem_univ, ↓reduceIte]
      exact continuous_const
  have hφ_nonneg : ∀ n y, 0 ≤ φ n y := fun n y ↦ by
    dsimp only [φ]
    split_ifs
    · exact le_min zero_le_one Metric.infDist_nonneg
    · exact zero_le_one
    · exact le_refl 0
  have hφ_pos_iff : ∀ n y, 0 < φ n y ↔ y ∈ W n := fun n y ↦ by
    dsimp only [φ]
    split_ifs with hc hy
    · rw [lt_min_iff]
      refine ⟨fun h ↦ ?_, fun hyW ↦ ⟨zero_lt_one, ?_⟩⟩
      · by_contra hnot
        have h0 : Metric.infDist y (W n)ᶜ = 0 := Metric.infDist_zero_of_mem hnot
        linarith [h.2]
      · exact ((hW_open n).isClosed_compl.notMem_iff_infDist_pos hc).1 (by simpa using hyW)
    · exact ⟨fun _ ↦ hy, fun _ ↦ zero_lt_one⟩
    · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hy h).elim⟩
  have hφ_zero_of_notMem : ∀ n y, y ∉ W n → φ n y = 0 := fun n y hy ↦
    le_antisymm (not_lt.1 fun hpos ↦ hy ((hφ_pos_iff n y).1 hpos)) (hφ_nonneg n y)
  let total : Y → ℝ := fun y ↦ ∑' n : ℕ, φ n y
  have hLocalSum : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ F : Finset ℕ,
      ∀ z ∈ U, total z = ∑ n ∈ F, φ n z := by
    intro y
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := hW_lf y
    obtain ⟨U, hUU₀, hU_open, hyU⟩ := mem_nhds_iff.1 hU₀_nhds
    refine ⟨U, hU_open, hyU, hU₀_fin.toFinset, fun z hzU ↦ ?_⟩
    refine tsum_eq_sum fun n hn ↦ ?_
    refine hφ_zero_of_notMem n z fun hzW ↦ hn ?_
    exact hU₀_fin.mem_toFinset.2 ⟨z, hzW, hUU₀ hzU⟩
  have htotal_cont : Continuous total := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    obtain ⟨U, hU_open, hyU, F, hEqU⟩ := hLocalSum y
    have hContF : ContinuousAt (fun z ↦ ∑ n ∈ F, φ n z) y :=
      (continuous_finset_sum_real F φ fun n _ ↦ hφ_cont n).continuousAt
    exact hContF.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ (hEqU z hz).symm)
  have hSupp_y : ∀ y : Y, {n : ℕ | y ∈ W n}.Finite := fun y ↦ by
    obtain ⟨U, hU_nhds, hU_fin⟩ := hW_lf y
    exact hU_fin.subset fun n hn ↦ ⟨y, hn, mem_of_mem_nhds hU_nhds⟩
  have htotal_pos : ∀ y : Y, 0 < total y := fun y ↦ by
    let F : Finset ℕ := (hSupp_y y).toFinset
    have hTsum : total y = ∑ n ∈ F, φ n y := by
      refine tsum_eq_sum fun n hn ↦ ?_
      exact hφ_zero_of_notMem n y fun hmem ↦ hn ((hSupp_y y).mem_toFinset.2 hmem)
    rw [hTsum]
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ y)
    exact lt_of_lt_of_le ((hφ_pos_iff n₀ y).2 hn₀)
      (Finset.single_le_sum (fun n _ ↦ hφ_nonneg n y) ((hSupp_y y).mem_toFinset.2 hn₀))
  let ψFun : Y → ℕ → ℝ := fun y n ↦ φ n y / total y
  have hψ_mem : ∀ y : Y, ψFun y ∈ K.Realization := fun y ↦ by
    let κ : Finset ℕ := (hSupp_y y).toFinset
    have hκne : κ.Nonempty := by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ y)
      exact ⟨n, (hSupp_y y).mem_toFinset.2 hn⟩
    have hκK : κ ∈ K.simplices :=
      ⟨hκne, ⟨y, Set.mem_iInter₂.2 fun n hn ↦ (hSupp_y y).mem_toFinset.1 hn⟩⟩
    have hκsupp : ∀ n, ψFun y n ≠ 0 → n ∈ κ := fun n hne ↦ by
      rw [Set.Finite.mem_toFinset]
      by_contra hnot
      exact hne (by simp [ψFun, hφ_zero_of_notMem n y hnot])
    have hκsum : ∑ n ∈ κ, ψFun y n = 1 := by
      have hTsum : total y = ∑ n ∈ κ, φ n y := by
        refine tsum_eq_sum fun n hn ↦ ?_
        refine hφ_zero_of_notMem n y fun hmem ↦ hn ((hSupp_y y).mem_toFinset.2 hmem)
      dsimp only [ψFun]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hTsum, mul_inv_cancel₀ (htotal_pos y).ne']
    exact ⟨fun n ↦ div_nonneg (hφ_nonneg n y) (htotal_pos y).le, κ, hκK, hκsupp, hκsum⟩
  let ψ : C(Y, K.Realization) :=
    ⟨fun y ↦ ⟨ψFun y, hψ_mem y⟩,
      (continuous_pi fun n ↦ (hφ_cont n).div htotal_cont fun y ↦ (htotal_pos y).ne').subtype_mk _⟩
  -- Step 7: Affine map `hE : K.Realization → AmbientE.{u}` into `O`, then retract `h := r ∘ hE`.
  have hSupportFin : ∀ x : K.Realization, {n : ℕ | x.1 n ≠ 0}.Finite := fun x ↦ by
    obtain ⟨-, κ, -, hsupp, -⟩ := x.2
    exact κ.finite_toSet.subset fun n hn ↦ hsupp n hn
  let suppFin : K.Realization → Finset ℕ := fun x ↦ (hSupportFin x).toFinset
  have hSuppSimplex : ∀ x : K.Realization, suppFin x ∈ K.simplices := fun x ↦ by
    obtain ⟨-, κ, hκK, hsupp, -⟩ := x.2
    obtain ⟨v₀, hv₀⟩ := K.exists_pos_coord x
    have hSub : suppFin x ⊆ κ := fun n hn ↦ hsupp n ((hSupportFin x).mem_toFinset.1 hn)
    have hNe : (suppFin x).Nonempty := ⟨v₀, (hSupportFin x).mem_toFinset.2 hv₀.ne'⟩
    exact K.down_closed hκK hSub hNe
  have hSuppSum : ∀ x : K.Realization, ∑ n ∈ suppFin x, x.1 n = 1 := fun x ↦
    K.sum_eq_one_of_mem_closedSimplex fun n hne ↦ (hSupportFin x).mem_toFinset.2 hne
  let hE : K.Realization → AmbientE.{u} := fun x ↦
    hilbertFinsetComb (suppFin x) x.1 (fun n _ ↦ x.2.1 n) (hSuppSum x) vPt
  have hE_eq_on_simplex : ∀ (κ : Finset ℕ) (x : K.Realization) (hx : x ∈ K.closedSimplex κ),
      hE x = hilbertFinsetComb κ x.1 (fun n _ ↦ x.2.1 n) (K.sum_eq_one_of_mem_closedSimplex hx) vPt := by
    intro κ x hx
    have hSub : suppFin x ⊆ κ := fun n hn ↦ hx n ((hSupportFin x).mem_toFinset.1 hn)
    apply ULift.ext
    apply Prod.ext
    · funext k
      apply Subtype.ext
      change ∑ n ∈ suppFin x, x.1 n * ((vPt n).down.1 k : ℝ) =
        ∑ n ∈ κ, x.1 n * ((vPt n).down.1 k : ℝ)
      refine Finset.sum_subset hSub fun n _ hnot ↦ ?_
      have h0 : x.1 n = 0 := by
        by_contra hne
        exact hnot ((hSupportFin x).mem_toFinset.2 hne)
      simp [h0]
    · change ∑ n ∈ suppFin x, x.1 n * (vPt n).down.2 = ∑ n ∈ κ, x.1 n * (vPt n).down.2
      refine Finset.sum_subset hSub fun n _ hnot ↦ ?_
      have h0 : x.1 n = 0 := by
        by_contra hne
        exact hnot ((hSupportFin x).mem_toFinset.2 hne)
      simp [h0]
  have hE_cont : Continuous hE := by
    refine K.continuous_of_continuousOn_closedSimplex fun κ _ ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (K.closedSimplex κ).domRestrict hE = fun x : K.closedSimplex κ ↦
        hilbertFinsetComb κ x.1.1 (fun n _ ↦ x.1.2.1 n)
          (K.sum_eq_one_of_mem_closedSimplex x.2) vPt := by
      funext x
      exact hE_eq_on_simplex κ x.1 x.2
    rw [hEq]
    refine continuous_uliftUp.comp (Continuous.prodMk ?_ ?_)
    · refine continuous_pi fun k ↦ Continuous.subtype_mk ?_ _
      exact continuous_finset_sum_real κ (fun n (x : K.closedSimplex κ) ↦
          x.1.1 n * ((vPt n).down.1 k : ℝ)) fun n _ ↦
        (((continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)).mul
          continuous_const)
    · exact continuous_finset_sum_real κ (fun n (x : K.closedSimplex κ) ↦
          x.1.1 n * (vPt n).down.2) fun n _ ↦
        (((continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)).mul
          continuous_const)
  have hE_in_box : ∀ {κ : Finset ℕ} (hκ : κ ∈ K.simplices) {y : Y},
      (∀ n ∈ κ, W n ⊆ boxPre y) →
      ∀ x ∈ K.closedSimplex κ, hE x ∈ hilbertBox (N y) (j y) (δ y) := by
    intro κ hκ y hSub x hx
    rw [hE_eq_on_simplex κ x hx]
    refine hilbertFinsetComb_mem_hilbertBox fun n hn _ ↦ ?_
    have hWn_ne : (W n).Nonempty := by
      obtain ⟨z, hz⟩ := hκ.2
      exact ⟨z, Set.mem_iInter₂.1 hz n hn⟩
    exact hvPt_mem hWn_ne (hSub n hn)
  have hE_memO : ∀ x : K.Realization, hE x ∈ O := fun x ↦ by
    obtain ⟨y, hy⟩ := hSimplexBox (suppFin x) (hSuppSimplex x)
    exact hBO y (hE_in_box (hSuppSimplex x) hy x fun n hne ↦ (hSupportFin x).mem_toFinset.2 hne)
  let h : C(K.Realization, Y) :=
    r.comp ⟨fun x ↦ ⟨hE x, hE_memO x⟩, hE_cont.subtype_mk hE_memO⟩
  refine ⟨K, ψ, h, ?_, ?_⟩
  · -- Every closed simplex `|κ|` maps under `h` into some `A y ∈ α`.
    intro κ hκ
    obtain ⟨y, hy⟩ := hSimplexBox κ hκ
    refine ⟨A y, hA y, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hBA y (hE x) (hE_in_box hκ hy x hx)
  · -- Straight-line homotopy between `h ∘ ψ` and `id_Y`, limited by `α`.
    have hPairBox : ∀ y₀ : Y, ∃ y : Y,
        hE (ψ y₀) ∈ hilbertBox (N y) (j y) (δ y) ∧ j y₀ ∈ hilbertBox (N y) (j y) (δ y) := by
      intro y₀
      let κ : Finset ℕ := (hSupp_y y₀).toFinset
      have hκne : κ.Nonempty := by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ y₀)
        exact ⟨n, (hSupp_y y₀).mem_toFinset.2 hn⟩
      have hκK : κ ∈ K.simplices :=
        ⟨hκne, ⟨y₀, Set.mem_iInter₂.2 fun n hn ↦ (hSupp_y y₀).mem_toFinset.1 hn⟩⟩
      obtain ⟨y, hy⟩ := hSimplexBox κ hκK
      refine ⟨y, ?_, ?_⟩
      · refine hE_in_box hκK hy (ψ y₀) fun n hne ↦ ?_
        rw [Set.Finite.mem_toFinset]
        by_contra hnot
        exact hne (by simp [ψ, ψFun, hφ_zero_of_notMem n y₀ hnot])
      · obtain ⟨n₀, hn₀⟩ := hκne
        exact hy n₀ hn₀ ((hSupp_y y₀).mem_toFinset.1 hn₀)
    have hLerpO : ∀ p : I × Y, hilbertLerp (hE (ψ p.2)) (j p.2) p.1 ∈ O := fun ⟨t, y₀⟩ ↦ by
      obtain ⟨y, h1, h2⟩ := hPairBox y₀
      exact hBO y (hilbertLerp_mem_hilbertBox h1 h2 t)
    let H : (h.comp ψ).Homotopy (ContinuousMap.id Y) :=
      { toFun := fun p ↦ r ⟨hilbertLerp (hE (ψ p.2)) (j p.2) p.1, hLerpO p⟩
        continuous_toFun := r.continuous.comp
          ((continuous_hilbertLerp (hE_cont.comp ψ.continuous) hj.continuous).subtype_mk hLerpO)
        map_zero_left := fun y₀ ↦ by
          have h0 : hilbertLerp (hE (ψ y₀)) (j y₀) 0 = hE (ψ y₀) := hilbertLerp_zero _ _
          have hSub : (⟨hilbertLerp (hE (ψ y₀)) (j y₀) 0, hLerpO (0, y₀)⟩ : O) =
              ⟨hE (ψ y₀), hE_memO (ψ y₀)⟩ := Subtype.ext h0
          change r ⟨hilbertLerp (hE (ψ y₀)) (j y₀) 0, hLerpO (0, y₀)⟩ = r ⟨hE (ψ y₀), hE_memO (ψ y₀)⟩
          rw [hSub]
        map_one_left := fun y₀ ↦ by
          have h1 : hilbertLerp (hE (ψ y₀)) (j y₀) 1 = j y₀ := hilbertLerp_one _ _
          have hSub : (⟨hilbertLerp (hE (ψ y₀)) (j y₀) 1, hLerpO (1, y₀)⟩ : O) =
              ⟨j y₀, h1 ▸ hLerpO (1, y₀)⟩ := Subtype.ext h1
          change r ⟨hilbertLerp (hE (ψ y₀)) (j y₀) 1, hLerpO (1, y₀)⟩ = y₀
          rw [hSub]
          exact hr y₀ _ }
    refine ⟨H, fun y₀ ↦ ?_⟩
    obtain ⟨y, h1, h2⟩ := hPairBox y₀
    exact ⟨A y, hA y, fun t ↦ hBA y _ (hilbertLerp_mem_hilbertBox h1 h2 t)⟩

end LocallyFiniteNerve

end

end HigherToposTheory.CellLikeANRFineHomotopy
