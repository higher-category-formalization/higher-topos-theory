module

public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import Mathlib.Topology.Metrizable.Basic

import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension
import HigherToposTheory.Chapter7.SphereMapExtension
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Covering dimension of unions

* `HasCoveringDimLE.union`: let `S` and `T` be subsets of a metrizable space, of covering dimension
  at most `m` and at most `n`. Then `S ∪ T` has covering dimension at most `m + n + 1`. The subsets
  need not be open or closed.
* `hasCoveringDimLE_iUnion_fin`: a union of `n + 1` subsets of covering dimension at most `0` of a
  metrizable space has covering dimension at most `n`.
* `HasCoveringDimLE.of_countable_isClosed`: the countable sum theorem. If a paracompact Hausdorff
  space is the union of countably many closed subsets of covering dimension at most `n`, then it has
  covering dimension at most `n`. The family need not be locally finite, unlike in
  `HasCoveringDimLE.of_locallyFinite_isClosed`.
* `HasCoveringDimLE.of_forall_exists_mem_nhds`: a paracompact Hausdorff space in which every point
  has a closed neighbourhood of covering dimension at most `n` has covering dimension at most `n`.

## Proofs

For the first theorem we extend a family of open subsets `V a` of `S` to open subsets `W a` of the
whole metric space `X`, such that finitely many of the `W a` meet only if the corresponding `V a`
meet (`exists_isOpen_extension_of_subspace`). Here `W a` is the union of the balls with centre `v`
in `V a` and half the radius `ε a v`, where the ball of radius `ε a v` in `S` is contained in `V a`.
If a point lies in finitely many of these balls, with centres `v a`, then the centre belonging to
the smallest radius lies in all `V a`. Now refine a cover of `S ∪ T` by such families for `S` and
for `T` and take the unions with the same index.

For the countable sum theorem we extend a map from a closed subset to the sphere `Sⁿ` over the
members of the family, one after the other. After each step we extend the map to a closed
neighbourhood (`SphereMapExtension.exists_isOpen_extension`), so that the union of all these
extensions is continuous.
-/

public section

open Set TopologicalSpace Topology

universe u v

namespace HigherToposTheory

/-! ### Subsets of metrizable spaces -/

/-- **Extension of open subsets of a subspace.** Let `S` be a subset of a metrizable space `X`, and
let `V a` be open subsets of `S`. There are open subsets `W a` of `X` with `W a ∩ S = V a`, such
that finitely many of the `W a` have a common point only if the corresponding `V a` have one. -/
theorem exists_isOpen_extension_of_subspace {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    {S : Set X} {α : Type v} {V : α → Set S} (hV : ∀ a, IsOpen (V a)) :
    ∃ W : α → Set X, (∀ a, IsOpen (W a)) ∧ (∀ a, Subtype.val ⁻¹' W a = V a) ∧
      ∀ {ι : Type} [Finite ι] [Nonempty ι] (f : ι → α),
        (⋂ i, W (f i)).Nonempty → (⋂ i, V (f i)).Nonempty := by
  let := metrizableSpaceMetric X
  have key (a : α) (v : V a) : ∃ ε > 0, ∀ s : S, dist s v.1 < ε → s ∈ V a :=
    Metric.isOpen_iff.1 (hV a) v v.2
  choose ε hε hεV using key
  refine ⟨fun a ↦ ⋃ v : V a, Metric.ball v.1.1 (ε a v / 2),
    fun a ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball, fun a ↦ ?_, fun {ι} _ _ f ⟨x, hx⟩ ↦ ?_⟩
  · ext s
    refine ⟨fun hs ↦ ?_, fun hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hε a _))⟩⟩
    obtain ⟨v, hv⟩ := mem_iUnion.1 hs
    exact hεV a v s ((Metric.mem_ball.1 hv).trans (half_lt_self (hε a v)))
  · choose v hv using fun i ↦ mem_iUnion.1 (mem_iInter.1 hx i)
    obtain ⟨j, hj⟩ := Finite.exists_min fun i ↦ ε (f i) (v i)
    refine ⟨(v j).1, mem_iInter.2 fun i ↦ hεV _ (v i) _ ?_⟩
    have h₁ : dist x (v i).1.1 < ε (f i) (v i) / 2 := hv i
    have h₂ : dist x (v j).1.1 < ε (f j) (v j) / 2 := hv j
    have h₃ : dist (v j).1.1 (v i).1.1 ≤ _ := dist_triangle_left _ _ x
    exact h₃.trans_lt (by linarith [hj i])

/-- Let `S` be a subset of covering dimension at most `n` of a metrizable space `X`. Every family of
open subsets of `X` which covers `S` has a refinement of order at most `n + 1` by open subsets of
`X` which cover `S`. -/
theorem HasCoveringDimLE.exists_isOpen_refinement_of_subspace {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {S : Set X} {n : ℕ} (hS : HasCoveringDimLE S n) {α : Type v}
    {U : α → Set X} (hU : ∀ a, IsOpen (U a)) (hSU : S ⊆ ⋃ a, U a) :
    ∃ V : α → Set X, (∀ a, IsOpen (V a)) ∧ S ⊆ ⋃ a, V a ∧ (∀ a, V a ⊆ U a) ∧
      HasCoverOrderLE V n := by
  obtain ⟨V, hV, hcov, hVU, hVn⟩ := hS.sameIndex_univ_poly (fun a ↦ Subtype.val ⁻¹' U a)
    (fun a ↦ (hU a).preimage continuous_subtype_val)
    (eq_univ_of_forall fun s ↦ by simpa using hSU s.2)
  obtain ⟨W, hW, hWV, hWn⟩ := exists_isOpen_extension_of_subspace hV
  refine ⟨fun a ↦ W a ∩ U a, fun a ↦ (hW a).inter (hU a), fun s hs ↦ ?_,
    fun a ↦ inter_subset_right, HasCoverOrderLE.subset (V := W) (fun f hf ↦ ?_)
      fun a ↦ inter_subset_left⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ ⟨s, hs⟩))
    exact mem_iUnion.2 ⟨a, (hWV a).ge ha, hVU a ha⟩
  · by_contra h
    exact (hWn f (nonempty_iff_ne_empty.2 h)).ne_empty (hVn f hf)

private theorem HasCoverOrderLE.card_le {X : Type u} {α : Type v} {V : α → Set X} {n : ℕ}
    (hV : HasCoverOrderLE V n) {ι : Type*} {f : ι → α} (hf : Function.Injective f) {x : X}
    {s : Finset ι} (hs : ∀ i ∈ s, x ∈ V (f i)) : s.card ≤ n + 1 := by
  by_contra! h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n + 2)) (β := s) (by simpa)
  exact hasCoverOrderLE_iff_forall_notMem.1 hV x (fun i ↦ f (g i))
    (hf.comp (Subtype.val_injective.comp g.injective)) fun i ↦ hs _ (g i).2

/-- Let `V` and `W` be families of subsets with the same index set, of order at most `m + 1` and at
most `n + 1`. Then the family of the unions `V a ∪ W a` has order at most `m + n + 2`. -/
theorem HasCoverOrderLE.union {X : Type u} {α : Type v} {V W : α → Set X} {m n : ℕ}
    (hV : HasCoverOrderLE V m) (hW : HasCoverOrderLE W n) :
    HasCoverOrderLE (fun a ↦ V a ∪ W a) (m + n + 1) := by
  classical
  refine hasCoverOrderLE_iff_forall_notMem.2 fun x f hf hx ↦ ?_
  have h₁ := hV.card_le hf (x := x) (s := {i | x ∈ V (f i)}) (by simp)
  have h₂ := hW.card_le hf (x := x) (s := {i | x ∈ W (f i)}) (by simp)
  have h : (Finset.univ : Finset (Fin (m + n + 1 + 2))) ⊆
      ({i | x ∈ V (f i)} : Finset _) ∪ ({i | x ∈ W (f i)} : Finset _) := fun i _ ↦ by
    simpa using hx i
  have h₃ := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h₃
  lia

/-- **Covering dimension of a union of two subsets.** Let `S` and `T` be subsets of a metrizable
space, of covering dimension at most `m` and at most `n`. Then `S ∪ T` has covering dimension at
most `m + n + 1`. -/
theorem HasCoveringDimLE.union {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {S T : Set X}
    {m n : ℕ} (hS : HasCoveringDimLE S m) (hT : HasCoveringDimLE T n) :
    HasCoveringDimLE (S ∪ T : Set X) (m + n + 1) := by
  intro α U hU hcov
  choose U' hU' hUU' using fun a ↦ isOpen_induced_iff.1 (hU a)
  have hsub : S ∪ T ⊆ ⋃ a, U' a := fun x hx ↦ by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ ⟨x, hx⟩))
    exact mem_iUnion.2 ⟨a, (hUU' a).ge ha⟩
  obtain ⟨V, hV, hSV, hVU, hVm⟩ :=
    hS.exists_isOpen_refinement_of_subspace hU' (subset_union_left.trans hsub)
  obtain ⟨W, hW, hTW, hWU, hWn⟩ :=
    hT.exists_isOpen_refinement_of_subspace hU' (subset_union_right.trans hsub)
  refine ⟨fun a ↦ Subtype.val ⁻¹' (V a ∪ W a),
    fun a ↦ ((hV a).union (hW a)).preimage continuous_subtype_val,
    eq_univ_of_forall fun x ↦ ?_, fun a ↦ (preimage_mono (union_subset (hVU a) (hWU a))).trans
      (hUU' a).le, (hVm.union hWn).preimage _⟩
  rw [← preimage_iUnion, iUnion_union_distrib]
  exact union_subset_union hSV hTW x.2

/-- **Decomposition into zero-dimensional subsets.** A union of `n + 1` subsets of covering
dimension at most `0` of a metrizable space has covering dimension at most `n`. -/
theorem hasCoveringDimLE_iUnion_fin {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ}
    {S : Fin (n + 1) → Set X} (hS : ∀ i, HasCoveringDimLE (S i) 0) :
    HasCoveringDimLE (⋃ i, S i) n := by
  induction n with
  | zero =>
    have h : ⋃ i, S i = S 0 := iSup_unique (ι := Fin 1) S
    exact h ▸ hS 0
  | succ n ih =>
    have h : ⋃ i, S i = (⋃ i : Fin (n + 1), S i.succ) ∪ S 0 := by
      ext x
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ (P := fun i ↦ x ∈ S i), or_comm]
    rw [h]
    exact (ih fun i ↦ hS i.succ).union (hS 0)

/-! ### Countable closed covers -/

/-- One step of the countable sum theorem. -/
private theorem exists_extension_nhds {X : Type u} [TopologicalSpace X] [NormalSpace X] {n : ℕ}
    {C K : Set X} (hC : IsClosed C) (hK : IsClosed K) (hn : HasSphereExtensionProperty K n)
    {g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hg : ContinuousOn g C) :
    ∃ (C' : Set X) (g' : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsClosed C' ∧ C ∪ K ⊆ interior C' ∧ ContinuousOn g' C' ∧ EqOn g' g C := by
  classical
  obtain ⟨h, hh, hhg⟩ := hn (Subtype.val ⁻¹' C) (hC.preimage continuous_subtype_val)
    (fun x ↦ g x.1.1) (hg.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ x.2)
  let f (x : X) := if hx : x ∈ K then h ⟨x, hx⟩ else g x
  have hfK (x : K) : f x = h x := dite_eq_left x.2
  have hfC : EqOn f g C := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact (hfK ⟨x, hxK⟩).trans (hhg ⟨⟨x, hxK⟩, hx⟩)
    · exact dite_eq_right hxK
  have hf : ContinuousOn f (C ∪ K) := (hg.congr hfC).union_of_isClosed
    (continuousOn_iff_continuous_domRestrict.2 (hh.congr fun x ↦ (hfK x).symm)) hC hK
  obtain ⟨V, hV, hCV, H, hH⟩ := SphereMapExtension.exists_isOpen_extension (hC.union hK)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨O, hO, hCO, hOV⟩ := normal_exists_closure_subset (hC.union hK) hV hCV
  let g' (x : X) := if hx : x ∈ V then H ⟨x, hx⟩ else g x
  have hg'V (x : V) : g' x = H x := dite_eq_left x.2
  have hg' : ContinuousOn g' V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact H.continuous.congr fun x ↦ (hg'V x).symm
  exact ⟨closure O, g', isClosed_closure, hCO.trans (interior_maximal subset_closure hO),
    hg'.mono hOV,
    fun x hx ↦ (hg'V ⟨x, hCV (Or.inl hx)⟩).trans ((hH ⟨x, Or.inl hx⟩).trans (hfC hx))⟩

/-- **Extension over a countable closed cover.** Let the normal space `X` be the union of countably
many closed subsets which have the extension property for maps to the sphere `Sⁿ`. Then `X` has this
property. -/
theorem HasSphereExtensionProperty.of_countable_isClosed {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {ι : Type v} [Countable ι] {K : ι → Set X} (hKc : ∀ i, IsClosed (K i))
    (hcov : ⋃ i, K i = univ) {n : ℕ} (hn : ∀ i, HasSphereExtensionProperty (K i) n) :
    HasSphereExtensionProperty X n := by
  classical
  intro A hA f₀ hf₀
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [iUnion_of_empty] at hcov
    have : IsEmpty X := univ_eq_empty_iff.1 hcov.symm
    exact ⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim, fun a ↦ isEmptyElim a.1⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    obtain ⟨s₀⟩ : Nonempty Sph := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    let F₀ (x : X) : Sph := if h : x ∈ A then f₀ ⟨x, h⟩ else s₀
    have hF₀ (a : A) : F₀ a = f₀ a := dite_eq_left a.2
    let P := {p : Set X × (X → Sph) // IsClosed p.1 ∧ ContinuousOn p.2 p.1}
    have step (m : ℕ) (p : P) : ∃ q : P, p.1.1 ∪ K (e m) ⊆ interior q.1.1 ∧
        EqOn q.1.2 p.1.2 p.1.1 := by
      obtain ⟨C', g', hC', hsub, hg', hgg'⟩ :=
        exists_extension_nhds p.2.1 (hKc (e m)) (hn _) p.2.2
      exact ⟨⟨(C', g'), hC', hg'⟩, hsub, hgg'⟩
    choose next hnext hnextEq using step
    -- Extensions `s m` of `f₀` to closed subsets, whose interiors cover `X`.
    let s (m : ℕ) : P := Nat.rec ⟨(A, F₀), hA,
      continuousOn_iff_continuous_domRestrict.2 (hf₀.congr fun a ↦ (hF₀ a).symm)⟩ next m
    have hs (m k : ℕ) : (s m).1.1 ⊆ (s (m + k)).1.1 ∧
        EqOn (s (m + k)).1.2 (s m).1.2 (s m).1.1 := by
      induction k with
      | zero => exact ⟨subset_rfl, fun _ _ ↦ rfl⟩
      | succ k ih =>
        exact ⟨ih.1.trans ((subset_union_left.trans (hnext _ _)).trans interior_subset),
          fun x hx ↦ (hnextEq (m + k) (s (m + k)) (ih.1 hx)).trans (ih.2 hx)⟩
    have hs' (m k : ℕ) {x : X} (hm : x ∈ (s m).1.1) (hk : x ∈ (s k).1.1) :
        (s m).1.2 x = (s k).1.2 x := by
      rcases le_total m k with h | h <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
      · exact ((hs m l).2 hm).symm
      · exact (hs k l).2 hk
    have hx (x : X) : ∃ m, x ∈ interior (s m).1.1 := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
      obtain ⟨m, rfl⟩ := he i
      exact ⟨m + 1, hnext m (s m) (Or.inr hi)⟩
    choose m hm using hx
    have hG (k : ℕ) : EqOn (fun x ↦ (s (m x)).1.2 x) (s k).1.2 (s k).1.1 := fun x hx ↦
      hs' _ _ (interior_subset (hm x)) hx
    refine ⟨fun x ↦ (s (m x)).1.2 x, continuous_iff_continuousAt.2 fun x ↦ ?_, fun a ↦
      (hG 0 a.2).trans (hF₀ a)⟩
    have hx := mem_interior_iff_mem_nhds.1 (hm x)
    exact ((s (m x)).2.2.continuousAt hx).congr ((hG (m x)).eventuallyEq_of_mem hx).symm

/-- **Countable sum theorem for covering dimension.** If a paracompact Hausdorff space is the union
of countably many closed subsets of covering dimension at most `n`, then it has covering dimension
at most `n`. -/
theorem HasCoveringDimLE.of_countable_isClosed {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type v} [Countable ι] {K : ι → Set X} (hKc : ∀ i, IsClosed (K i))
    (hcov : ⋃ i, K i = univ) {n : ℕ} (hn : ∀ i, HasCoveringDimLE (K i) n) :
    HasCoveringDimLE X n := by
  have (i : ι) : ParacompactSpace (K i) := (hKc i).isClosedEmbedding_subtypeVal.paracompactSpace
  exact (hasCoveringDimLE_iff_hasSphereExtensionProperty n).2 (.of_countable_isClosed hKc hcov
    fun i ↦ (hasCoveringDimLE_iff_hasSphereExtensionProperty n).1 (hn i))

/-! ### Closed neighbourhoods -/

/-- **Covering dimension is local on paracompact Hausdorff spaces.** Suppose that every point of the
paracompact Hausdorff space `X` has a closed neighbourhood of covering dimension at most `n`. Then
`X` has covering dimension at most `n`. -/
theorem HasCoveringDimLE.of_forall_exists_mem_nhds {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {n : ℕ}
    (hX : ∀ x : X, ∃ F ∈ 𝓝 x, IsClosed F ∧ HasCoveringDimLE F n) : HasCoveringDimLE X n := by
  choose F hF hFc hFn using hX
  obtain ⟨W, -, hWcov, hWlf, hWF⟩ := precise_refinement (fun x ↦ interior (F x))
    (fun x ↦ isOpen_interior)
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hF x)⟩)
  refine .of_locallyFinite_isClosed hWlf.closure (fun x ↦ isClosed_closure)
    (univ_subset_iff.1 (hWcov.ge.trans (iUnion_mono fun x ↦ subset_closure))) fun x ↦ ?_
  have hsub : closure (W x) ⊆ F x :=
    closure_minimal ((hWF x).trans interior_subset) (hFc x)
  exact ((hFn x).of_isClosed (isClosed_closure.preimage continuous_subtype_val)).of_homeomorph
    ((IsEmbedding.inclusion hsub).toHomeomorph.trans
      (.setCongr (range_inclusion hsub))).symm

end HigherToposTheory
