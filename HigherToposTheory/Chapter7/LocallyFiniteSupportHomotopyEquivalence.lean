module

public import HigherToposTheory.Chapter7.BaseChangeRealization
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter7.RealizedCoveringNerve

/-!
# Simplicial Homotopy Equivalences for Locally Finite Support Mapping Spaces (HTT Remark 7.1.5.3)

Formalization of **HTT Remark 7.1.5.3** (April 9, 2017,
[PDF p. 724](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=724), printed p. 706):
for a cellular ordered-simplex presheaf `F = cellularPresheafOfSupport U hAnti` on a basis `B`
closed under binary intersections, a space `p : Over Y`, and an intermediate subcomplex
`Map^0_{Top/Y}(p, |F|_Y) ⊆ M¹ ⊆ Map_{Top/Y}(p, |F|_Y)` closed under straight-line homotopies
satisfying properties (i)–(iv) of Remark 7.1.5.3, **both** inclusions
`Map^0 ↪ M¹` and `M¹ ↪ Map` (as well as their composite `Map^0 ↪ Map`) are weak homotopy
equivalences — and, when `M¹` is a Kan complex as in Remark 7.1.5.3, genuine simplicial
homotopy equivalences (`HasSimplicialHomotopyInverse`).

## Method

Unlike the printed proof of HTT Lemma 7.1.5.2 (whose claim that `Map^0` is a Kan complex is
refuted in Hub `#3548` / `BaseChangeRealization.not_kanComplex_locallyFiniteSliceMappingSpace`),
this file constructs a canonical, strictly simplicial retraction `halfMaxRetraction : Map ⟶ Map^0`
and straight-line deformation homotopy `halfMaxDeformation : Map ⊗ Δ[1] ⟶ Map` directly from the
normalized half-maximum cutoff on barycentric weights:
`w_v ↦ max (w_v - M / 2) 0 / ∑_u max (w_u - M / 2) 0`, where `M = max_v w_v`.

Because the cutoff is defined purely pointwise on `StdSimplex ℝ V`, it commutes strictly with
every simplicial operator, admits the canonical locally finite open witness family
`O'_v = { z | M(z) / 4 < w_v(z) }` on arbitrary topological spaces (without paracompactness or
separation hypotheses), and produces continuous homotopies into `|F|_Y` via
`BaseChangeRealization.exists_locallyFinite_straightHomotopy`. The deformation preserves `Map^0`
unconditionally and preserves any straight-line-closed intermediate subcomplex `M¹`, yielding
simplicial homotopy equivalences for both inclusions in Remark 7.1.5.3 without assuming that
`Map^0` is a Kan complex.

(Note: This completes the remaining first inclusion `Map^0 ↪ M¹` left open by Hub `#3547` /
PR `#1373` and gives a direct simplicial-homotopy-equivalence proof distinct from `@Yonoha`'s
`Ex^∞` weak-equivalence source argument on Hub `#3548#issuecomment-8028008497`.)
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open TopologicalSpace Convexity HigherToposTheory.BaseChangeRealization
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

universe u v

set_option autoImplicit false

namespace HigherToposTheory.LocallyFiniteSupportHomotopyEquivalence

noncomputable section

/-! ### Section 1: Pointwise Normalized Half-Maximum Cutoff on `StdSimplex ℝ V` -/

section HalfMaxCutoff

/-- The support of a point in `StdSimplex ℝ V` is nonempty because its weights sum to `1`. -/
theorem stdSimplex_support_nonempty {V : Type u} (w : StdSimplex ℝ V) :
    w.weights.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have htot := w.total
  rw [Finsupp.sum, h, Finset.sum_empty] at htot
  norm_num at htot

/-- The maximum barycentric coordinate `max_v w_v` of a point `w : StdSimplex ℝ V`. -/
@[expose] def maxWeight {V : Type u} (w : StdSimplex ℝ V) : ℝ :=
  w.weights.support.sup' (stdSimplex_support_nonempty w) (fun v ↦ w.weights v)

theorem weight_le_maxWeight {V : Type u} (w : StdSimplex ℝ V) (v : V) :
    w.weights v ≤ maxWeight w := by
  by_cases hv : v ∈ w.weights.support
  · exact Finset.le_sup' (fun u ↦ w.weights u) hv
  · have h0 : w.weights v = 0 := Finsupp.notMem_support_iff.1 hv
    rw [h0]
    obtain ⟨v₀, hv₀⟩ := stdSimplex_support_nonempty w
    exact le_trans (w.nonneg v₀) (Finset.le_sup' (fun u ↦ w.weights u) hv₀)

theorem exists_weight_eq_maxWeight {V : Type u} (w : StdSimplex ℝ V) :
    ∃ v ∈ w.weights.support, w.weights v = maxWeight w := by
  obtain ⟨v, hv, hEq⟩ := Finset.exists_mem_eq_sup' (stdSimplex_support_nonempty w)
    (fun u ↦ w.weights u)
  exact ⟨v, hv, hEq.symm⟩

theorem maxWeight_pos {V : Type u} (w : StdSimplex ℝ V) : 0 < maxWeight w := by
  obtain ⟨v, hv⟩ := stdSimplex_support_nonempty w
  have hpos : 0 < w.weights v :=
    lt_of_le_of_ne (w.nonneg v) (Ne.symm (Finsupp.mem_support_iff.1 hv))
  exact lt_of_lt_of_le hpos (Finset.le_sup' (fun u ↦ w.weights u) hv)

/-- Unnormalized half-maximum excess `max (w_v - maxWeight w / 2) 0`. -/
@[expose] def halfMaxExcess {V : Type u} (w : StdSimplex ℝ V) (v : V) : ℝ :=
  max (w.weights v - maxWeight w / 2) 0

theorem halfMaxExcess_nonneg {V : Type u} (w : StdSimplex ℝ V) (v : V) :
    0 ≤ halfMaxExcess w v :=
  le_max_right _ _

theorem halfMaxExcess_eq_zero_of_notMem_support {V : Type u} (w : StdSimplex ℝ V)
    {v : V} (hv : v ∉ w.weights.support) : halfMaxExcess w v = 0 := by
  have h0 : w.weights v = 0 := Finsupp.notMem_support_iff.1 hv
  have hM : 0 < maxWeight w := maxWeight_pos w
  exact max_eq_right (by linarith)

/-- Normalization denominator `∑_v max (w_v - maxWeight w / 2) 0`. -/
@[expose] def halfMaxTotal {V : Type u} (w : StdSimplex ℝ V) : ℝ :=
  ∑ v ∈ w.weights.support, halfMaxExcess w v

theorem halfMaxTotal_ge_half_maxWeight {V : Type u} (w : StdSimplex ℝ V) :
    maxWeight w / 2 ≤ halfMaxTotal w := by
  obtain ⟨v₀, hv₀, hEq⟩ := exists_weight_eq_maxWeight w
  have hterm : halfMaxExcess w v₀ = maxWeight w / 2 := by
    dsimp only [halfMaxExcess]
    rw [hEq]
    have hM : 0 < maxWeight w := maxWeight_pos w
    rw [max_eq_left (by linarith)]
    ring
  calc maxWeight w / 2
      = halfMaxExcess w v₀ := hterm.symm
    _ ≤ ∑ v ∈ w.weights.support, halfMaxExcess w v :=
        Finset.single_le_sum (fun v _ ↦ halfMaxExcess_nonneg w v) hv₀

theorem halfMaxTotal_pos {V : Type u} (w : StdSimplex ℝ V) : 0 < halfMaxTotal w :=
  lt_of_lt_of_le (half_pos (maxWeight_pos w)) (halfMaxTotal_ge_half_maxWeight w)

/-- Normalized half-maximum cutoff `w ↦ (max(w_v - M/2, 0) / ∑_u max(w_u - M/2, 0))`
on `StdSimplex ℝ V`. -/
@[expose] def halfMaxCutoff {V : Type u} (w : StdSimplex ℝ V) : StdSimplex ℝ V where
  weights :=
    { support := w.weights.support.filter (fun v ↦ halfMaxExcess w v / halfMaxTotal w ≠ 0)
      toFun := fun v ↦ halfMaxExcess w v / halfMaxTotal w
      mem_support_toFun := fun v ↦ by
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hne
        by_contra hnot
        exact hne (by rw [halfMaxExcess_eq_zero_of_notMem_support w hnot, zero_div]) }
  nonneg v := div_nonneg (halfMaxExcess_nonneg w v) (le_of_lt (halfMaxTotal_pos w))
  total := by
    rw [Finsupp.sum]
    change ∑ v ∈ w.weights.support.filter (fun v ↦ halfMaxExcess w v / halfMaxTotal w ≠ 0),
        halfMaxExcess w v / halfMaxTotal w = 1
    rw [Finset.sum_filter_of_ne (fun _ _ h ↦ h)]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (ne_of_gt (halfMaxTotal_pos w))

@[simp] theorem halfMaxCutoff_weights {V : Type u} (w : StdSimplex ℝ V) (v : V) :
    (halfMaxCutoff w).weights v = halfMaxExcess w v / halfMaxTotal w :=
  rfl

theorem halfMaxCutoff_eq_zero_of_weight_eq_zero {V : Type u} (w : StdSimplex ℝ V)
    {v : V} (hv : w.weights v = 0) : (halfMaxCutoff w).weights v = 0 := by
  rw [halfMaxCutoff_weights, halfMaxExcess_eq_zero_of_notMem_support w
    (Finsupp.notMem_support_iff.2 hv), zero_div]

theorem half_maxWeight_lt_of_halfMaxCutoff_ne_zero {V : Type u} (w : StdSimplex ℝ V)
    {v : V} (hv : (halfMaxCutoff w).weights v ≠ 0) : maxWeight w / 2 < w.weights v := by
  rw [halfMaxCutoff_weights] at hv
  have hex : halfMaxExcess w v ≠ 0 := fun h ↦ hv (by rw [h, zero_div])
  dsimp only [halfMaxExcess] at hex
  by_contra hle
  push Not at hle
  exact hex (max_eq_right (by linarith))

theorem tsum_halfMaxCutoff {V : Type u} (w : StdSimplex ℝ V) :
    (∑' v : V, (halfMaxCutoff w).weights v) = 1 := by
  have h1 : (∑' v : V, (halfMaxCutoff w).weights v) =
      ∑ v ∈ (halfMaxCutoff w).weights.support, (halfMaxCutoff w).weights v :=
    tsum_eq_sum fun v hv ↦ Finsupp.notMem_support_iff.1 hv
  rw [h1]
  exact (halfMaxCutoff w).total

end HalfMaxCutoff

/-! ### Section 2: Continuity and Local Finiteness for Arbitrary Continuous Weight Maps -/

section ContinuousHalfMax

variable {Z : Type v} [TopologicalSpace Z] {V : Type u}

/-- On any open neighborhood where the finite sum over `S₀` exceeds `1 - ε`, every weight outside
`S₀` is strictly less than `ε`. -/
private theorem weight_lt_of_finset_sum_gt
    (w : StdSimplex ℝ V) (S₀ : Finset V) {ε : ℝ}
    (hsum : 1 - ε < ∑ u ∈ S₀, w.weights u) {v : V} (hv : v ∉ S₀) :
    w.weights v < ε := by
  classical
  let T : Finset V := S₀ ∪ w.weights.support ∪ {v}
  have hTsum : ∑ u ∈ T, w.weights u = 1 := by
    have hsub : w.weights.support ⊆ T := fun u hu ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    have hEq := Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.1 hu)
    exact hEq.symm.trans w.total
  have hSubIns : insert v S₀ ⊆ T := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | huS
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ huS)
  have hLe : ∑ u ∈ insert v S₀, w.weights u ≤ ∑ u ∈ T, w.weights u :=
    Finset.sum_le_sum_of_subset_of_nonneg hSubIns (fun u _ _ ↦ w.nonneg u)
  rw [Finset.sum_insert hv, hTsum] at hLe
  linarith

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Z → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : Z ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have ha' : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : Continuous (fun z ↦ ∑ i ∈ s, f i z) := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (ha'.add hs').congr (fun z ↦ (Finset.sum_insert (f := fun i ↦ f i z) ha).symm)

/-- Continuity of `z ↦ maxWeight (w z)` for any coordinatewise-continuous map into
`StdSimplex ℝ V` (no separation or paracompactness hypotheses on `Z`). -/
theorem continuous_maxWeight_of_continuous_weights
    (w : Z → StdSimplex ℝ V) (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) :
    Continuous (fun z ↦ maxWeight (w z)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let S₀ : Finset V := (w z₀).weights.support
  have hS₀ne : S₀.Nonempty := stdSimplex_support_nonempty (w z₀)
  let M₀ : Z → ℝ := fun z ↦ S₀.sup' hS₀ne (fun v ↦ (w z).weights v)
  have hM₀cont : Continuous M₀ := by
    have hGen : ∀ (s : Finset V) (hs : s.Nonempty),
        Continuous (fun z ↦ s.sup' hs (fun v ↦ (w z).weights v)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hw a
      | cons a s ha hs ih =>
        have hEq : (fun z ↦ (s.cons a ha).sup' (Finset.cons_nonempty ha)
            (fun v ↦ (w z).weights v)) =
            fun z ↦ max ((w z).weights a) (s.sup' hs (fun v ↦ (w z).weights v)) := by
          funext z
          exact Finset.sup'_cons hs (fun v ↦ (w z).weights v)
        rw [hEq]
        exact (hw a).max ih
    exact hGen S₀ hS₀ne
  let ε : ℝ := maxWeight (w z₀) / 2
  have hεpos : 0 < ε := half_pos (maxWeight_pos (w z₀))
  let F₀ : Z → ℝ := fun z ↦ ∑ v ∈ S₀, (w z).weights v
  have hF₀cont : Continuous F₀ := continuous_finset_sum' S₀ (fun v z ↦ (w z).weights v) (fun v _ ↦ hw v)
  let W : Set Z := { z | 1 - ε < F₀ z } ∩ { z | ε < M₀ z }
  have hWopen : IsOpen W :=
    (isOpen_lt continuous_const hF₀cont).inter (isOpen_lt continuous_const hM₀cont)
  have hz₀W : z₀ ∈ W := by
    refine ⟨?_, ?_⟩
    · change 1 - ε < ∑ v ∈ (w z₀).weights.support, (w z₀).weights v
      have htot := (w z₀).total
      rw [Finsupp.sum] at htot
      rw [htot]
      linarith
    · change maxWeight (w z₀) / 2 < maxWeight (w z₀)
      linarith [maxWeight_pos (w z₀)]
  have hEqOn : Set.EqOn (fun z ↦ maxWeight (w z)) M₀ W := by
    intro z hz
    apply le_antisymm
    · dsimp only [maxWeight]
      rw [Finset.sup'_le_iff]
      intro v _
      by_cases hv : v ∈ S₀
      · exact Finset.le_sup' (fun u ↦ (w z).weights u) hv
      · exact le_of_lt ((weight_lt_of_finset_sum_gt (w z) S₀ hz.1 hv).trans hz.2)
    · rw [Finset.sup'_le_iff]
      intro v _
      exact weight_le_maxWeight (w z) v
  exact hM₀cont.continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.2 ⟨W, hWopen.mem_nhds hz₀W, fun z hz ↦ hEqOn hz⟩)

/-- The open neighborhood family `{ z | maxWeight (w z) / 4 < (w z).weights v }` is open
and locally finite for any coordinatewise-continuous map `w : Z → StdSimplex ℝ V`. -/
@[expose] def quarterMaxOpen (w : Z → StdSimplex ℝ V) (v : V) : Set Z :=
  { z | maxWeight (w z) / 4 < (w z).weights v }

theorem isOpen_quarterMaxOpen (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) (v : V) :
    IsOpen (quarterMaxOpen w v) :=
  isOpen_lt ((continuous_maxWeight_of_continuous_weights w hw).div_const 4) (hw v)

omit [TopologicalSpace Z] in
theorem quarterMaxOpen_pos (w : Z → StdSimplex ℝ V) {v : V} {z : Z}
    (hz : z ∈ quarterMaxOpen w v) : 0 < (w z).weights v :=
  lt_trans (by linarith [maxWeight_pos (w z)]) hz

theorem locallyFinite_quarterMaxOpen (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) :
    LocallyFinite (quarterMaxOpen w) := by
  intro z₀
  let S₀ : Finset V := (w z₀).weights.support
  let ε : ℝ := maxWeight (w z₀) / 8
  have hεeq : ε = maxWeight (w z₀) / 8 := rfl
  have hεpos : 0 < ε := by linarith [maxWeight_pos (w z₀)]
  let F₀ : Z → ℝ := fun z ↦ ∑ v ∈ S₀, (w z).weights v
  have hF₀cont : Continuous F₀ := continuous_finset_sum' S₀ (fun v z ↦ (w z).weights v) (fun v _ ↦ hw v)
  have hMcont : Continuous (fun z ↦ maxWeight (w z)) :=
    continuous_maxWeight_of_continuous_weights w hw
  let W : Set Z := { z | 1 - ε < F₀ z } ∩ { z | maxWeight (w z₀) / 2 < maxWeight (w z) }
  have hWopen : IsOpen W :=
    (isOpen_lt continuous_const hF₀cont).inter (isOpen_lt continuous_const hMcont)
  have hz₀W : z₀ ∈ W := by
    refine ⟨?_, ?_⟩
    · change 1 - ε < ∑ v ∈ (w z₀).weights.support, (w z₀).weights v
      have htot := (w z₀).total
      rw [Finsupp.sum] at htot
      rw [htot]
      linarith
    · change maxWeight (w z₀) / 2 < maxWeight (w z₀)
      linarith [maxWeight_pos (w z₀)]
  refine ⟨W, hWopen.mem_nhds hz₀W, S₀.finite_toSet.subset ?_⟩
  intro v hv
  obtain ⟨z, hzO, hzW⟩ := hv
  by_contra hvS₀
  have hlt : (w z).weights v < ε := weight_lt_of_finset_sum_gt (w z) S₀ hzW.1 hvS₀
  have hgt : maxWeight (w z) / 4 < (w z).weights v := hzO
  have hMgt : maxWeight (w z₀) / 2 < maxWeight (w z) := hzW.2
  linarith

theorem continuous_halfMaxExcess_of_continuous_weights (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) (v : V) :
    Continuous (fun z ↦ halfMaxExcess (w z) v) :=
  ((hw v).sub ((continuous_maxWeight_of_continuous_weights w hw).div_const 2)).max continuous_const

theorem continuous_halfMaxTotal_of_continuous_weights (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) :
    Continuous (fun z ↦ halfMaxTotal (w z)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨U₀, hU₀nhds, hU₀fin⟩ := locallyFinite_quarterMaxOpen w hw z₀
  let V₀ : Finset V := hU₀fin.toFinset
  have hEqOn : Set.EqOn (fun z ↦ halfMaxTotal (w z))
      (fun z ↦ ∑ v ∈ V₀, halfMaxExcess (w z) v) U₀ := by
    intro z hz
    classical
    have hZeroOff : ∀ v ∉ V₀, halfMaxExcess (w z) v = 0 := by
      intro v hv
      by_contra hne
      have hpos : maxWeight (w z) / 2 < (w z).weights v := by
        dsimp only [halfMaxExcess] at hne
        by_contra hle
        push Not at hle
        exact hne (max_eq_right (by linarith))
      have hzO : z ∈ quarterMaxOpen w v := by
        change maxWeight (w z) / 4 < (w z).weights v
        linarith [maxWeight_pos (w z)]
      exact hv (hU₀fin.mem_toFinset.2 ⟨z, hzO, hz⟩)
    dsimp only [halfMaxTotal]
    have h1 : ∑ v ∈ (w z).weights.support, halfMaxExcess (w z) v =
        ∑ v ∈ (w z).weights.support ∪ V₀, halfMaxExcess (w z) v :=
      Finset.sum_subset Finset.subset_union_left
        (fun v _ hv ↦ halfMaxExcess_eq_zero_of_notMem_support (w z) hv)
    have h2 : ∑ v ∈ V₀, halfMaxExcess (w z) v =
        ∑ v ∈ (w z).weights.support ∪ V₀, halfMaxExcess (w z) v :=
      Finset.sum_subset Finset.subset_union_right (fun v _ hv ↦ hZeroOff v hv)
    exact h1.trans h2.symm
  have hContFin : Continuous (fun z ↦ ∑ v ∈ V₀, halfMaxExcess (w z) v) :=
    continuous_finset_sum' V₀ (fun v z ↦ halfMaxExcess (w z) v)
      (fun v _ ↦ continuous_halfMaxExcess_of_continuous_weights w hw v)
  exact hContFin.continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.2 ⟨U₀, hU₀nhds, fun z hz ↦ hEqOn hz⟩)

theorem continuous_halfMaxCutoff_of_continuous_weights (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) (v : V) :
    Continuous (fun z ↦ (halfMaxCutoff (w z)).weights v) :=
  (continuous_halfMaxExcess_of_continuous_weights w hw v).div
    (continuous_halfMaxTotal_of_continuous_weights w hw)
    (fun z ↦ ne_of_gt (halfMaxTotal_pos (w z)))

theorem tsupport_halfMaxCutoff_subset_quarterMaxOpen (w : Z → StdSimplex ℝ V)
    (hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v)) (v : V) :
    tsupport (fun z ↦ (halfMaxCutoff (w z)).weights v) ⊆ quarterMaxOpen w v := by
  let K : Set Z := { z | maxWeight (w z) / 2 ≤ (w z).weights v }
  have hKclosed : IsClosed K :=
    isClosed_le ((continuous_maxWeight_of_continuous_weights w hw).div_const 2) (hw v)
  have hSuppK : Function.support (fun z ↦ (halfMaxCutoff (w z)).weights v) ⊆ K := fun z hz ↦
    le_of_lt (half_maxWeight_lt_of_halfMaxCutoff_ne_zero (w z) hz)
  have hTsK : tsupport (fun z ↦ (halfMaxCutoff (w z)).weights v) ⊆ K :=
    closure_minimal hSuppK hKclosed
  exact hTsK.trans fun z hz ↦ by
    change maxWeight (w z) / 4 < (w z).weights v
    linarith [maxWeight_pos (w z), show maxWeight (w z) / 2 ≤ (w z).weights v from hz]

end ContinuousHalfMax

/-! ### Section 3: Canonical Half-Maximum Deformation and Retraction on `sliceMappingSpace` -/

section CanonicalDeformation

variable {Y : TopCat.{u}} {B : Set (Opens Y)}
variable (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
variable {V : Type u} [LinearOrder V]
variable (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)

/-- Reversed unit-interval time map `t ↦ 1 - t`. -/
@[expose] def reverseTime : C(I, I) where
  toFun t := ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

@[simp] theorem reverseTime_zero : reverseTime 0 = 1 := by
  apply Subtype.ext; change 1 - (0 : ℝ) = 1; norm_num

@[simp] theorem reverseTime_one : reverseTime 1 = 0 := by
  apply Subtype.ext; change 1 - (1 : ℝ) = 0; norm_num

/-- Continuous half-maximum straight-line homotopy `C(Z × I, |F|_Y)` associated to any
continuous map `g : C(Z, |F|_Y)` and any continuous time schedule `α : C(I, I)`. -/
def halfMaxSpaceHomotopy {Z : Type v} [TopologicalSpace Z]
    (g : C(Z, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)))
    (α : C(I, I)) :
    C(Z × I, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)) :=
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  let w : Z → StdSimplex ℝ V := fun z ↦ relWeights ι (g z)
  have hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v) :=
    fun v ↦ (continuous_relWeight ι v).comp g.continuous
  let g' : V → C(Z, ℝ) := fun v ↦
    ⟨fun z ↦ (halfMaxCutoff (w z)).weights v,
      continuous_halfMaxCutoff_of_continuous_weights w hw v⟩
  Classical.choose (exists_locallyFinite_straightHomotopy ι hInter2 g
    (quarterMaxOpen w) (isOpen_quarterMaxOpen w hw) (locallyFinite_quarterMaxOpen w hw)
    g' (fun v z ↦ (halfMaxCutoff (w z)).nonneg v)
    (tsupport_halfMaxCutoff_subset_quarterMaxOpen w hw)
    (fun z ↦ tsum_halfMaxCutoff (w z))
    (fun _ _ hz ↦ quarterMaxOpen_pos w hz) α)

theorem halfMaxSpaceHomotopy_base {Z : Type v} [TopologicalSpace Z]
    (g : C(Z, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)))
    (α : C(I, I)) (z : Z) (t : I) :
    RelativeRealization.base (cellularPresheafOfSupport U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti g α (z, t)) =
      RelativeRealization.base (cellularPresheafOfSupport U hAnti) (g z) := by
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  let w : Z → StdSimplex ℝ V := fun z ↦ relWeights ι (g z)
  have hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v) :=
    fun v ↦ (continuous_relWeight ι v).comp g.continuous
  let g' : V → C(Z, ℝ) := fun v ↦
    ⟨fun z ↦ (halfMaxCutoff (w z)).weights v,
      continuous_halfMaxCutoff_of_continuous_weights w hw v⟩
  exact (Classical.choose_spec (exists_locallyFinite_straightHomotopy ι hInter2 g
    (quarterMaxOpen w) (isOpen_quarterMaxOpen w hw) (locallyFinite_quarterMaxOpen w hw)
    g' (fun v z ↦ (halfMaxCutoff (w z)).nonneg v)
    (tsupport_halfMaxCutoff_subset_quarterMaxOpen w hw)
    (fun z ↦ tsum_halfMaxCutoff (w z))
    (fun _ _ hz ↦ quarterMaxOpen_pos w hz) α)).1 z t

theorem halfMaxSpaceHomotopy_obj_hom {Z : Type v} [TopologicalSpace Z]
    (g : C(Z, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)))
    (α : C(I, I)) (z : Z) (t : I) :
    (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom
        (halfMaxSpaceHomotopy hInter2 U hAnti g α (z, t)) =
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom (g z) :=
  halfMaxSpaceHomotopy_base hInter2 U hAnti g α z t

theorem halfMaxSpaceHomotopy_weights {Z : Type v} [TopologicalSpace Z]
    (g : C(Z, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)))
    (α : C(I, I)) (z : Z) (t : I) (v : V) :
    (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti g α (z, t))).weights v =
      (1 - (α t : ℝ)) * (relWeights (cellularPresheafOfSupport_ι U hAnti) (g z)).weights v +
        (α t : ℝ) * (halfMaxCutoff (relWeights (cellularPresheafOfSupport_ι U hAnti) (g z))).weights v := by
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  let w : Z → StdSimplex ℝ V := fun z ↦ relWeights ι (g z)
  have hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v) :=
    fun v ↦ (continuous_relWeight ι v).comp g.continuous
  let g' : V → C(Z, ℝ) := fun v ↦
    ⟨fun z ↦ (halfMaxCutoff (w z)).weights v,
      continuous_halfMaxCutoff_of_continuous_weights w hw v⟩
  exact (Classical.choose_spec (exists_locallyFinite_straightHomotopy ι hInter2 g
    (quarterMaxOpen w) (isOpen_quarterMaxOpen w hw) (locallyFinite_quarterMaxOpen w hw)
    g' (fun v z ↦ (halfMaxCutoff (w z)).nonneg v)
    (tsupport_halfMaxCutoff_subset_quarterMaxOpen w hw)
    (fun z ↦ tsum_halfMaxCutoff (w z))
    (fun _ _ hz ↦ quarterMaxOpen_pos w hz) α)).2 z t v

/-- Precomposition naturality of `halfMaxSpaceHomotopy` (strict equality by `relSpace_ext`). -/
theorem halfMaxSpaceHomotopy_comp {Z Z' : Type v} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z, RelativeRealization.Space (cellularPresheafOfSupport U hAnti)))
    (ψ : C(Z', Z)) (α : C(I, I)) (z' : Z') (t : I) :
    halfMaxSpaceHomotopy hInter2 U hAnti (g.comp ψ) α (z', t) =
      halfMaxSpaceHomotopy hInter2 U hAnti g α (ψ z', t) := by
  have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
  apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
  · rw [halfMaxSpaceHomotopy_base, halfMaxSpaceHomotopy_base]; rfl
  · apply StdSimplex.weights_inj.1; ext v
    rw [halfMaxSpaceHomotopy_weights, halfMaxSpaceHomotopy_weights]; rfl

private theorem simplexTimeMap_const_zero' {m : SimplexCategory}
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexTimeMap.{u} (stdSimplex.const.{u} 1 (0 : Fin 2) (op m)) w = 0 := by
  apply Subtype.ext
  change (w.map (fun _ ↦ (0 : Fin 2))).weights 1 = 0
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_eq_zero (fun _ _ ↦ by simp)

private theorem simplexTimeMap_const_one' {m : SimplexCategory}
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexTimeMap.{u} (stdSimplex.const.{u} 1 (1 : Fin 2) (op m)) w = 1 := by
  apply Subtype.ext
  change (w.map (fun _ ↦ (1 : Fin 2))).weights 1 = 1
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
  have h1 : w.weights.sum (fun _ b ↦ (Finsupp.single (1 : Fin 2) b) 1) =
      w.weights.sum (fun _ b ↦ b) :=
    Finsupp.sum_congr (fun _ _ ↦ by simp)
  exact h1.trans w.total

/-- The canonical simplicial straight-line half-maximum deformation
`Map_{Top/Y}(p, |F|_Y) ⊗ Δ[1] ⟶ Map_{Top/Y}(p, |F|_Y)` for any continuous time schedule
`α : C(I, I)`. -/
def halfMaxDeformation (p : Over Y) (α : C(I, I)) :
    sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⊗
        (Δ[1] : SSet.{u}) ⟶
      sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) where
  app d := ↾fun τβ ↦
    ⟨(halfMaxSpaceHomotopy hInter2 U hAnti τβ.1.1 α).comp
        ((ContinuousMap.id _).prodMk ((simplexTimeMap τβ.2).comp ContinuousMap.snd)),
      fun z ↦ (halfMaxSpaceHomotopy_base hInter2 U hAnti τβ.1.1 α z _).trans (τβ.1.2 z)⟩
  naturality {d e} k := by
    rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
    apply ConcreteCategory.hom_ext; rintro ⟨τ, β⟩
    apply Subtype.ext; ext ⟨x, w⟩
    have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
    apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
    · exact (halfMaxSpaceHomotopy_base hInter2 U hAnti _ α (x, w) _).trans
        ((τ.2 (x, w.map k.toOrderHom)).trans
          ((halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 α (x, w.map k.toOrderHom) _).trans
            (τ.2 (x, w.map k.toOrderHom))).symm)
    · apply StdSimplex.weights_inj.1; ext v
      have hTime : simplexTimeMap ((Δ[1] : SSet.{u}).map k.op β) w =
          simplexTimeMap β (w.map k.toOrderHom) := by
        apply Subtype.ext
        change (w.map ((stdSimplex.objEquiv β).toOrderHom ∘ k.toOrderHom)).weights 1 =
          ((w.map k.toOrderHom).map (stdSimplex.objEquiv β).toOrderHom).weights 1
        rw [StdSimplex.map_map]; rfl
      change (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (halfMaxSpaceHomotopy hInter2 U hAnti
            (τ.1.comp ((ContinuousMap.id p.left).prodMap
              ⟨_, StdSimplex.continuous_map ℝ k.toOrderHom⟩)) α
            ((x, w), simplexTimeMap ((Δ[1] : SSet.{u}).map k.op β) w))).weights v =
        (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α ((x, w.map k.toOrderHom),
            simplexTimeMap β (w.map k.toOrderHom)))).weights v
      rw [hTime, halfMaxSpaceHomotopy_weights, halfMaxSpaceHomotopy_weights]
      rfl

theorem halfMaxDeformation_weights (p : Over Y) (α : C(I, I))
    {d : SimplexCategoryᵒᵖ}
    (τ : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) d.unop)
    (β : (Δ[1] : SSet.{u}).obj d)
    (z : p.left × StdSimplex ℝ (Fin (d.unop.len + 1))) (v : V) :
    (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (((halfMaxDeformation hInter2 U hAnti p α).app d (τ, β)).1 z)).weights v =
      (1 - (α (simplexTimeMap β z.2) : ℝ)) *
          (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v +
        (α (simplexTimeMap β z.2) : ℝ) *
          (halfMaxCutoff (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z))).weights v :=
  halfMaxSpaceHomotopy_weights hInter2 U hAnti τ.1 α z (simplexTimeMap β z.2) v

/-- Every `1`-endpoint of `halfMaxSpaceHomotopy` (with `α 1 = 1`) satisfies
`LocallyFiniteSupportCondition`, with no paracompactness or `U ∅ = ⊤` hypothesis. -/
theorem halfMaxCutoff_mem_locallyFinite (p : Over Y) {n : SimplexCategory}
    (τ : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n)
    (α : C(I, I)) (t₁ : I) (hα : α t₁ = 1) :
    (⟨(halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t₁)),
      fun z ↦ (halfMaxSpaceHomotopy_obj_hom hInter2 U hAnti τ.1 α z t₁).trans (τ.2 z)⟩ :
        SliceMappingSimplex p
          (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n) ∈
      (locallyFiniteSliceMappingSpace U hAnti p).obj (op n) := by
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  let w : p.left × StdSimplex ℝ (Fin (n.len + 1)) → StdSimplex ℝ V :=
    fun z ↦ relWeights ι (τ.1 z)
  have hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v) :=
    fun v ↦ (continuous_relWeight ι v).comp τ.1.continuous
  refine ⟨quarterMaxOpen w, isOpen_quarterMaxOpen w hw, locallyFinite_quarterMaxOpen w hw,
    fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
  · have hEqFun :
        (fun z ↦ (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α (z, t₁))).weights v) =
        fun z ↦ (halfMaxCutoff (w z)).weights v := by
      funext z
      rw [halfMaxSpaceHomotopy_weights, hα]
      simp [w, ι]
    exact (congrArg (fun f ↦ tsupport f ⊆ quarterMaxOpen w v) hEqFun).mpr
      (tsupport_halfMaxCutoff_subset_quarterMaxOpen w hw v)
  · rcases V₀.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨v₀, hv₀⟩ := stdSimplex_support_nonempty (w z)
      have hpos : 0 < (w z).weights v₀ :=
        lt_of_le_of_ne ((w z).nonneg v₀) (Ne.symm (Finsupp.mem_support_iff.1 hv₀))
      have hMemSingle := base_mem_support_of_pos_weights ι
        (cellularPresheafOfSupport_hasSupport U hAnti {v₀} (Finset.singleton_nonempty v₀))
        (τ.1 z) (fun v hv ↦ by rw [Finset.mem_singleton.1 hv]; exact hpos)
      have hSub : (U {v₀}).1 ≤ (U ∅).1 := hAnti (Finset.empty_subset {v₀})
      change p.hom z.1 ∈ (U ∅).1
      rw [← τ.2 z]
      exact hSub hMemSingle
    · have hAllPos : ∀ v ∈ V₀, 0 < (w z).weights v :=
        fun v hv ↦ quarterMaxOpen_pos w (Set.mem_iInter₂.1 hz v hv)
      have hMem := base_mem_support_of_pos_weights ι
        (cellularPresheafOfSupport_hasSupport U hAnti V₀ hne) (τ.1 z) hAllPos
      change p.hom z.1 ∈ (U V₀).1
      rwa [← τ.2 z]

/-- The canonical simplicial retraction
`halfMaxRetraction : Map_{Top/Y}(p, |F|_Y) ⟶ Map^0_{Top/Y}(p, |F|_Y)` given pointwise by the
normalized half-maximum cutoff on barycentric weights. -/
def halfMaxRetraction (p : Over Y) :
    sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⟶
      (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}) where
  app d := ↾fun τ ↦
    ⟨⟨(halfMaxSpaceHomotopy hInter2 U hAnti τ.1 piecewiseTime).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)),
      fun z ↦ (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 piecewiseTime z 1).trans (τ.2 z)⟩,
      halfMaxCutoff_mem_locallyFinite hInter2 U hAnti p τ piecewiseTime 1 piecewiseTime_one⟩
  naturality {d e} k := by
    rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
    apply ConcreteCategory.hom_ext; intro τ
    apply Subtype.ext; apply Subtype.ext; ext ⟨x, w⟩
    have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
    apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
    · exact (halfMaxSpaceHomotopy_base hInter2 U hAnti _ piecewiseTime (x, w) 1).trans
        ((τ.2 (x, w.map k.toOrderHom)).trans
          ((halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 piecewiseTime (x, w.map k.toOrderHom) 1).trans
            (τ.2 (x, w.map k.toOrderHom))).symm)
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (halfMaxSpaceHomotopy hInter2 U hAnti
            (τ.1.comp ((ContinuousMap.id p.left).prodMap
              ⟨_, StdSimplex.continuous_map ℝ k.toOrderHom⟩)) piecewiseTime
            ((x, w), 1))).weights v =
        (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 piecewiseTime
            ((x, w.map k.toOrderHom), 1))).weights v
      rw [halfMaxSpaceHomotopy_weights, halfMaxSpaceHomotopy_weights]
      rfl

theorem halfMaxRetraction_weights (p : Over Y) {d : SimplexCategoryᵒᵖ}
    (τ : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) d.unop)
    (z : p.left × StdSimplex ℝ (Fin (d.unop.len + 1))) (v : V) :
    (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (((halfMaxRetraction hInter2 U hAnti p).app d τ).1.1 z)).weights v =
      (halfMaxCutoff (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z))).weights v := by
  change (relWeights (cellularPresheafOfSupport_ι U hAnti)
      (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 piecewiseTime (z, 1))).weights v = _
  rw [halfMaxSpaceHomotopy_weights, piecewiseTime_one]
  simp

theorem halfMaxDeformation_ι₀ (p : Over Y) (α : C(I, I)) (hα0 : α 0 = 0) :
    SSet.ι₀ ≫ halfMaxDeformation hInter2 U hAnti p α = 𝟙 _ := by
  have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
  apply NatTrans.ext; funext d; rcases d with ⟨d⟩
  apply ConcreteCategory.hom_ext; intro τ
  apply Subtype.ext; ext ⟨x, w⟩
  apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
  · exact halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 α (x, w) _
  · apply StdSimplex.weights_inj.1; ext v
    change (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α ((x, w),
          simplexTimeMap.{u} (stdSimplex.const.{u} 1 (0 : Fin 2) (op d)) w))).weights v =
      (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 (x, w))).weights v
    rw [simplexTimeMap_const_zero', halfMaxSpaceHomotopy_weights, hα0]
    simp

theorem halfMaxDeformation_ι₁ (p : Over Y) (α : C(I, I)) (hα1 : α 1 = 1) :
    SSet.ι₁ ≫ halfMaxDeformation hInter2 U hAnti p α =
      halfMaxRetraction hInter2 U hAnti p ≫ (locallyFiniteSliceMappingSpace U hAnti p).ι := by
  have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
  apply NatTrans.ext; funext d; rcases d with ⟨d⟩
  apply ConcreteCategory.hom_ext; intro τ
  apply Subtype.ext; ext ⟨x, w⟩
  apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
  · exact (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 α (x, w) _).trans
      (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 piecewiseTime (x, w) 1).symm
  · apply StdSimplex.weights_inj.1; ext v
    change (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α ((x, w),
          simplexTimeMap.{u} (stdSimplex.const.{u} 1 (1 : Fin 2) (op d)) w))).weights v =
      (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 piecewiseTime ((x, w), 1))).weights v
    rw [simplexTimeMap_const_one', halfMaxSpaceHomotopy_weights, halfMaxSpaceHomotopy_weights,
      hα1, piecewiseTime_one]

theorem halfMaxDeformation_reverseTime_ι₀ (p : Over Y) :
    SSet.ι₀ ≫ halfMaxDeformation hInter2 U hAnti p reverseTime =
      halfMaxRetraction hInter2 U hAnti p ≫ (locallyFiniteSliceMappingSpace U hAnti p).ι := by
  have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
  apply NatTrans.ext; funext d; rcases d with ⟨d⟩
  apply ConcreteCategory.hom_ext; intro τ
  apply Subtype.ext; ext ⟨x, w⟩
  apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
  · exact (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 reverseTime (x, w) _).trans
      (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 piecewiseTime (x, w) 1).symm
  · apply StdSimplex.weights_inj.1; ext v
    change (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 reverseTime ((x, w),
          simplexTimeMap.{u} (stdSimplex.const.{u} 1 (0 : Fin 2) (op d)) w))).weights v =
      (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 piecewiseTime ((x, w), 1))).weights v
    rw [simplexTimeMap_const_zero', halfMaxSpaceHomotopy_weights, halfMaxSpaceHomotopy_weights,
      reverseTime_zero, piecewiseTime_one]

theorem halfMaxDeformation_reverseTime_ι₁ (p : Over Y) :
    SSet.ι₁ ≫ halfMaxDeformation hInter2 U hAnti p reverseTime = 𝟙 _ := by
  have : Mono (cellularPresheafOfSupport_ι U hAnti) := mono_cellularPresheafOfSupport_ι U hAnti
  apply NatTrans.ext; funext d; rcases d with ⟨d⟩
  apply ConcreteCategory.hom_ext; intro τ
  apply Subtype.ext; ext ⟨x, w⟩
  apply relSpace_ext (cellularPresheafOfSupport_ι U hAnti) hInter2
  · exact halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 reverseTime (x, w) _
  · apply StdSimplex.weights_inj.1; ext v
    change (relWeights (cellularPresheafOfSupport_ι U hAnti)
        (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 reverseTime ((x, w),
          simplexTimeMap.{u} (stdSimplex.const.{u} 1 (1 : Fin 2) (op d)) w))).weights v =
      (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 (x, w))).weights v
    rw [simplexTimeMap_const_one', halfMaxSpaceHomotopy_weights, reverseTime_one]
    simp

/-- `halfMaxDeformation` preserves `Map^0` for every continuous time schedule `α : C(I, I)`:
if `τ` satisfies `LocallyFiniteSupportCondition` witnessed by `{O_v}`, then every interpolated
simplex `(τ, β)` has support contained in `support(τ)` and is witnessed by the exact same `{O_v}`. -/
theorem halfMaxDeformation_mem_locallyFinite (p : Over Y) (α : C(I, I))
    {d : SimplexCategoryᵒᵖ}
    (τ : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) d.unop)
    (hτ : τ ∈ (locallyFiniteSliceMappingSpace U hAnti p).obj d)
    (β : (Δ[1] : SSet.{u}).obj d) :
    (halfMaxDeformation hInter2 U hAnti p α).app d (τ, β) ∈
      (locallyFiniteSliceMappingSpace U hAnti p).obj d := by
  obtain ⟨O, hOopen, hOlf, hOsupp, hOinter⟩ := hτ
  refine ⟨O, hOopen, hOlf, fun v ↦ ?_, hOinter⟩
  have hSuppSub :
      Function.support (fun z ↦
        (relWeights (cellularPresheafOfSupport_ι U hAnti)
          (((halfMaxDeformation hInter2 U hAnti p α).app d (τ, β)).1 z)).weights v) ⊆
      Function.support (fun z ↦
        (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v) := by
    intro z hz
    change (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v ≠ 0
    intro h0
    apply hz
    change (relWeights (cellularPresheafOfSupport_ι U hAnti)
      (halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α (z, simplexTimeMap β z.2))).weights v = 0
    rw [halfMaxSpaceHomotopy_weights, h0,
      halfMaxCutoff_eq_zero_of_weight_eq_zero _ h0]
    ring
  exact (closure_mono hSuppSub).trans (hOsupp v)

/-- Restriction of `halfMaxDeformation` to `Map^0 ⊗ Δ[1] ⟶ Map^0`. -/
def halfMaxDeformationLocallyFinite (p : Over Y) (α : C(I, I)) :
    (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}) :=
  SSet.Subcomplex.lift
    (((locallyFiniteSliceMappingSpace U hAnti p).ι ▷ (Δ[1] : SSet.{u})) ≫
      halfMaxDeformation hInter2 U hAnti p α)
    (by
      rintro d _ ⟨⟨⟨τ, hτ⟩, β⟩, rfl⟩
      exact halfMaxDeformation_mem_locallyFinite hInter2 U hAnti p α τ hτ β)

@[simp] theorem halfMaxDeformationLocallyFinite_ι (p : Over Y) (α : C(I, I)) :
    halfMaxDeformationLocallyFinite hInter2 U hAnti p α ≫
        (locallyFiniteSliceMappingSpace U hAnti p).ι =
      ((locallyFiniteSliceMappingSpace U hAnti p).ι ▷ (Δ[1] : SSet.{u})) ≫
        halfMaxDeformation hInter2 U hAnti p α :=
  SSet.Subcomplex.lift_ι _ _

private def homotopyOfCylinder' {A B : SSet.{u}} {f g : A ⟶ B}
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
    exact x.property.elim

private theorem ι₀_whiskerRight' {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem ι₁_whiskerRight' {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- The inclusion `Map^0_{Top/Y}(p, |F|_Y) ↪ Map_{Top/Y}(p, |F|_Y)` is unconditionally a
simplicial homotopy equivalence (`HasSimplicialHomotopyInverse`), without requiring
paracompactness of `p.left` or the refuted Kan-complex claim of HTT Lemma 7.1.5.2. -/
theorem hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y) :
    HasSimplicialHomotopyInverse (locallyFiniteSliceMappingSpace U hAnti p).ι := by
  let M0 := locallyFiniteSliceMappingSpace U hAnti p
  refine ⟨halfMaxRetraction hInter2 U hAnti p, ⟨homotopyOfCylinder'
      (halfMaxDeformationLocallyFinite hInter2 U hAnti p reverseTime) ?_ ?_⟩,
    ⟨homotopyOfCylinder'
      (halfMaxDeformation hInter2 U hAnti p reverseTime)
      (halfMaxDeformation_reverseTime_ι₀ hInter2 U hAnti p)
      (halfMaxDeformation_reverseTime_ι₁ hInter2 U hAnti p)⟩⟩
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₀_whiskerRight', Category.assoc,
      halfMaxDeformation_reverseTime_ι₀, Category.assoc]
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₁_whiskerRight', Category.assoc,
      halfMaxDeformation_reverseTime_ι₁, Category.comp_id, Category.id_comp]

/-- The inclusion `Map^0_{Top/Y}(p, |F|_Y) ↪ Map_{Top/Y}(p, |F|_Y)` is unconditionally a weak
homotopy equivalence (`simplicialGeometricWeakEquivalences`). -/
theorem simplicialGeometricWeakEquivalences_locallyFiniteSliceMappingSpace_ι
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y) :
    simplicialGeometricWeakEquivalences (locallyFiniteSliceMappingSpace U hAnti p).ι :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι U hAnti hInter2 p)

end CanonicalDeformation

/-! ### Section 4: HTT Remark 7.1.5.3 for Straight-Line-Closed Intermediate Subcomplexes -/

section Remark7153

variable {Y : TopCat.{u}} {B : Set (Opens Y)}
variable {V : Type u} [LinearOrder V]
variable (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)

/-- Locally-finite straight-line homotopy closure for an intermediate subcomplex
`M¹ ⊆ Map_{Top/Y}(p, |F|_Y)` with time schedule `α : C(I, I)` (matching the hypothesis of
`BaseChangeRealization.simplicialGeometricWeakEquivalences_of_straightLineClosed`). -/
@[expose] def IsStraightLineClosed (p : Over Y)
    (M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex)
    (α : C(I, I)) : Prop :=
  ∀ (m : ℕ)
    (a : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⦋m⦌)
    (_ha : a ∈ M1.obj (op ⦋m⦌))
    (O' : V → Set (p.left × StdSimplex ℝ (Fin (m + 1))))
    (_hO'open : ∀ v, IsOpen (O' v))
    (_hO'lf : LocallyFinite O')
    (g' : V → C(p.left × StdSimplex ℝ (Fin (m + 1)), ℝ))
    (_hg'nonneg : ∀ v z, 0 ≤ g' v z)
    (_hg'supp : ∀ v, tsupport (g' v) ⊆ O' v)
    (_hg'sum : ∀ z, ∑' v, g' v z = 1)
    (_hO'pos : ∀ v, ∀ z ∈ O' v,
      0 < (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v)
    (H : C((p.left × StdSimplex ℝ (Fin (m + 1))) × I,
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).left))
    (hHbase : ∀ z t,
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom (H (z, t)) = p.hom z.1)
    (_hHweights : ∀ z t v,
      (relWeights (cellularPresheafOfSupport_ι U hAnti) (H (z, t))).weights v =
        (1 - (α t : ℝ)) * (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v +
          (α t : ℝ) * g' v z),
    ∃ G₁ : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (M1 : SSet.{u}),
      G₁ ≫ M1.ι = cylOfHomotopy H hHbase

/-- Verbatim straight-line homotopy closure condition (i)–(iv) of **HTT Remark 7.1.5.3**
(April 9, 2017, printed p. 706, PDF p. 724): any straight-line homotopy
`G_v(x, t) = (2t) g'_v(x) + (1 - 2t) g_v(x)` (for `t ≤ 1/2`) and `g'_v(x)` (for `t ≥ 1/2`)
with `tsupport (g' v) ⊆ { x | g_v(x) ≠ 0 }` and `t = 0` face in `M¹` factors through `M¹`. -/
@[expose] def IsPrintedStraightLineClosed (p : Over Y)
    (M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex) : Prop :=
  ∀ (m : ℕ)
    (a : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⦋m⦌)
    (_ha : a ∈ M1.obj (op ⦋m⦌))
    (g' : V → C(p.left × StdSimplex ℝ (Fin (m + 1)), ℝ))
    (_hg'nonneg : ∀ v z, 0 ≤ g' v z)
    (_hg'supp : ∀ v, tsupport (g' v) ⊆
      { z | (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v ≠ 0 })
    (_hg'sum : ∀ z, ∑' v, g' v z = 1)
    (H : C((p.left × StdSimplex ℝ (Fin (m + 1))) × I,
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).left))
    (hHbase : ∀ z t,
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom (H (z, t)) = p.hom z.1)
    (_hHweights : ∀ z t v,
      (relWeights (cellularPresheafOfSupport_ι U hAnti) (H (z, t))).weights v =
        if (t : ℝ) ≤ (1 / 2 : ℝ) then
          (2 * (t : ℝ)) * g' v z + (1 - 2 * (t : ℝ)) *
            (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v
        else g' v z),
    ∃ G₁ : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (M1 : SSet.{u}),
      G₁ ≫ M1.ι = cylOfHomotopy H hHbase

/-- Verbatim Remark 7.1.5.3 (i)–(iv) closure implies locally-finite straight-line closure
with `piecewiseTime`. -/
theorem IsPrintedStraightLineClosed.isStraightLineClosed {p : Over Y}
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (h : IsPrintedStraightLineClosed U hAnti p M1) :
    IsStraightLineClosed U hAnti p M1 piecewiseTime := by
  intro m a ha O' _ _ g' hg'nonneg hg'supp hg'sum hO'pos H hHbase hHweights
  refine h m a ha g' hg'nonneg
    (fun v z hz ↦ ne_of_gt (hO'pos v z (hg'supp v hz)))
    hg'sum H hHbase (fun z t v ↦ ?_)
  rw [hHweights z t v]
  change (1 - min (2 * (t : ℝ)) 1) * _ + min (2 * (t : ℝ)) 1 * _ = _
  split_ifs with ht
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

/-- `halfMaxDeformation` restricts inside any straight-line-closed subcomplex `M¹`. -/
theorem halfMaxDeformation_mem_of_isStraightLineClosed
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    {α : C(I, I)}
    (hStraight : IsStraightLineClosed U hAnti p M1 α)
    {d : SimplexCategoryᵒᵖ}
    (τ : SliceMappingSimplex p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) d.unop)
    (hτ : τ ∈ M1.obj d)
    (β : (Δ[1] : SSet.{u}).obj d) :
    (halfMaxDeformation hInter2 U hAnti p α).app d (τ, β) ∈ M1.obj d := by
  rcases d with ⟨⟨m⟩⟩
  let ι := cellularPresheafOfSupport_ι U hAnti
  let w : p.left × StdSimplex ℝ (Fin (m + 1)) → StdSimplex ℝ V := fun z ↦ relWeights ι (τ.1 z)
  have hw : ∀ v : V, Continuous (fun z ↦ (w z).weights v) :=
    fun v ↦ (continuous_relWeight ι v).comp τ.1.continuous
  let g' : V → C(p.left × StdSimplex ℝ (Fin (m + 1)), ℝ) := fun v ↦
    ⟨fun z ↦ (halfMaxCutoff (w z)).weights v,
      continuous_halfMaxCutoff_of_continuous_weights w hw v⟩
  let H := halfMaxSpaceHomotopy hInter2 U hAnti τ.1 α
  have hHbase : ∀ z t,
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom (H (z, t)) = p.hom z.1 :=
    fun z t ↦ (halfMaxSpaceHomotopy_base hInter2 U hAnti τ.1 α z t).trans (τ.2 z)
  obtain ⟨G₁, hG₁⟩ := hStraight m τ hτ
    (quarterMaxOpen w) (isOpen_quarterMaxOpen w hw) (locallyFinite_quarterMaxOpen w hw)
    g' (fun v z ↦ (halfMaxCutoff (w z)).nonneg v)
    (tsupport_halfMaxCutoff_subset_quarterMaxOpen w hw)
    (fun z ↦ tsum_halfMaxCutoff (w z))
    (fun _ _ hz ↦ quarterMaxOpen_pos w hz)
    H hHbase (fun z t v ↦ halfMaxSpaceHomotopy_weights hInter2 U hAnti τ.1 α z t v)
  have hEq : (halfMaxDeformation hInter2 U hAnti p α).app (op ⦋m⦌) (τ, β) =
      (G₁ ≫ M1.ι).app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), β) := by
    rw [hG₁]
    apply Subtype.ext; ext ⟨x, s⟩
    have hId : stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋m⦌)) = 𝟙 ⦋m⦌ :=
      Equiv.apply_symm_apply _ _
    change H ((x, s), simplexTimeMap β s) =
      H ((x, s.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))).toOrderHom),
        simplexTimeMap β s)
    rw [hId]
    exact congrArg (fun u ↦ H ((x, u), simplexTimeMap β s)) (StdSimplex.map_id s).symm
  rw [hEq]
  exact (G₁.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), β)).2

/-- Restriction of `halfMaxDeformation` to `M¹ ⊗ Δ[1] ⟶ M¹` for any straight-line-closed
subcomplex `M¹`. -/
def halfMaxDeformationIntermediate
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    {α : C(I, I)}
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    (M1 : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (M1 : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((M1.ι ▷ (Δ[1] : SSet.{u})) ≫ halfMaxDeformation hInter2 U hAnti p α)
    (by
      rintro d _ ⟨⟨⟨τ, hτ⟩, β⟩, rfl⟩
      exact halfMaxDeformation_mem_of_isStraightLineClosed U hAnti hInter2 p hStraight τ hτ β)

@[simp] theorem halfMaxDeformationIntermediate_ι
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    {α : C(I, I)}
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    halfMaxDeformationIntermediate U hAnti hInter2 p hStraight ≫ M1.ι =
      (M1.ι ▷ (Δ[1] : SSet.{u})) ≫ halfMaxDeformation hInter2 U hAnti p α :=
  SSet.Subcomplex.lift_ι _ _

/-- A map admitting forward simplicial homotopies `𝟙 A ~ f ≫ g` and `𝟙 B ~ g ≫ f` is a weak
homotopy equivalence (without needing either `A` or `B` to be Kan). -/
private theorem simplicialGeometricWeakEquivalences_of_forwardHomotopyInverse
    {A B : SSet.{u}} {f : A ⟶ B} (g : B ⟶ A)
    (H : SSet.Homotopy (𝟙 A) (f ≫ g)) (K : SSet.Homotopy (𝟙 B) (g ≫ f)) :
    simplicialGeometricWeakEquivalences f := by
  apply isWeakHomotopyEquivalence_of_homotopyInverse (toTop.map f).hom (toTop.map g).hom
  · have h := (realizeHomotopy H).symm
    rw [toTop.map_comp, toTop.map_id] at h
    exact h
  · have h := (realizeHomotopy K).symm
    rw [toTop.map_comp, toTop.map_id] at h
    exact h

/-- **HTT Remark 7.1.5.3 (first inclusion, weak homotopy equivalence without Kan hypothesis)**:
For any subcomplex `M¹` with `Map^0 ≤ M¹ ≤ Map` closed under locally-finite straight-line
homotopies (with any continuous `α : C(I, I)` satisfying `α 0 = 0`, `α 1 = 1`), the inclusion
`Map^0 ↪ M¹` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_locallyFinite_to_intermediate
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE hMap0) := by
  let M0 := locallyFiniteSliceMappingSpace U hAnti p
  let r : (M1 : SSet.{u}) ⟶ (M0 : SSet.{u}) := M1.ι ≫ halfMaxRetraction hInter2 U hAnti p
  refine simplicialGeometricWeakEquivalences_of_forwardHomotopyInverse r
    (homotopyOfCylinder' (halfMaxDeformationLocallyFinite hInter2 U hAnti p α) ?_ ?_)
    (homotopyOfCylinder' (halfMaxDeformationIntermediate U hAnti hInter2 p hStraight) ?_ ?_)
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₀_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₁_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
    simp [r, M0]
  · rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
      ← Category.assoc, ι₀_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
      ← Category.assoc, ι₁_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
    simp [r, M0]

/-- **HTT Remark 7.1.5.3 (second inclusion, weak homotopy equivalence without Kan or
paracompactness hypotheses)**:
For any subcomplex `M¹` with `Map^0 ≤ M¹ ≤ Map` closed under locally-finite straight-line
homotopies, the inclusion `M¹ ↪ Map` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_intermediate_to_full
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    simplicialGeometricWeakEquivalences M1.ι := by
  let r : sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⟶
      (M1 : SSet.{u}) :=
    halfMaxRetraction hInter2 U hAnti p ≫ SSet.Subcomplex.homOfLE hMap0
  refine simplicialGeometricWeakEquivalences_of_forwardHomotopyInverse r
    (homotopyOfCylinder' (halfMaxDeformationIntermediate U hAnti hInter2 p hStraight) ?_ ?_)
    (homotopyOfCylinder' (halfMaxDeformation hInter2 U hAnti p α)
      (halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0) ?_)
  · rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
      ← Category.assoc, ι₀_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
      ← Category.assoc, ι₁_whiskerRight', Category.assoc,
      halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
    simp [r]
  · rw [halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
    simp [r]

/-- **HTT Remark 7.1.5.3 (both inclusions, weak homotopy equivalences)**:
Both `Map^0 ↪ M¹` and `M¹ ↪ Map` are weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_of_straightLineClosed_both
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE hMap0) ∧
      simplicialGeometricWeakEquivalences M1.ι :=
  ⟨simplicialGeometricWeakEquivalences_locallyFinite_to_intermediate
      U hAnti hInter2 p hMap0 hα0 hα1 hStraight,
    simplicialGeometricWeakEquivalences_intermediate_to_full
      U hAnti hInter2 p hMap0 hα0 hα1 hStraight⟩

/-- **HTT Remark 7.1.5.3 (first inclusion, simplicial homotopy equivalence)**:
When `M¹` is a Kan complex containing `Map^0` and closed under straight-line homotopies, the
first inclusion `Map^0 ↪ M¹` is a genuine simplicial homotopy equivalence
(`HasSimplicialHomotopyInverse`), without requiring `Map^0` to be Kan. -/
theorem hasSimplicialHomotopyInverse_locallyFinite_to_intermediate
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE hMap0) := by
  let M0 := locallyFiniteSliceMappingSpace U hAnti p
  let r : (M1 : SSet.{u}) ⟶ (M0 : SSet.{u}) := M1.ι ≫ halfMaxRetraction hInter2 U hAnti p
  have hM1Fwd : SSet.Homotopy (𝟙 (M1 : SSet.{u})) (r ≫ SSet.Subcomplex.homOfLE hMap0) :=
    homotopyOfCylinder' (halfMaxDeformationIntermediate U hAnti hInter2 p hStraight)
      (by
        rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
          ← Category.assoc, ι₀_whiskerRight', Category.assoc,
          halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0, Category.comp_id, Category.id_comp])
      (by
        rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
          ← Category.assoc, ι₁_whiskerRight', Category.assoc,
          halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
        simp [r, M0])
  refine ⟨r, ⟨homotopyOfCylinder'
      (halfMaxDeformationLocallyFinite hInter2 U hAnti p reverseTime) ?_ ?_⟩,
    (equivalence_simplicialHomotopy (M1 : SSet.{u}) (M1 : SSet.{u})).symm ⟨hM1Fwd⟩⟩
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₀_whiskerRight', Category.assoc,
      halfMaxDeformation_reverseTime_ι₀]
    simp [r, M0]
  · rw [← cancel_mono M0.ι, Category.assoc, halfMaxDeformationLocallyFinite_ι,
      ← Category.assoc, ι₁_whiskerRight', Category.assoc,
      halfMaxDeformation_reverseTime_ι₁, Category.comp_id, Category.id_comp]

/-- **HTT Remark 7.1.5.3 (second inclusion, simplicial homotopy equivalence)**:
When `M¹` is a Kan complex containing `Map^0` and closed under straight-line homotopies, the
second inclusion `M¹ ↪ Map` is a genuine simplicial homotopy equivalence
(`HasSimplicialHomotopyInverse`). -/
theorem hasSimplicialHomotopyInverse_intermediate_to_full
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    HasSimplicialHomotopyInverse M1.ι := by
  let r : sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⟶
      (M1 : SSet.{u}) :=
    halfMaxRetraction hInter2 U hAnti p ≫ SSet.Subcomplex.homOfLE hMap0
  have hM1Fwd : SSet.Homotopy (𝟙 (M1 : SSet.{u})) (M1.ι ≫ r) :=
    homotopyOfCylinder' (halfMaxDeformationIntermediate U hAnti hInter2 p hStraight)
      (by
        rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
          ← Category.assoc, ι₀_whiskerRight', Category.assoc,
          halfMaxDeformation_ι₀ hInter2 U hAnti p α hα0, Category.comp_id, Category.id_comp])
      (by
        rw [← cancel_mono M1.ι, Category.assoc, halfMaxDeformationIntermediate_ι,
          ← Category.assoc, ι₁_whiskerRight', Category.assoc,
          halfMaxDeformation_ι₁ hInter2 U hAnti p α hα1]
        simp [r])
  refine ⟨r, (equivalence_simplicialHomotopy (M1 : SSet.{u}) (M1 : SSet.{u})).symm ⟨hM1Fwd⟩,
    ⟨homotopyOfCylinder' (halfMaxDeformation hInter2 U hAnti p reverseTime)
      (by rw [halfMaxDeformation_reverseTime_ι₀]; simp [r])
      (halfMaxDeformation_reverseTime_ι₁ hInter2 U hAnti p)⟩⟩

/-- **HTT Remark 7.1.5.3 (both inclusions, simplicial homotopy equivalences)**:
For any Kan subcomplex `M¹` containing `Map^0` and closed under straight-line homotopies,
both inclusions `Map^0 ↪ M¹` and `M¹ ↪ Map` admit simplicial homotopy inverses. -/
theorem hasSimplicialHomotopyInverse_of_straightLineClosed_both
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    {α : C(I, I)} (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : IsStraightLineClosed U hAnti p M1 α) :
    HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE hMap0) ∧
      HasSimplicialHomotopyInverse M1.ι :=
  ⟨hasSimplicialHomotopyInverse_locallyFinite_to_intermediate
      U hAnti hInter2 p hMap0 hα0 hα1 hStraight,
    hasSimplicialHomotopyInverse_intermediate_to_full
      U hAnti hInter2 p hMap0 hα0 hα1 hStraight⟩

/-- **HTT Remark 7.1.5.3 (verbatim printed statement)**:
Under the exact straight-line homotopy closure conditions (i)–(iv) of Remark 7.1.5.3
(`IsPrintedStraightLineClosed`), for any Kan subcomplex `M¹` with `Map^0 ≤ M¹ ≤ Map`,
both inclusions `Map^0 ↪ M¹` and `M¹ ↪ Map` are simplicial homotopy equivalences (and hence
weak homotopy equivalences). -/
theorem hasSimplicialHomotopyInverse_of_printedStraightLineClosed_both
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    (hStraight : IsPrintedStraightLineClosed U hAnti p M1) :
    HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE hMap0) ∧
      HasSimplicialHomotopyInverse M1.ι :=
  hasSimplicialHomotopyInverse_of_straightLineClosed_both U hAnti hInter2 p hMap0
    piecewiseTime_zero piecewiseTime_one hStraight.isStraightLineClosed

theorem simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_both
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    (hStraight : IsPrintedStraightLineClosed U hAnti p M1) :
    simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE hMap0) ∧
      simplicialGeometricWeakEquivalences M1.ι :=
  simplicialGeometricWeakEquivalences_of_straightLineClosed_both U hAnti hInter2 p hMap0
    piecewiseTime_zero piecewiseTime_one hStraight.isStraightLineClosed

/-- The open `F_σ` basis `paracompactOpens Y` of HTT Proposition 7.1.1.1 / Lemma 7.1.5.2 is
closed under binary intersections. -/
theorem paracompactOpens_inf_mem {Y : TopCat.{u}} (W₁ W₂ : paracompactOpens Y) :
    W₁.1 ⊓ W₂.1 ∈ paracompactOpens Y := by
  classical
  have h := intersection_mem_paracompactOpens Y ({W₁, W₂} : Finset (paracompactOpens Y))
  have hEq : RealizedCoveringNerve.intersection (id : paracompactOpens Y → paracompactOpens Y)
      ({W₁, W₂} : Finset (paracompactOpens Y)) = W₁.1 ⊓ W₂.1 := by
    ext x
    simp [RealizedCoveringNerve.mem_intersection]
  rwa [hEq] at h

/-- **HTT Remark 7.1.5.3 on the literal open `F_σ` basis `paracompactOpens Y`** (simplicial
homotopy equivalences): for any Kan subcomplex `M¹` with `Map^0 ≤ M¹ ≤ Map` satisfying
conditions (i)–(iv) of Remark 7.1.5.3, both inclusions `Map^0 ↪ M¹` and `M¹ ↪ Map` are
simplicial homotopy equivalences. -/
theorem hasSimplicialHomotopyInverse_of_printedStraightLineClosed_paracompactOpens
    {Y : TopCat.{u}} {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    (hStraight : IsPrintedStraightLineClosed U hAnti p M1) :
    HasSimplicialHomotopyInverse (SSet.Subcomplex.homOfLE hMap0) ∧
      HasSimplicialHomotopyInverse M1.ι :=
  hasSimplicialHomotopyInverse_of_printedStraightLineClosed_both U hAnti paracompactOpens_inf_mem p
    hMap0 hStraight

/-- **HTT Remark 7.1.5.3 on the literal open `F_σ` basis `paracompactOpens Y`** (weak homotopy
equivalences, without assuming `M¹` is Kan). -/
theorem simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_paracompactOpens
    {Y : TopCat.{u}} {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y)
    {M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex}
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    (hStraight : IsPrintedStraightLineClosed U hAnti p M1) :
    simplicialGeometricWeakEquivalences (SSet.Subcomplex.homOfLE hMap0) ∧
      simplicialGeometricWeakEquivalences M1.ι :=
  simplicialGeometricWeakEquivalences_of_printedStraightLineClosed_both U hAnti
    paracompactOpens_inf_mem p hMap0 hStraight

end Remark7153

/-! ### Section 5: Compatibility with `OrderedSupportData` / `locallyFiniteMapSubcomplex` -/

section OrderedSupportDataCompat

/-- Compatibility with `ClosedSubspaceSectionExtension.locallyFiniteMapSubcomplex`:
the inclusion `locallyFiniteMapSubcomplex D p ↪ sliceMappingSpace p D.obj` is unconditionally
a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_locallyFiniteMapSubcomplex_ι
    {Y : TopCat.{u}} {B : Set (Opens Y)}
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData B V) (p : Over Y) :
    HasSimplicialHomotopyInverse (locallyFiniteMapSubcomplex D p).ι := by
  rw [← locallyFiniteSliceMappingSpace_orderedSupportData D p]
  exact hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι
    D.supportOpen (fun h ↦ D.supportOpen_antitone h) hInter2 p

/-- Compatibility with `ClosedSubspaceSectionExtension.locallyFiniteMapSubcomplex`:
the inclusion `locallyFiniteMapSubcomplex D p ↪ sliceMappingSpace p D.obj` is unconditionally
a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_locallyFiniteMapSubcomplex_ι
    {Y : TopCat.{u}} {B : Set (Opens Y)}
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData B V) (p : Over Y) :
    simplicialGeometricWeakEquivalences (locallyFiniteMapSubcomplex D p).ι :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_locallyFiniteMapSubcomplex_ι hInter2 D p)

end OrderedSupportDataCompat

/-! ### Section 6: The Corrected Form of HTT Lemma 7.1.5.2 -/

section CorrectedLemma7152

/-- **Corrected form of HTT Lemma 7.1.5.2** (April 9, 2017, printed pp. 704–705) on the literal
basis `paracompactOpens Y` of open `F_σ` subsets: the full mapping space
`Map_{Top/Y}(p, |F|_Y)` is a Kan complex and the inclusion
`i : Map^0_{Top/Y}(p, |F|_Y) ↪ Map_{Top/Y}(p, |F|_Y)` of the printed support condition `(∗)` is a
simplicial homotopy equivalence, hence a weak homotopy equivalence.

The printed lemma also asserts that `Map^0` is a Kan complex. That clause is false
(`BaseChangeRealization.not_kanComplex_locallyFiniteSliceMappingSpace`), and it is the only
clause omitted here. No paracompactness or separation hypothesis on `p.left` or `Y` is used. -/
theorem kanComplex_and_hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι
    {Y : TopCat.{u}} {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) (p : Over Y) :
    (sliceMappingSpace p
        (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).KanComplex ∧
      HasSimplicialHomotopyInverse (locallyFiniteSliceMappingSpace U hAnti p).ι ∧
      simplicialGeometricWeakEquivalences (locallyFiniteSliceMappingSpace U hAnti p).ι :=
  ⟨sliceMappingSpace_kanComplex p _,
    hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι U hAnti
      paracompactOpens_inf_mem p,
    simplicialGeometricWeakEquivalences_locallyFiniteSliceMappingSpace_ι U hAnti
      paracompactOpens_inf_mem p⟩

/-- **The Kan clause is the only failing clause of HTT Lemma 7.1.5.2.** There are paracompact
Hausdorff `Y` and `p.left`, with `U(∅)` the whole space as in hypothesis (b), for which `Map^0`
is not a Kan complex although, on the same data, `Map` is a Kan complex and the inclusion
`Map^0 ↪ Map` is a simplicial homotopy equivalence. In particular the printed conclusion cannot
be repaired by strengthening the comparison: it is the fibrancy of the source that fails. -/
theorem exists_not_kanComplex_and_hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι :
    ∃ (Y : TopCat.{u}) (_ : T2Space Y) (_ : ParacompactSpace Y)
      (p : Over Y) (_ : T2Space p.left) (_ : ParacompactSpace p.left)
      (V : Type u) (_ : LinearOrder V)
      (U : Finset V → paracompactOpens Y)
      (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀),
      U ∅ = ⟨⊤, univ_mem_paracompactOpenBasis⟩ ∧
      ¬ (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}).KanComplex ∧
      (sliceMappingSpace p
        (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).KanComplex ∧
      HasSimplicialHomotopyInverse (locallyFiniteSliceMappingSpace U hAnti p).ι := by
  obtain ⟨Y, hY₁, hY₂, p, hp₁, hp₂, V, hV, U, hAnti, hU, hKan⟩ :=
    not_kanComplex_locallyFiniteSliceMappingSpace.{u}
  have h := kanComplex_and_hasSimplicialHomotopyInverse_locallyFiniteSliceMappingSpace_ι
    U hAnti p
  exact ⟨Y, hY₁, hY₂, p, hp₁, hp₂, V, hV, U, hAnti, hU, hKan, h.1, h.2.1⟩

end CorrectedLemma7152

end

end HigherToposTheory.LocallyFiniteSupportHomotopyEquivalence
