module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.PolyhedralCoveringDimension

/-!
# Examples and Negative Controls for Polyhedral Covering Dimension (HTT §7.2.3)

1. **Exact covering dimension `1` for `Fin 1 → ℝ`**: `hasCoveringDimLE_fin_real 1` gives
   `HasCoveringDimLE (Fin 1 → ℝ) 1`, while preconnectedness and `not_hasFiniteCoveringDimLE_zero`
   yield `¬ HasCoveringDimLE (Fin 1 → ℝ) 0`.
2. **0-dimensional discrete vertex complex (`n = 0`)**: the 3-vertex complex
   `{{0}, {1}, {2}}` in `StdSimplex ℝ (Fin 3)` is nonempty (with distinct vertices) and satisfies
   `HasCoveringDimLE _ 0`.
3. **Hollow triangle `∂Δ²` (`n = 1` in ambient `StdSimplex ℝ (Fin 3)`)**: the 1-dimensional
   polyhedral complex `{{0, 1}, {1, 2}, {0, 2}}` satisfies `HasCoveringDimLE _ 1` (even though its
   ambient simplex `Δ²` is 2-dimensional) and `¬ HasCoveringDimLE _ 0` (witnessed by its closed
   edge `stdSimplexFace {0, 1} ≃ₜ unitInterval`), proving sharpness of the bound at `n = 1` and
   that the cardinality bound `I.card ≤ n + 1` cannot be weakened.
4. **Empty complex and empty face**: both `stdSimplexComplex (∅ : Finset (Finset (Fin 3)))` and
   `stdSimplexFace (∅ : Finset (Fin 3))` are empty and satisfy `HasCoveringDimLE _ 0`.
-/

open Convexity Set TopologicalSpace Topology

namespace HigherToposTheory.Examples.PolyhedralCoveringDimension

/-! ### 1. Exact covering dimension `1` for `Fin 1 → ℝ` -/

example : HasCoveringDimLE (Fin 1 → ℝ) 1 ∧ ¬ HasCoveringDimLE (Fin 1 → ℝ) 0 := by
  refine ⟨hasCoveringDimLE_fin_real 1, fun h0 ↦ ?_⟩
  exact not_hasFiniteCoveringDimLE_zero (Fin 1 → ℝ) h0.toFinite

/-! ### 2. 0-dimensional 3-vertex complex in `StdSimplex ℝ (Fin 3)` -/

private def threeVertices : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}}

private noncomputable def stdVertex (i : Fin 3) : StdSimplex ℝ (Fin 3) :=
  ⟨Finsupp.single i 1,
    fun j ↦ by
      by_cases h : i = j
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact le_rfl,
    by simp⟩

example :
    HasCoveringDimLE (stdSimplexComplex threeVertices) 0 ∧
    ∃ x y : stdSimplexComplex threeVertices, x ≠ y := by
  have hOrder : ∀ I ∈ threeVertices, I.card ≤ 0 + 1 := by decide
  refine ⟨hasCoveringDimLE_stdSimplexComplex hOrder, ?_⟩
  have hv0 : stdVertex 0 ∈ stdSimplexComplex threeVertices := by
    refine ⟨{0}, by simp [threeVertices], ?_⟩
    intro i hi
    have : i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (Finsupp.single_eq_of_ne hne)
    simp [this]
  have hv1 : stdVertex 1 ∈ stdSimplexComplex threeVertices := by
    refine ⟨{1}, by simp [threeVertices], ?_⟩
    intro i hi
    have : i = 1 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (Finsupp.single_eq_of_ne hne)
    simp [this]
  refine ⟨⟨stdVertex 0, hv0⟩, ⟨stdVertex 1, hv1⟩, fun hEq ↦ ?_⟩
  have hW : (stdVertex 0).weights 0 = (stdVertex 1).weights 0 :=
    congrArg (fun z ↦ z.1.weights 0) hEq
  simp [stdVertex] at hW

/-! ### 3. Hollow triangle `∂Δ²`: exact covering dimension `1` and sharpness of `I.card ≤ n + 1` -/

private def hollowTriangle : Finset (Finset (Fin 3)) :=
  {{0, 1}, {1, 2}, {0, 2}}

/-- Continuous map from `unitInterval` onto the `{0, 1}`-edge of `hollowTriangle`. -/
private noncomputable def edgeParam : unitInterval → stdSimplexFace ({0, 1} : Finset (Fin 3)) :=
  fun t ↦
    ⟨⟨Finsupp.single (0 : Fin 3) (1 - (t : ℝ)) + Finsupp.single (1 : Fin 3) (t : ℝ),
      fun i ↦ by
        fin_cases i
        · simp [sub_nonneg.mpr t.2.2]
        · simp [t.2.1]
        · simp,
      by
        rw [Finsupp.sum_add_index' (by simp) (by intros; rfl),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        ring⟩,
    by
      intro i hi
      fin_cases i
      · simp
      · simp
      · exfalso
        exact (Finsupp.mem_support_iff.mp hi) (by simp)⟩

private theorem continuous_edgeParam : Continuous edgeParam := by
  have emb : Topology.IsEmbedding
      (fun w : stdSimplexFace ({0, 1} : Finset (Fin 3)) ↦ fun i : Fin 3 ↦ w.1.weights i) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).comp .subtypeVal
  rw [emb.continuous_iff]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun t : unitInterval ↦ (edgeParam t).1.weights 0
    have hEq : (fun t : unitInterval ↦ (edgeParam t).1.weights 0) =
        fun t : unitInterval ↦ (1 : ℝ) - (t : ℝ) := by
      funext t; simp [edgeParam]
    rw [hEq]
    exact continuous_const.sub continuous_subtype_val
  · change Continuous fun t : unitInterval ↦ (edgeParam t).1.weights 1
    have hEq : (fun t : unitInterval ↦ (edgeParam t).1.weights 1) =
        fun t : unitInterval ↦ (t : ℝ) := by
      funext t; simp [edgeParam]
    rw [hEq]
    exact continuous_subtype_val
  · change Continuous fun t : unitInterval ↦ (edgeParam t).1.weights 2
    have hEq : (fun t : unitInterval ↦ (edgeParam t).1.weights 2) =
        fun _ : unitInterval ↦ (0 : ℝ) := by
      funext t; simp [edgeParam]
    rw [hEq]
    exact continuous_const

example :
    HasCoveringDimLE (stdSimplexComplex hollowTriangle) 1 ∧
    ¬ HasCoveringDimLE (stdSimplexComplex hollowTriangle) 0 := by
  have hOrder : ∀ I ∈ hollowTriangle, I.card ≤ 1 + 1 := by decide
  refine ⟨hasCoveringDimLE_stdSimplexComplex hOrder, fun h0 ↦ ?_⟩
  let edgeInK : Set (stdSimplexComplex hollowTriangle) :=
    Subtype.val ⁻¹' stdSimplexFace ({0, 1} : Finset (Fin 3))
  have hEdgeClosed : IsClosed edgeInK :=
    (isClosed_stdSimplexFace ({0, 1} : Finset (Fin 3))).preimage continuous_subtype_val
  have hEdge0 : HasCoveringDimLE edgeInK 0 := h0.of_isClosed hEdgeClosed
  let e : edgeInK ≃ₜ stdSimplexFace ({0, 1} : Finset (Fin 3)) :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, {0, 1}, by simp [hollowTriangle], z.2⟩, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hFace0 : HasCoveringDimLE (stdSimplexFace ({0, 1} : Finset (Fin 3))) 0 :=
    hEdge0.of_homeomorph e
  have hBij : Function.Bijective edgeParam := by
    refine ⟨fun t₁ t₂ hEq ↦ ?_, fun w ↦ ?_⟩
    · have h1 := congrArg (fun z ↦ z.1.weights 1) hEq
      simp [edgeParam] at h1
      exact Subtype.ext h1
    · have hw2 : w.1.weights 2 = 0 :=
        Finsupp.notMem_support_iff.mp fun h2 ↦ by simpa using w.2 h2
      have hTot : w.1.weights 0 + w.1.weights 1 = 1 := by
        have hsum := w.1.total_of_fintype
        rw [Fin.sum_univ_three, hw2, add_zero] at hsum
        exact hsum
      let t : unitInterval := ⟨w.1.weights 1, w.1.weights_nonneg 1, w.1.weights_apply_le_one 1⟩
      refine ⟨t, Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ ?_))⟩
      fin_cases i
      · change (edgeParam t).1.weights 0 = w.1.weights 0
        simp [edgeParam, t]
        linarith
      · change (edgeParam t).1.weights 1 = w.1.weights 1
        simp [edgeParam, t]
      · change (edgeParam t).1.weights 2 = w.1.weights 2
        simp [edgeParam, hw2]
  have : T2Space (stdSimplexFace ({0, 1} : Finset (Fin 3))) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).comp .subtypeVal).t2Space
  let hHomeo : unitInterval ≃ₜ stdSimplexFace ({0, 1} : Finset (Fin 3)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective edgeParam hBij) continuous_edgeParam
  have hUnit0 : HasCoveringDimLE unitInterval 0 := hFace0.of_homeomorph hHomeo.symm
  have : Nontrivial unitInterval := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact not_hasFiniteCoveringDimLE_zero unitInterval hUnit0.toFinite

/-! ### 4. Empty complex and empty face -/

example :
    IsEmpty (stdSimplexComplex (∅ : Finset (Finset (Fin 3)))) ∧
    HasCoveringDimLE (stdSimplexComplex (∅ : Finset (Finset (Fin 3)))) 0 ∧
    IsEmpty (stdSimplexFace (∅ : Finset (Fin 3))) ∧
    HasCoveringDimLE (stdSimplexFace (∅ : Finset (Fin 3))) 0 := by
  refine ⟨⟨fun ⟨_, I, hI, _⟩ ↦ Finset.notMem_empty I hI⟩,
    hasCoveringDimLE_stdSimplexComplex (fun _ hI ↦ (Finset.notMem_empty _ hI).elim),
    ⟨fun ⟨w, hw⟩ ↦ w.weights_ne_zero (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hw))⟩,
    hasCoveringDimLE_stdSimplexFace (by simp)⟩

end HigherToposTheory.Examples.PolyhedralCoveringDimension
