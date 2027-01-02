module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The collapsed-prefix quotient of the unit cube

A coordinate equal to one makes all earlier coordinates irrelevant to the
barycentric point. This gives the cubical quotient used in the forward
direction of HTT Proposition 5.3.1.15 (April 9, 2017, printed p. 384).
-/

public section

open Convexity
open scoped BigOperators unitInterval

namespace HigherToposTheory.CollapsedPrefixCube
noncomputable section

variable {d : ℕ}

/-- Two cube points agree, or agree from a saturated coordinate onward. -/
@[expose] def Rel (x y : Fin d → I) : Prop :=
  x = y ∨ ∃ j : Fin d, x j = 1 ∧ ∀ i : Fin d, j ≤ i → x i = y i

/-- The initial weight is the mass left after all coordinates have been used.
Each other weight is the coordinate times the mass left by later coordinates. -/
def weight (x : Fin d → I) : Fin (d + 1) → ℝ :=
  Fin.cons (∏ j : Fin d, (1 - (x j : ℝ))) fun i =>
    (x i : ℝ) * ∏ j ∈ Finset.univ.filter (i < ·), (1 - (x j : ℝ))

@[simp] theorem weight_zero (x : Fin d → I) :
    weight x 0 = ∏ j : Fin d, (1 - (x j : ℝ)) := by
  unfold weight
  rfl

@[simp] theorem weight_succ (x : Fin d → I) (i : Fin d) :
    weight x i.succ = (x i : ℝ) * ∏ j ∈ Finset.univ.filter (i < ·), (1 - (x j : ℝ)) := by
  unfold weight
  rfl

private theorem weight_last (x : Fin (d + 1) → I) :
    weight x (Fin.last (d + 1)) = x (Fin.last d) := by
  rw [← Fin.succ_last, weight_succ]
  have h : Finset.univ.filter (Fin.last d < ·) = ∅ := by
    ext j
    simp [not_lt_of_ge (Fin.le_last j)]
  simp [h]

private theorem weight_castSucc (x : Fin (d + 1) → I) (i : Fin (d + 1)) :
    weight x i.castSucc = weight (x ∘ Fin.castSucc) i * (1 - (x (Fin.last d) : ℝ)) := by
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, weight_zero, Function.comp_apply]
    exact Fin.prod_univ_castSucc _
  | succ i =>
    rw [← Fin.succ_castSucc, weight_succ, weight_succ]
    simp only [Function.comp_apply]
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true]
    exact (mul_assoc _ _ _).symm

private theorem weight_nonneg (x : Fin d → I) (i : Fin (d + 1)) : 0 ≤ weight x i := by
  cases i using Fin.cases with
  | zero =>
    rw [weight_zero]
    exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (x j).2.2
  | succ i =>
    rw [weight_succ]
    exact mul_nonneg (x i).2.1 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (x j).2.2)

private theorem weight_sum (x : Fin d → I) : ∑ i, weight x i = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [weight_last, weight_castSucc]
    rw [← Finset.sum_mul, ih, one_mul, sub_add_cancel]

private def simplexOfWeights (w : Fin (d + 1) → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) : StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hn i
  total := by simpa [Finsupp.sum_fintype] using hs

/-- The retained-product weights form a continuous map to the standard simplex. -/
def toSimplex (d : ℕ) : C(Fin d → I, StdSimplex ℝ (Fin (d + 1))) where
  toFun x := simplexOfWeights (weight x) (weight_nonneg x) (weight_sum x)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous_iff]
    change Continuous (fun x : Fin d → I => weight x)
    have h (j : Fin d) : Continuous (fun x : Fin d → I => (x j : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply j)
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero =>
      simp only [weight_zero]
      exact continuous_finsetProd _ fun j _ => continuous_const.sub (h j)
    | succ i =>
      simp only [weight_succ]
      exact (h i).mul (continuous_finsetProd _ fun j _ => continuous_const.sub (h j))

@[simp] theorem toSimplex_weights (x : Fin d → I) (i : Fin (d + 1)) :
    (toSimplex d x).weights i = weight x i := by
  unfold toSimplex
  rfl

/-- The residual weight vanishes exactly when some coordinate is saturated. -/
theorem weight_zero_eq_zero (x : Fin d → I) :
    weight x 0 = 0 ↔ ∃ j : Fin d, x j = 1 := by
  rw [weight_zero, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun j => ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]; rfl⟩

/-- A coordinate weight vanishes at a zero coordinate or through later saturation. -/
theorem weight_succ_eq_zero (x : Fin d → I) (i : Fin d) :
    weight x i.succ = 0 ↔ x i = 0 ∨ ∃ j : Fin d, i < j ∧ x j = 1 := by
  rw [weight_succ, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
  refine or_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩ ?_
  exact exists_congr fun j =>
    and_congr_right fun _ => ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]; rfl⟩

private theorem weight_eq_of_rel {x y : Fin d → I} (h : Rel x y) :
    ∀ i, weight x i = weight y i := by
  rcases h with rfl | ⟨j, hj, h⟩
  · intro i
    rfl
  have hy : y j = 1 := (h j le_rfl).symm.trans hj
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [(weight_zero_eq_zero x).mpr ⟨j, hj⟩, (weight_zero_eq_zero y).mpr ⟨j, hy⟩]
  | succ i =>
    by_cases hi : i < j
    · rw [(weight_succ_eq_zero x i).mpr (.inr ⟨j, hi, hj⟩),
        (weight_succ_eq_zero y i).mpr (.inr ⟨j, hi, hy⟩)]
    · have hji := le_of_not_gt hi
      rw [weight_succ, weight_succ, h i hji]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by
        rw [h k (hji.trans (Finset.mem_filter.mp hk).2.le)]

private theorem rel_of_weight_eq {x y : Fin d → I}
    (h : ∀ i, weight x i = weight y i) : Rel x y := by
  induction d with
  | zero => exact .inl (Subsingleton.elim _ _)
  | succ d ih =>
    have hl : x (Fin.last d) = y (Fin.last d) := by
      apply Subtype.ext
      simpa only [weight_last] using h (Fin.last (d + 1))
    by_cases hs : x (Fin.last d) = 1
    · exact .inr ⟨Fin.last d, hs, fun i hi =>
        (le_antisymm (Fin.le_last i) hi) ▸ hl⟩
    have hn : 1 - (y (Fin.last d) : ℝ) ≠ 0 := by
      intro hz
      exact hs (hl.trans (Subtype.ext (sub_eq_zero.mp hz).symm))
    have he (i : Fin (d + 1)) :
        weight (x ∘ Fin.castSucc) i = weight (y ∘ Fin.castSucc) i := by
      apply mul_right_cancel₀ hn
      simpa only [weight_castSucc, hl] using h i.castSucc
    rcases ih he with heq | ⟨j, hj, h⟩
    · left
      funext i
      induction i using Fin.lastCases with
      | last => exact hl
      | cast i => exact congrFun heq i
    · right
      refine ⟨j.castSucc, hj, fun i hi => ?_⟩
      induction i using Fin.lastCases with
      | last => exact hl
      | cast i => exact h i (show j ≤ i from hi)

/-- The map to barycentric coordinates has exactly the collapsed-prefix fibers. -/
theorem toSimplex_eq_iff (x y : Fin d → I) :
    toSimplex d x = toSimplex d y ↔ Rel x y := by
  constructor
  · intro h
    apply rel_of_weight_eq
    intro i
    simpa only [toSimplex_weights] using congrArg (fun w : StdSimplex ℝ _ => w.weights i) h
  · intro h
    apply StdSimplex.ext
    ext i
    simpa only [toSimplex_weights] using weight_eq_of_rel h i

/-- The collapsed-prefix relation is an equivalence relation on the cube. -/
def setoid (d : ℕ) : Setoid (Fin d → I) where
  r := Rel
  iseqv := ⟨fun x => (toSimplex_eq_iff x x).mp rfl,
    fun h => (toSimplex_eq_iff _ _).mp ((toSimplex_eq_iff _ _).mpr h).symm,
    fun h k => (toSimplex_eq_iff _ _).mp
      (((toSimplex_eq_iff _ _).mpr h).trans ((toSimplex_eq_iff _ _).mpr k))⟩

@[simp] theorem setoid_rel_iff (x y : Fin d → I) : setoid d x y ↔ Rel x y := by
  unfold setoid
  rfl

/-- Every barycentric point is represented by a cube point. -/
theorem toSimplex_surjective (d : ℕ) : Function.Surjective (toSimplex d) := by
  induction d with
  | zero =>
    intro w
    refine ⟨fun i => i.elim0, ?_⟩
    have : Subsingleton (Fin (0 + 1)) := ⟨fun i j => Fin.ext (by omega)⟩
    exact Subsingleton.elim _ _
  | succ d ih =>
    intro w
    let a : I := ⟨w.weights (Fin.last (d + 1)),
      w.weights_nonneg _, w.weights_apply_le_one _⟩
    have hsum : ∑ i : Fin (d + 1), w.weights i.castSucc = 1 - (a : ℝ) :=
      eq_sub_of_add_eq (by rw [← Fin.sum_univ_castSucc]; exact w.total_of_fintype)
    -- Both branches use the same final-coordinate extension of the earlier cube.
    have hsnoc (x : Fin d → I)
        (hw : ∀ i : Fin (d + 1), weight x i * (1 - (a : ℝ)) = w.weights i.castSucc) :
        toSimplex (d + 1) (Fin.snoc x a) = w := by
      apply StdSimplex.ext
      ext i
      induction i using Fin.lastCases with
      | last => simp [weight_last, a]
      | cast i =>
        simpa only [toSimplex_weights, weight_castSucc, Fin.snoc_last,
          Fin.snoc_comp_castSucc] using hw i
    by_cases ha : (a : ℝ) = 1
    · have hzero : (fun i : Fin (d + 1) => w.weights i.castSucc) = 0 :=
        (Fintype.sum_eq_zero_iff_of_nonneg
          (f := fun i : Fin (d + 1) => w.weights i.castSucc)
          (fun i => w.weights_nonneg i.castSucc)).mp
          (hsum.trans (by rw [ha, sub_self]))
      refine ⟨Fin.snoc (fun _ => 0) a, hsnoc _ (fun i => ?_)⟩
      simp only [ha, sub_self, mul_zero, congrFun hzero i, Pi.zero_apply]
    · have hp : 0 < 1 - (a : ℝ) := sub_pos.mpr (lt_of_le_of_ne a.2.2 ha)
      let v := simplexOfWeights (fun i => w.weights i.castSucc / (1 - (a : ℝ)))
        (fun i => div_nonneg (w.weights_nonneg _) hp.le)
        (by simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hp.ne'])
      obtain ⟨x, hx⟩ := ih v
      refine ⟨Fin.snoc x a, hsnoc x (fun i => ?_)⟩
      have hw : weight x i = w.weights i.castSucc / (1 - (a : ℝ)) := by
        change weight x i = v.weights i
        simpa only [toSimplex_weights] using
          congrArg (fun w : StdSimplex ℝ _ => w.weights i) hx
      rw [hw, div_mul_cancel₀ _ hp.ne']

/-- The boundary of the barycentric simplex consists of the points with a zero weight. -/
@[expose] def simplexBoundary (d : ℕ) : Set (StdSimplex ℝ (Fin (d + 1))) :=
  {w | ∃ i, w.weights i = 0}

/-- The preimage of the barycentric boundary is exactly the actual cubical boundary. -/
theorem toSimplex_mem_boundary_iff (x : Fin d → I) :
    toSimplex d x ∈ simplexBoundary d ↔ x ∈ Cube.boundary (Fin d) := by
  change (∃ i, (toSimplex d x).weights i = 0) ↔ ∃ i, x i = 0 ∨ x i = 1
  simp only [toSimplex_weights]
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
      obtain ⟨j, hj⟩ := (weight_zero_eq_zero x).mp hi
      exact ⟨j, .inr hj⟩
    | succ i =>
      rcases (weight_succ_eq_zero x i).mp hi with hi | ⟨j, _, hj⟩
      · exact ⟨i, .inl hi⟩
      · exact ⟨j, .inr hj⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i.succ, (weight_succ_eq_zero x i).mpr (.inl hi)⟩
    · exact ⟨0, (weight_zero_eq_zero x).mpr ⟨i, hi⟩⟩

/-- The continuous barycentric map on the actual boundary. -/
def boundaryToSimplex (d : ℕ) : C(↥(Cube.boundary (Fin d)), ↥(simplexBoundary d)) where
  toFun x := ⟨toSimplex d x.val, (toSimplex_mem_boundary_iff x.val).mpr x.property⟩
  continuous_toFun := ((toSimplex d).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem boundaryToSimplex_val (x : Cube.boundary (Fin d)) :
    (boundaryToSimplex d x).val = toSimplex d x.val := by
  unfold boundaryToSimplex
  rfl

/-- The restriction of the collapsed-prefix relation to the actual boundary. -/
def boundarySetoid (d : ℕ) : Setoid ↥(Cube.boundary (Fin d)) :=
  Setoid.comap Subtype.val (setoid d)

private theorem isClosed_cubeBoundary (d : ℕ) : IsClosed (Cube.boundary (Fin d)) := by
  have h : Cube.boundary (Fin d) = ⋃ i : Fin d, {x | x i = 0} ∪ {x | x i = 1} := by
    ext x
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private def quotientHomeomorphOfFibers {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {s : Setoid X}
    (f : C(X, Y)) (hs : Function.Surjective f) (hf : ∀ x y, s x y ↔ f x = f y) :
    Quotient s ≃ₜ Y :=
  (Homeomorph.Quotient.congrRight hf).trans
    (f.continuous.isClosedMap.isQuotientMap f.continuous hs).homeomorph

local instance : T2Space (StdSimplex ℝ (Fin (d + 1))) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space

/-- The quotient of the cube by collapsed prefixes is homeomorphic to the standard simplex. -/
def quotientHomeomorph (d : ℕ) :
    Quotient (setoid d) ≃ₜ StdSimplex ℝ (Fin (d + 1)) :=
  quotientHomeomorphOfFibers (toSimplex d) (toSimplex_surjective d)
    fun x y => (toSimplex_eq_iff x y).symm

/-- The quotient of the actual cubical boundary is homeomorphic to the barycentric boundary. -/
def boundaryQuotientHomeomorph (d : ℕ) :
    Quotient (boundarySetoid d) ≃ₜ ↥(simplexBoundary d) := by
  letI : CompactSpace (Cube.boundary (Fin d)) :=
    isCompact_iff_compactSpace.mp (isClosed_cubeBoundary d).isCompact
  refine quotientHomeomorphOfFibers (boundaryToSimplex d) ?_ ?_
  · intro y
    obtain ⟨x, hx⟩ := toSimplex_surjective d y.val
    exact ⟨⟨x, (toSimplex_mem_boundary_iff x).mp (hx ▸ y.property)⟩, Subtype.ext hx⟩
  · intro x y
    rw [Subtype.ext_iff, boundaryToSimplex_val, boundaryToSimplex_val]
    exact (toSimplex_eq_iff x.val y.val).symm

@[simp] theorem quotientHomeomorph_mk (x : Fin d → I) :
    quotientHomeomorph d (Quotient.mk (setoid d) x) = toSimplex d x := by
  unfold quotientHomeomorph quotientHomeomorphOfFibers
  rfl

@[simp] theorem boundaryQuotientHomeomorph_mk (x : Cube.boundary (Fin d)) :
    boundaryQuotientHomeomorph d (Quotient.mk (boundarySetoid d) x) = boundaryToSimplex d x := by
  unfold boundaryQuotientHomeomorph quotientHomeomorphOfFibers
  rfl

/-- The continuous map of quotients induced by the actual boundary inclusion. -/
def boundaryInclusion (d : ℕ) : C(Quotient (boundarySetoid d), Quotient (setoid d)) where
  toFun := Quotient.map' Subtype.val (fun _ _ h => h)
  continuous_toFun := continuous_subtype_val.quotient_map' _

@[simp] theorem boundaryInclusion_mk (x : Cube.boundary (Fin d)) :
    boundaryInclusion d (Quotient.mk (boundarySetoid d) x) = Quotient.mk (setoid d) x.val := by
  unfold boundaryInclusion
  rfl

/-- The quotient homeomorphisms intertwine the actual boundary inclusions. -/
theorem boundaryInclusion_square (q : Quotient (boundarySetoid d)) :
    quotientHomeomorph d (boundaryInclusion d q) = (boundaryQuotientHomeomorph d q).val := by
  refine Quotient.inductionOn q fun x => ?_
  rw [boundaryInclusion_mk, quotientHomeomorph_mk, boundaryQuotientHomeomorph_mk,
    boundaryToSimplex_val]

end
end HigherToposTheory.CollapsedPrefixCube
