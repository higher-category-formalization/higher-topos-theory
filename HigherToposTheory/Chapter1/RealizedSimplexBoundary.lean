module

public import Mathlib.Topology.Category.TopCat.Sphere
public import HigherToposTheory.Chapter1.RealizedBooleanCube

import HigherToposTheory.Chapter1.RealizedSimplexBoundaryCoordinates
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The realization of the boundary of a standard simplex

The boundary is the subspace where a barycentric coordinate vanishes.
After dropping one coordinate, the simplex is a compact convex body
in Euclidean space. A homeomorphism carrying its frontier to the unit
sphere identifies the realized inclusion with the disk boundary inclusion.

This is used to realize the skeletal cell attachments associated to
[HTT Example 1.2.14.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67)
and to construct CW objects for [Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory Convexity Opposite SSet Set
open scoped Simplicial TopCat

universe u

set_option autoImplicit false

namespace HigherToposTheory
namespace RealizedSimplex

noncomputable section

/-- The points where some barycentric coordinate vanishes. -/
def boundaryPoints (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  {w | ∃ j, w.weights j = 0}

theorem mem_boundaryPoints {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    w ∈ boundaryPoints n ↔ ∃ j, w.weights j = 0 := by rfl

/-- The actual realized boundary has precisely the zero-coordinate image. -/
theorem range_boundary (n : ℕ) :
    Set.range (toTop.map (SSet.boundary.{u} n).ι) =
      ⦋n⦌.toTopHomeo ⁻¹' boundaryPoints n := by
  simpa only [boundaryPoints, RealizedSimplexBoundaryCoordinates.barycentricBoundary] using
    RealizedSimplexBoundaryCoordinates.range_boundary.{u} n

/-- The homeomorphism with the zero-coordinate subspace is induced by
the actual simplicial boundary inclusion. -/
def boundaryHomeo (n : ℕ) : |(SSet.boundary.{u} n : SSet)| ≃ₜ boundaryPoints n := by
  let h := ⦋n⦌.toTopHomeo.{u}
  let f : |(SSet.boundary.{u} n : SSet)| → boundaryPoints n :=
    fun z ↦ ⟨h (toTop.map (SSet.boundary n).ι z), by
      change toTop.map (SSet.boundary n).ι z ∈ h ⁻¹' boundaryPoints n
      rw [← range_boundary]
      exact ⟨z, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b he ↦ RealizedBooleanCube.injective_realization _ (h.injective (congrArg Subtype.val he)), ?_⟩
    intro y
    have hy : h.symm y ∈ Set.range (toTop.map (SSet.boundary n).ι) := by
      rw [range_boundary]
      exact (show h (h.symm y) ∈ boundaryPoints n by simp)
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext ((congrArg h hz).trans (h.apply_symm_apply y))⟩
  let := compactSpace_realization (SSet.boundary.{u} n : SSet)
  let : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((h.continuous.comp (toTop.map (SSet.boundary n).ι).hom.continuous).subtype_mk _)

theorem boundaryHomeo_apply (n : ℕ) (z : |(SSet.boundary.{u} n : SSet)|) :
    (boundaryHomeo n z).val = ⦋n⦌.toTopHomeo (toTop.map (SSet.boundary n).ι z) := by
  rfl

open scoped BigOperators
open Finset Topology

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Keep the first n weights and recover the last one from their sum.
private def weights (n : ℕ) (x : Euclidean n) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i ↦ x i) (1 - ∑ i, x i)

private theorem weights_total {n : ℕ} (x : Euclidean n) : ∑ i, weights n x i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [weights]

private theorem continuous_weights (n : ℕ) (i : Fin (n + 1)) :
    Continuous (fun x : Euclidean n ↦ weights n x i) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [weights, Fin.snoc_last]
    exact continuous_const.sub (continuous_finsetSum _ (fun i _ ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i))
  | cast i =>
    simp only [weights, Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i

private def truncate (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) : Euclidean n :=
  WithLp.toLp 2 (fun i ↦ w.weights i.castSucc)

private theorem weights_truncate {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    weights n (truncate n w) i = w.weights i := by
  cases i using Fin.lastCases with
  | last =>
    have h := w.total_of_fintype
    rw [Fin.sum_univ_castSucc] at h
    simp only [weights, Fin.snoc_last, truncate, PiLp.toLp_apply]
    linarith
  | cast _ => simp [weights, truncate]

private def polytope (n : ℕ) : Set (Euclidean n) :=
  {x | ∀ i, 0 ≤ weights n x i}

private def simplexCoordinates (n : ℕ) : StdSimplex ℝ (Fin (n + 1)) ≃ₜ polytope n := by
  let f : StdSimplex ℝ (Fin (n + 1)) → polytope n :=
    fun w ↦ ⟨truncate n w, fun i ↦ (weights_truncate w i).symm ▸ w.nonneg i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply StdSimplex.ext
      ext i
      exact (weights_truncate a i).symm.trans
        ((congrArg (fun q : polytope n ↦ weights n q.val i) h).trans (weights_truncate b i))
    · intro x
      let w : StdSimplex ℝ (Fin (n + 1)) :=
        { weights := Finsupp.equivFunOnFinite.symm (weights n x.val)
          nonneg i := by simpa using x.property i
          total := by simpa [Finsupp.sum_fintype] using weights_total x.val }
      refine ⟨w, Subtype.ext ?_⟩
      ext i
      change w.weights i.castSucc = x.val i
      simp [w, weights]
  have hc : Continuous (truncate n) := (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun i ↦ StdSimplex.continuous_weights_apply ℝ i.castSucc)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) (hc.subtype_mk _)

private theorem simplexCoordinates_apply (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) :
    (simplexCoordinates n w).val = truncate n w := by
  rfl

private theorem weights_affine {n : ℕ} (x y : Euclidean n) (a b : ℝ) (h : a + b = 1)
    (i : Fin (n + 1)) :
    weights n (a • x + b • y) i = a * weights n x i + b * weights n y i := by
  cases i using Fin.lastCases with
  | last =>
    simp only [weights, Fin.snoc_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -h
  | cast i => simp [weights, smul_eq_mul]

private theorem convex_polytope (n : ℕ) : Convex ℝ (polytope n) := by
  intro x hx y hy a b ha hb hab i
  rw [weights_affine x y a b hab]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem closed_polytope (n : ℕ) : IsClosed (polytope n) := by
  have h : polytope n = ⋂ i, (weights n · i) ⁻¹' Ici 0 := by
    ext x
    simp [polytope]
  rw [h]
  exact isClosed_iInter (fun i ↦ isClosed_Ici.preimage (continuous_weights n i))

private theorem compact_polytope (n : ℕ) : IsCompact (polytope n) := by
  let : CompactSpace (polytope n) := (simplexCoordinates n).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

private theorem mem_interior_of_pos {n : ℕ} {x : Euclidean n}
    (h : ∀ i, 0 < weights n x i) : x ∈ interior (polytope n) := by
  let P : Set (Euclidean n) := ⋂ i, (weights n · i) ⁻¹' Ioi 0
  have ho : IsOpen P := isOpen_iInter_of_finite (fun i ↦ isOpen_Ioi.preimage (continuous_weights n i))
  have hsub : P ⊆ polytope n := fun _ hx i ↦ (Set.mem_iInter.1 hx i).le
  exact interior_maximal hsub ho (Set.mem_iInter.2 h)

private def center (n : ℕ) : Euclidean n :=
  WithLp.toLp 2 (fun _ ↦ (n + 1 : ℝ)⁻¹)

private theorem center_pos (n : ℕ) (i : Fin (n + 1)) : 0 < weights n (center n) i := by
  have hp : 0 < (n + 1 : ℝ) := by positivity
  cases i using Fin.lastCases with
  | last =>
    simp only [weights, center, Fin.snoc_last, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    have h : (n : ℝ) / (n + 1 : ℝ) < 1 := (div_lt_one hp).mpr (by linarith)
    linarith
  | cast _ => simpa only [weights, Fin.snoc_castSucc, center, PiLp.toLp_apply] using inv_pos.mpr hp

private theorem pos_of_mem_interior {n : ℕ} {x : Euclidean n}
    (h : x ∈ interior (polytope n)) (i : Fin (n + 1)) : 0 < weights n x i := by
  have hx := interior_subset h i
  by_contra! hi
  have he : weights n x i = 0 := le_antisymm hi hx
  let line (t : ℝ) : Euclidean n := (1 + t) • x + (-t) • center n
  have hc : Continuous line := by
    unfold line
    fun_prop
  have ho : IsOpen (line ⁻¹' interior (polytope n)) := isOpen_interior.preimage hc
  have hsub : line ⁻¹' interior (polytope n) ⊆ Iic 0 := by
    intro t ht
    have hpos := interior_subset ht i
    change 0 ≤ weights n ((1 + t) • x + (-t) • center n) i at hpos
    rw [weights_affine x (center n) (1 + t) (-t) (by ring), he, mul_zero, zero_add] at hpos
    exact (neg_nonneg.mp ((mul_nonneg_iff_of_pos_right (center_pos n i)).mp hpos))
  have hzero : 0 ∈ line ⁻¹' interior (polytope n) := by
    change line 0 ∈ interior (polytope n)
    simpa [line] using h
  have : (0 : ℝ) ∈ interior (Iic 0) := interior_maximal hsub ho hzero
  simp at this

private theorem mem_frontier_coordinates {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    (simplexCoordinates n w).val ∈ frontier (polytope n) ↔ w ∈ boundaryPoints n := by
  rw [← closure_sdiff_interior, (closed_polytope n).closure_eq]
  constructor
  · intro h
    by_contra hz
    apply h.2
    apply mem_interior_of_pos
    intro i
    rw [simplexCoordinates_apply, weights_truncate]
    exact lt_of_le_of_ne (w.nonneg i) (fun hi ↦ hz ⟨i, hi.symm⟩)
  · rintro ⟨i, hi⟩
    refine ⟨(simplexCoordinates n w).property, fun h ↦ ?_⟩
    have hpos := pos_of_mem_interior h i
    rw [simplexCoordinates_apply, weights_truncate, hi] at hpos
    exact lt_irrefl _ hpos

private theorem exists_diskChart (n : ℕ) :
    ∃ h : Euclidean n ≃ₜ Euclidean n, h '' polytope n = Metric.closedBall 0 1 ∧
      h '' frontier (polytope n) = Metric.sphere 0 1 := by
  have hi : (interior (polytope n)).Nonempty := ⟨center n, mem_interior_of_pos (center_pos n)⟩
  obtain ⟨h, _, hDisk, hSphere⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_polytope n) hi (compact_polytope n).isBounded
  rw [(closed_polytope n).closure_eq] at hDisk
  exact ⟨h, hDisk, hSphere⟩

private def diskChart (n : ℕ) : Euclidean n ≃ₜ Euclidean n :=
  (exists_diskChart n).choose

private theorem diskChart_polytope (n : ℕ) :
    diskChart n '' polytope n = Metric.closedBall 0 1 :=
  (exists_diskChart n).choose_spec.1

private theorem diskChart_frontier (n : ℕ) :
    diskChart n '' frontier (polytope n) = Metric.sphere 0 1 :=
  (exists_diskChart n).choose_spec.2

private def coordinatesToDisk (n : ℕ) : polytope n ≃ₜ Metric.closedBall (0 : Euclidean n) 1 :=
  ((diskChart n).image (polytope n)).trans (Homeomorph.setCongr (diskChart_polytope n))

private def boundaryPointsToSphere (n : ℕ) : boundaryPoints n ≃ₜ Metric.sphere (0 : Euclidean n) 1 := by
  let f : boundaryPoints n → Metric.sphere (0 : Euclidean n) 1 :=
    fun w ↦ ⟨diskChart n (truncate n w.val), by
      rw [← diskChart_frontier]
      exact ⟨truncate n w.val, by
        rw [← simplexCoordinates_apply]
        exact (mem_frontier_coordinates w.val).2 w.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' := (diskChart n).injective (congrArg Subtype.val h)
      apply Subtype.ext
      apply (simplexCoordinates n).injective
      exact Subtype.ext h'
    · intro y
      have h : y.val ∈ diskChart n '' frontier (polytope n) := (diskChart_frontier n).symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := h
      have hx' : x ∈ polytope n := by
        have hc := frontier_subset_closure hx
        rwa [(closed_polytope n).closure_eq] at hc
      let w := (simplexCoordinates n).symm ⟨x, hx'⟩
      have hw : (simplexCoordinates n w).val = x :=
        congrArg Subtype.val ((simplexCoordinates n).apply_symm_apply ⟨x, hx'⟩)
      refine ⟨⟨w, (mem_frontier_coordinates w).1 (hw.symm ▸ hx)⟩, Subtype.ext ?_⟩
      change diskChart n (truncate n w) = y.val
      exact (congrArg (diskChart n) hw).trans hxy
  let : CompactSpace |(SSet.boundary.{0} n : SSet)| := compactSpace_realization _
  let : CompactSpace (boundaryPoints n) := (boundaryHomeo.{0} n).compactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (((diskChart n).continuous.comp
      ((PiLp.continuous_toLp _ _).comp (continuous_pi fun i ↦
        StdSimplex.continuous_weights_apply ℝ i.castSucc))).comp continuous_subtype_val
      |>.subtype_mk _)

/-- The realized standard simplex is homeomorphic to the closed disk. -/
def diskHomeo (n : ℕ) : |(Δ[n] : SSet.{u})| ≃ₜ (𝔻 n : TopCat.{u}) :=
  ⦋n⦌.toTopHomeo.trans ((simplexCoordinates n).trans
    ((coordinatesToDisk n).trans Homeomorph.ulift.symm))

/-- The realized simplicial boundary is homeomorphic to the disk boundary. -/
def sphereHomeo (n : ℕ) : |(SSet.boundary.{u} n : SSet)| ≃ₜ (∂𝔻 n : TopCat.{u}) :=
  (boundaryHomeo n).trans ((boundaryPointsToSphere n).trans Homeomorph.ulift.symm)

/-- The homeomorphisms of the boundary and simplex intertwine their inclusions. -/
theorem boundary_disk_square (n : ℕ) :
    toTop.map (SSet.boundary.{u} n).ι ≫ (TopCat.isoOfHomeo (diskHomeo n)).hom =
      (TopCat.isoOfHomeo (sphereHomeo n)).hom ≫ TopCat.diskBoundaryInclusion n := by
  apply TopCat.ext
  intro z
  apply ULift.ext
  apply Subtype.ext
  change diskChart n (truncate n (⦋n⦌.toTopHomeo (toTop.map (SSet.boundary n).ι z))) =
    diskChart n (truncate n (boundaryHomeo n z).val)
  rw [boundaryHomeo_apply]

/-- The actual realized boundary inclusion is isomorphic, as an arrow,
to the boundary inclusion of the closed Euclidean disk. -/
def boundaryArrowIso (n : ℕ) :
    Arrow.mk (toTop.map (SSet.boundary.{u} n).ι) ≅ Arrow.mk (TopCat.diskBoundaryInclusion n) :=
  Arrow.isoMk (TopCat.isoOfHomeo (sphereHomeo n)) (TopCat.isoOfHomeo (diskHomeo n))
    (boundary_disk_square n).symm

end
end RealizedSimplex
end HigherToposTheory
