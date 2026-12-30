module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Bounded-Order Barycentric `ε`-Maps for Compact Metric Spaces (Corrected HTT Remark 7.2.3.3)

Finite-stage barycentric approximation for compact metric spaces, serving as an upstream
dependency for the positive-dimensional metrizable correction to **HTT Remark 7.2.3.3**
(April 9, 2017, [PDF p. 756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756),
printed p. 738; see Mardešić 1960, Introduction, on Freudenthal's metric theorem). The
unrestricted non-metrizable converse of Remark `7.2.3.3` remains refuted for `n ≥ 1`.

## Main definitions and results

1. **Real simplex skeletons and open vertex stars**:
   - `Skeleton m n`: the actual subspace `{w : StdSimplex ℝ (Fin m) // w.weights.support.card ≤ n + 1}`
     of Mathlib's topological standard simplex with the subspace topology.
   - `star i`: the open vertex star `{w : Skeleton m n | 0 < w.val.weights i}` (`isOpen_star`,
     `exists_mem_star`).
2. **Bilateral finite-stage characterization**:
   - `barycentric_subordinate`: for any finite open cover `V : Fin m → Set X` of a compact metric
     space `X` with `HasCoverOrderLE V n`, constructs a continuous barycentric map
     `f : C(X, Skeleton m n)` with `f ⁻¹' star i ⊆ V i` for every `i : Fin m`, by aggregating
     metric tent functions by cover label before normalizing.
   - `HasMeshApproximations X n`: for every `ε > 0`, there exist `m : ℕ` and
     `f : C(X, Skeleton m n)` whose open vertex-star preimages have pairwise distance `< ε`.
   - `dist_lt_of_eq`: equal-image points under such a map have distance `< ε`.
   - `HasMeshApproximations.exists_diam_lt`: equivalently, every `f ⁻¹' star i` has
     `Metric.diam (f ⁻¹' star i) < ε`.
   - `hasCoveringDimLE_iff_hasMeshApproximations` and
     `hasFiniteCoveringDimLE_iff_hasMeshApproximations`: on any compact metric space `X`,
     `HasCoveringDimLE X n ↔ HasFiniteCoveringDimLE X n ↔ HasMeshApproximations X n`.
3. **Realized finite carrier subcomplex, affine bonding map, and face-contained homotopy**:
   - `carrierSet f` / `Carrier f`: the closed (`isClosed_carrierSet`), compact
     (`isCompact_carrierSet`), finite-dimensional (`carrier_support_card_le`) subcomplex of
     `StdSimplex ℝ (Fin m)` consisting of all closed faces spanned by supports of values `f x`.
   - `refine_given_map`: given `HasMeshApproximations X n`, an earlier map
     `g : C(X, Skeleton k n)`, and `ε > 0`, produces a finer `ε`-map `f : C(X, Skeleton m n)` and
     vertex-label map `π : Fin m → Fin k` with `(f x).val.weights.support.image π ⊆ (g x).val.weights.support`.
   - `bond`: the continuous affine map `C(Carrier f, Carrier g)` induced by `StdSimplex.map π`
     with exact support image equation (`bond_support`).
   - `carrierHomotopy`: an explicit `ContinuousMap.Homotopy` from `(bond π hSub).comp (intoCarrier f)`
     to `intoCarrier g` whose path at each `x : X` remains in the closed face spanned by `g x`
     (`carrierHomotopy_support_subset`).
-/

public section

open Convexity Set TopologicalSpace

universe u

namespace HigherToposTheory
namespace BarycentricEpsilonMaps

noncomputable section

/-! ### Section 1: Real simplex skeletons and open vertex stars -/

/-- The `n`-skeleton of Mathlib's topological real standard simplex on `Fin m`: points whose
nonnegative barycentric weights summing to `1` have at most `n + 1` nonzero coordinates, with
the subspace topology. -/
abbrev Skeleton (m n : ℕ) :=
  { w : StdSimplex ℝ (Fin m) // w.weights.support.card ≤ n + 1 }

/-- The open vertex star of vertex `i : Fin m` in `Skeleton m n`: points with strictly positive
`i`-th barycentric coordinate. -/
@[expose]
def star {m n : ℕ} (i : Fin m) : Set (Skeleton m n) :=
  { w | 0 < w.val.weights i }

@[simp]
theorem mem_star_iff {m n : ℕ} {i : Fin m} {w : Skeleton m n} :
    w ∈ star i ↔ 0 < w.val.weights i :=
  Iff.rfl

theorem isOpen_star {m n : ℕ} (i : Fin m) : IsOpen (star (n := n) i) :=
  isOpen_lt continuous_const
    ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val)

/-- Every point of `Skeleton m n` lies in at least one open vertex star. -/
theorem exists_mem_star {m n : ℕ} (w : Skeleton m n) : ∃ i : Fin m, w ∈ star i := by
  obtain ⟨i, hi⟩ := w.val.support_weights_nonempty
  exact ⟨i, lt_of_le_of_ne (w.val.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩

/-! ### Section 2: Barycentric subordination and finite-stage mesh characterization -/

private theorem exists_finite_net {X : Type u} [MetricSpace X] [CompactSpace X]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : Finset X, ∀ x : X, ∃ p ∈ F, dist x p < δ := by
  classical
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun p : X ↦ Metric.ball p δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  exact ⟨F, fun x ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨p, hp, hxp⟩⟩

/-- Normalize finitely many real metric tent functions, aggregating all tents with the same cover
label before normalizing. This yields a continuous barycentric map into `Skeleton m n` subordinate
to any finite open cover of order `≤ n + 1`. -/
theorem barycentric_subordinate {X : Type u} [MetricSpace X] [CompactSpace X] {m n : ℕ}
    (V : Fin m → Set X) (hVo : ∀ i, IsOpen (V i)) (hVcov : (⋃ i, V i) = univ)
    (hVord : HasCoverOrderLE V n) :
    ∃ f : C(X, Skeleton m n), ∀ i, f ⁻¹' star i ⊆ V i := by
  classical
  obtain ⟨δ, hδ, hBalls⟩ := lebesgue_number_lemma_of_metric isCompact_univ hVo hVcov.ge
  choose label hSub using fun x : X ↦ hBalls x (mem_univ x)
  obtain ⟨F, hNet⟩ := exists_finite_net (X := X) δ hδ
  let tent (p : F) (i : Fin m) (x : X) : ℝ :=
    if label p.val = i then max (δ - dist x p.val) 0 else 0
  have hTentCont (p : F) (i : Fin m) : Continuous (tent p i) := by
    dsimp only [tent]
    split <;> fun_prop
  have hTentNonneg (p : F) (i : Fin m) (x : X) : 0 ≤ tent p i x := by
    dsimp only [tent]
    split <;> simp
  let w (i : Fin m) (x : X) : ℝ := ∑ p : F, tent p i x
  have hWCont (i : Fin m) : Continuous (w i) :=
    continuous_finsetSum _ fun p _ ↦ hTentCont p i
  have hWNonneg (i : Fin m) (x : X) : 0 ≤ w i x :=
    Finset.sum_nonneg fun p _ ↦ hTentNonneg p i x
  have hWSub (i : Fin m) {x : X} (hPos : 0 < w i x) : x ∈ V i := by
    by_contra hOut
    have hZero (p : F) : tent p i x = 0 := by
      by_cases hp : label p.val = i
      · have hLe : δ ≤ dist x p.val :=
          le_of_not_gt fun hLt ↦ hOut (hp ▸ hSub p.val hLt)
        simp [tent, hp, sub_nonpos.mpr hLe]
      · simp [tent, hp]
    simp [w, hZero] at hPos
  let D (x : X) : ℝ := ∑ i, w i x
  have hDCont : Continuous D := continuous_finsetSum _ fun i _ ↦ hWCont i
  have hDPos (x : X) : 0 < D x := by
    obtain ⟨p, hp, hDist⟩ := hNet x
    refine Finset.sum_pos' (fun i _ ↦ hWNonneg i x) ⟨label p, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun q _ ↦ hTentNonneg q _ x) ⟨⟨p, hp⟩, Finset.mem_univ _, ?_⟩
    dsimp only [tent]
    simp [sub_pos.mpr hDist]
  let f (x : X) : StdSimplex ℝ (Fin m) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ w i x / D x)
      nonneg i := by simpa using div_nonneg (hWNonneg i x) (hDPos x).le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ i, w i x / D x = 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ (hDPos x).ne' }
  have hFEq (x : X) (i : Fin m) : (f x).weights i = w i x / D x := by
    simp [f]
  have hFCont : Continuous f :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff.mpr
      (continuous_pi fun i ↦ by
        have hSame : (fun x ↦ (f x).weights i) = w i / D := funext fun x ↦ hFEq x i
        change Continuous (fun x ↦ (f x).weights i)
        rw [hSame]
        exact (hWCont i).div hDCont fun x ↦ (hDPos x).ne')
  have hSubV {x : X} {i : Fin m} (hi : i ∈ (f x).weights.support) : x ∈ V i := by
    apply hWSub i
    have hNe := Finsupp.mem_support_iff.mp hi
    rw [hFEq] at hNe
    by_contra! hLe
    exact hNe (by simp [le_antisymm hLe (hWNonneg i x)])
  have hCard (x : X) : (f x).weights.support.card ≤ n + 1 := by
    by_contra! hGt
    let e := (Fintype.equivFin ↥(f x).weights.support).symm
    have hLe : n + 2 ≤ Fintype.card ↥(f x).weights.support := by
      rw [Fintype.card_coe]
      omega
    let g (j : Fin (n + 2)) : Fin m := (e (j.castLE hLe)).val
    exact (hasCoverOrderLE_iff_forall_notMem.mp hVord) x g
      ((Subtype.val_injective.comp e.injective).comp (Fin.castLE_injective hLe))
      fun j ↦ hSubV (e (j.castLE hLe)).property
  refine ⟨⟨fun x ↦ ⟨f x, hCard x⟩, hFCont.subtype_mk _⟩, ?_⟩
  intro i x hx
  exact hSubV (Finsupp.mem_support_iff.mpr (show 0 < (f x).weights i from hx).ne')

/-- Uniform small mesh for inverse images of the open vertex stars of `Skeleton m n`.
This is stronger than merely requiring each point fiber to have small diameter. -/
@[expose]
def HasMeshApproximations (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (f : C(X, Skeleton m n)),
    ∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε

theorem hasMeshApproximations_of_hasFiniteCoveringDimLE {X : Type u} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasFiniteCoveringDimLE X n) :
    HasMeshApproximations X n := by
  classical
  intro ε hε
  obtain ⟨F, hNet⟩ := exists_finite_net (X := X) (ε / 2) (half_pos hε)
  let m := Fintype.card F
  let e : Fin m ≃ F := (Fintype.equivFin F).symm
  let U (i : Fin m) : Set X := Metric.ball (e i).val (ε / 2)
  have hCov : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p, hp, hNear⟩ := hNet x
    let j : F := ⟨p, hp⟩
    refine mem_iUnion.mpr ⟨e.symm j, ?_⟩
    simpa [U, j] using hNear
  obtain ⟨V, hVo, hVcov, hVU, hVord⟩ := h m U (fun _ ↦ Metric.isOpen_ball) hCov
  obtain ⟨f, hSub⟩ := barycentric_subordinate V hVo hVcov hVord
  refine ⟨m, f, ?_⟩
  intro i x y hx hy
  have hx' := Metric.mem_ball.mp (hVU i (hSub i hx))
  have hy' := Metric.mem_ball.mp (hVU i (hSub i hy))
  calc
    dist x y ≤ dist x (e i).val + dist y (e i).val := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx' hy'
    _ = ε := add_halves _

/-- Equal-image points under a barycentric `ε`-map have distance strictly less than `ε`. -/
theorem dist_lt_of_eq {X : Type u} [MetricSpace X] {m n : ℕ} {ε : ℝ} {f : C(X, Skeleton m n)}
    (hMesh : ∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε)
    {x y : X} (hEq : f x = f y) :
    dist x y < ε := by
  obtain ⟨i, hi⟩ := exists_mem_star (f x)
  exact hMesh i x y hi (show f y ∈ star i from hEq ▸ hi)

/-- From `HasMeshApproximations X n`, every `ε > 0` admits a continuous barycentric map into
`Skeleton m n` whose open vertex-star preimages have both pairwise distance `< ε` and metric
diameter strictly `< ε`. -/
theorem HasMeshApproximations.exists_diam_lt {X : Type u} [MetricSpace X] {n : ℕ}
    (h : HasMeshApproximations X n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f : C(X, Skeleton m n)),
      (∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε) ∧
      ∀ i, Metric.diam (f ⁻¹' star i) < ε := by
  obtain ⟨m, f, hMesh⟩ := h (ε / 2) (half_pos hε)
  refine ⟨m, f, fun i x y hx hy ↦ lt_trans (hMesh i x y hx hy) (half_lt_self hε), fun i ↦ ?_⟩
  have hLe : Metric.diam (f ⁻¹' star i) ≤ ε / 2 :=
    Metric.diam_le_of_forall_dist_le (half_pos hε).le fun x hx y hy ↦ (hMesh i x y hx hy).le
  exact lt_of_le_of_lt hLe (half_lt_self hε)

/-- Converse of `hasMeshApproximations_of_hasFiniteCoveringDimLE`: a supply of bounded-order
barycentric `ε`-maps directly recovers the Book's same-index arbitrary-cover predicate
`HasCoveringDimLE X n` on any compact metric space `X`. -/
theorem hasCoveringDimLE_of_hasMeshApproximations {X : Type u} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (h : HasMeshApproximations X n) :
    HasCoveringDimLE X n := by
  classical
  intro α U hUo hUcov
  cases isEmpty_or_nonempty X with
  | inl _ =>
    refine ⟨U, hUo, hUcov, fun _ ↦ Subset.rfl, ?_⟩
    exact hasCoverOrderLE_iff_forall_notMem.mpr fun x ↦ isEmptyElim x
  | inr hNe =>
    obtain ⟨δ, hδ, hBall⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUo hUcov.ge
    obtain ⟨m, f, hMesh⟩ := h δ hδ
    let V (i : Fin m) : Set X := f ⁻¹' star i
    have hVcov (x : X) : ∃ i, x ∈ V i := exists_mem_star (f x)
    have hChooseLabel (i : Fin m) : ∃ a, V i ⊆ U a := by
      by_cases hn : (V i).Nonempty
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨a, ha⟩ := hBall x (mem_univ x)
        exact ⟨a, fun y hy ↦ ha (hMesh i y x hy hx)⟩
      · obtain ⟨a, _⟩ := hBall hNe.some (mem_univ _)
        exact ⟨a, fun y hy ↦ (hn ⟨y, hy⟩).elim⟩
    choose π hSub using hChooseLabel
    have hVord : HasCoverOrderLE V n := by
      apply hasCoverOrderLE_iff_forall_notMem.mpr
      intro x φ hInj hAll
      let S := (f x).val.weights.support
      let g (j : Fin (n + 2)) : S :=
        ⟨φ j, Finsupp.mem_support_iff.mpr (show 0 < (f x).val.weights (φ j) from hAll j).ne'⟩
      have hLe := Fintype.card_le_of_injective g fun i j hEq ↦ hInj (congrArg Subtype.val hEq)
      rw [Fintype.card_fin, Fintype.card_coe] at hLe
      have hBd : S.card ≤ n + 1 := (f x).property
      omega
    refine ⟨fun a ↦ ⋃ (i : Fin m) (_ : π i = a), V i,
      fun _ ↦ isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (isOpen_star i).preimage f.continuous,
      ?_, ?_, hasCoverOrderLE_collapse π hVord⟩
    · apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := hVcov x
      exact mem_iUnion.mpr ⟨π i, mem_iUnion₂.mpr ⟨i, rfl, hi⟩⟩
    · intro a x hx
      obtain ⟨i, rfl, hi⟩ := mem_iUnion₂.mp hx
      exact hSub i hi

/-- Bilateral finite-stage characterization on compact metric spaces: covering dimension `≤ n`
holds if and only if `X` admits bounded-order barycentric `ε`-maps for every `ε > 0`. -/
theorem hasCoveringDimLE_iff_hasMeshApproximations {X : Type u} [MetricSpace X] [CompactSpace X]
    {n : ℕ} :
    HasCoveringDimLE X n ↔ HasMeshApproximations X n :=
  ⟨fun h ↦ hasMeshApproximations_of_hasFiniteCoveringDimLE h.toFinite,
   hasCoveringDimLE_of_hasMeshApproximations⟩

/-- Finite-cover variant of `hasCoveringDimLE_iff_hasMeshApproximations` on compact metric
spaces. -/
theorem hasFiniteCoveringDimLE_iff_hasMeshApproximations {X : Type u} [MetricSpace X]
    [CompactSpace X] {n : ℕ} :
    HasFiniteCoveringDimLE X n ↔ HasMeshApproximations X n :=
  ⟨hasMeshApproximations_of_hasFiniteCoveringDimLE,
   fun h ↦ (hasCoveringDimLE_of_hasMeshApproximations h).toFinite⟩

/-! ### Section 3: Realized finite carrier subcomplex, affine bonding map, and homotopy -/

/-- The finite subcomplex of `StdSimplex ℝ (Fin m)` actually visited by `f`, retaining every
closed subface of every support that occurs. This is strictly a finite polyhedral subcomplex,
not merely the set-theoretic image of `f`. -/
@[expose]
def carrierSet {X : Type u} [TopologicalSpace X] {m n : ℕ} (f : C(X, Skeleton m n)) :
    Set (StdSimplex ℝ (Fin m)) :=
  { w | ∃ x : X, w.weights.support ⊆ (f x).val.weights.support }

/-- The realized finite carrier subcomplex of `f`, endowed with the subspace topology from
`StdSimplex ℝ (Fin m)`. -/
abbrev Carrier {X : Type u} [TopologicalSpace X] {m n : ℕ} (f : C(X, Skeleton m n)) :=
  carrierSet f

theorem isClosed_carrierSet {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (f : C(X, Skeleton m n)) :
    IsClosed (carrierSet f) := by
  classical
  let S : Set (Finset (Fin m)) := Set.range fun x ↦ (f x).val.weights.support
  let face (I : Finset (Fin m)) : Set (StdSimplex ℝ (Fin m)) :=
    ⋂ i : { i // i ∉ I }, { w | w.weights i.val = 0 }
  have hClosedFace (I : Finset (Fin m)) : IsClosed (face I) :=
    isClosed_iInter fun i ↦ isClosed_eq (StdSimplex.continuous_weights_apply ℝ i.val) continuous_const
  have hMemFace (I : Finset (Fin m)) (w : StdSimplex ℝ (Fin m)) :
      w ∈ face I ↔ w.weights.support ⊆ I := by
    constructor
    · intro h i hi
      by_contra hNot
      exact (Finsupp.mem_support_iff.mp hi) (mem_iInter.mp h ⟨i, hNot⟩)
    · intro hSub
      apply mem_iInter.mpr
      intro i
      exact Finsupp.notMem_support_iff.mp fun hi ↦ i.property (hSub hi)
  have hEq : carrierSet f = ⋃ i : S, face i.val := by
    ext w
    constructor
    · rintro ⟨x, hSub⟩
      exact mem_iUnion.mpr ⟨⟨_, ⟨x, rfl⟩⟩, (hMemFace _ w).mpr hSub⟩
    · intro hw
      obtain ⟨⟨_, ⟨x, rfl⟩⟩, hx⟩ := mem_iUnion.mp hw
      exact ⟨x, (hMemFace _ w).mp hx⟩
  exact hEq ▸ isClosed_iUnion_of_finite fun i ↦ hClosedFace i.val

/-- The realized finite carrier subcomplex `carrierSet f` is compact in `StdSimplex ℝ (Fin m)`. -/
theorem isCompact_carrierSet {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (f : C(X, Skeleton m n)) :
    IsCompact (carrierSet f) := by
  have hEmb := StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin m)
  rw [hEmb.isCompact_iff]
  have hClosedImg : IsClosed ((fun w : StdSimplex ℝ (Fin m) ↦ (w.weights : Fin m → ℝ)) '' carrierSet f) :=
    hEmb.isClosedMap _ (isClosed_carrierSet f)
  have hSubBox :
      ((fun w : StdSimplex ℝ (Fin m) ↦ (w.weights : Fin m → ℝ)) '' carrierSet f) ⊆
        Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
    rintro _ ⟨w, -, rfl⟩ i -
    refine ⟨w.weights_nonneg i, ?_⟩
    have hLe : w.weights i ≤ ∑ j : Fin m, w.weights j :=
      Finset.single_le_sum (fun j _ ↦ w.weights_nonneg j) (Finset.mem_univ i)
    have hSum : ∑ j : Fin m, w.weights j = 1 := by
      have hTot := w.total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hTot
    exact hLe.trans_eq hSum
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hClosedImg hSubBox

/-- Every point of the realized carrier subcomplex `Carrier f` still has at most `n + 1` nonzero
barycentric coordinates. -/
theorem carrier_support_card_le {X : Type u} [TopologicalSpace X] {m n : ℕ}
    {f : C(X, Skeleton m n)} (w : Carrier f) :
    w.val.weights.support.card ≤ n + 1 := by
  obtain ⟨x, hSub⟩ := w.property
  exact (Finset.card_le_card hSub).trans (f x).property

/-- The corestriction of `f : C(X, Skeleton m n)` into its realized finite carrier subcomplex. -/
def intoCarrier {X : Type u} [TopologicalSpace X] {m n : ℕ} (f : C(X, Skeleton m n)) :
    C(X, Carrier f) :=
  ⟨fun x ↦ ⟨(f x).val, ⟨x, Finset.Subset.refl _⟩⟩,
   (continuous_subtype_val.comp f.continuous).subtype_mk _⟩

@[simp]
theorem intoCarrier_val {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (f : C(X, Skeleton m n)) (x : X) :
    (intoCarrier f x).val = (f x).val := by
  rfl

/-- Subordinate a finer `ε`-map to the actual open vertex stars of a given earlier map `g`.
For every positive coordinate of the finer map at `x`, its assigned vertex label in `Fin k` is
positive in `g x`. -/
theorem refine_given_map {X : Type u} [MetricSpace X] [CompactSpace X] {k n : ℕ}
    (h : HasMeshApproximations X n) (g : C(X, Skeleton k n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f : C(X, Skeleton m n)) (π : Fin m → Fin k),
      (∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε) ∧
      ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support := by
  classical
  cases isEmpty_or_nonempty X with
  | inl _ =>
    exact ⟨0, ⟨isEmptyElim, continuous_of_discreteTopology⟩, Fin.elim0,
      fun _ x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  | inr hNe =>
    let V (i : Fin k) : Set X := g ⁻¹' star i
    obtain ⟨δ, hδ, hBall⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (c := V) (fun i ↦ (isOpen_star i).preimage g.continuous)
      (fun x _ ↦ mem_iUnion.mpr (exists_mem_star (g x)))
    obtain ⟨m, f, hMesh⟩ := h (min δ ε) (lt_min hδ hε)
    have hLabel (i : Fin m) : ∃ j, f ⁻¹' star i ⊆ V j := by
      by_cases hn : (f ⁻¹' star i).Nonempty
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨j, hj⟩ := hBall x (mem_univ x)
        exact ⟨j, fun y hy ↦ hj ((hMesh i y x hy hx).trans_le (min_le_left _ _))⟩
      · obtain ⟨j, _⟩ := hBall hNe.some (mem_univ _)
        exact ⟨j, fun y hy ↦ (hn ⟨y, hy⟩).elim⟩
    choose π hSub using hLabel
    refine ⟨m, f, π, fun i x y hx hy ↦ (hMesh i x y hx hy).trans_le (min_le_right _ _), ?_⟩
    intro x j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hPos : 0 < (f x).val.weights i :=
      lt_of_le_of_ne ((f x).val.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm
    exact Finsupp.mem_support_iff.mpr (show 0 < (g x).val.weights (π i) from hSub i hPos).ne'

/-- The continuous affine bonding map `Carrier f → Carrier g` induced by summing barycentric
weights along fibers of `π : Fin m → Fin k` (`StdSimplex.map π`), defined on the entire realized
finite carrier subcomplex. -/
def bond {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support) :
    C(Carrier f, Carrier g) := by
  classical
  have hMaps (w : Carrier f) : w.val.map π ∈ carrierSet g := by
    obtain ⟨x, hx⟩ := w.property
    refine ⟨x, ?_⟩
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg w.val.nonneg]
    exact (Finset.image_mono π hx).trans (hSub x)
  exact ⟨fun w ↦ ⟨w.val.map π, hMaps w⟩,
    ((StdSimplex.continuous_map ℝ π).comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem bond_val {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (w : Carrier f) :
    (bond π hSub w).val = w.val.map π := by
  rfl

@[simp]
theorem bond_weights {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (w : Carrier f) :
    (bond π hSub w).val.weights = w.val.weights.mapDomain π := by
  rw [bond_val, StdSimplex.weights_map]

/-- Exact support image equation for the affine bonding map on the realized carrier subcomplex. -/
theorem bond_support {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (w : Carrier f) :
    (bond π hSub w).val.weights.support = w.val.weights.support.image π := by
  classical
  rw [bond_weights]
  exact Finsupp.support_mapDomain_of_nonneg w.val.nonneg π

private def carrierHomotopyAux {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    (f : C(X, Skeleton m n)) (g : C(X, Skeleton k n))
    (π : Fin m → Fin k) (p : unitInterval × X) :
    StdSimplex ℝ (Fin k) :=
  convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1 (unitInterval.nonneg _)
    (unitInterval.nonneg _) (by simp) ((f p.2).val.map π) (g p.2).val

private theorem carrierHomotopyAux_support_subset {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    (f : C(X, Skeleton m n)) (g : C(X, Skeleton k n))
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (p : unitInterval × X) :
    (carrierHomotopyAux f g π p).weights.support ⊆ (g p.2).val.weights.support := by
  classical
  intro i hi
  by_contra hNotB
  have hNotA : i ∉ ((f p.2).val.map π).weights.support := by
    rw [show ((f p.2).val.map π).weights.support = (f p.2).val.weights.support.image π from
      Finsupp.support_mapDomain_of_nonneg (f p.2).val.nonneg π]
    exact fun h ↦ hNotB (hSub _ h)
  have h1 := Finsupp.notMem_support_iff.mp hNotA
  rw [StdSimplex.weights_map] at h1
  have h2 := Finsupp.notMem_support_iff.mp hNotB
  exact Finsupp.mem_support_iff.mp hi
    (by simp [carrierHomotopyAux, StdSimplex.weights_convexCombPair, h1, h2])

/-- Explicit affine homotopy in `Carrier g` between `(bond π hSub).comp (intoCarrier f)` and
`intoCarrier g`. At every point `x : X`, the entire path stays inside the closed face spanned by
`g x` (`carrierHomotopy_support_subset`). -/
def carrierHomotopy {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support) :
    ((bond π hSub).comp (intoCarrier f)).Homotopy (intoCarrier g) := by
  let a (x : X) := (f x).val.map π
  let b (x : X) := (g x).val
  have hContA : Continuous a :=
    (StdSimplex.continuous_map ℝ π).comp (continuous_subtype_val.comp f.continuous)
  have hContB : Continuous b := continuous_subtype_val.comp g.continuous
  have hContH : Continuous (carrierHomotopyAux f g π) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hA := ((StdSimplex.continuous_weights_apply ℝ i).comp hContA).comp
      (continuous_snd (X := unitInterval) (Y := X))
    have hB := ((StdSimplex.continuous_weights_apply ℝ i).comp hContB).comp
      (continuous_snd (X := unitInterval) (Y := X))
    simp only [Function.comp_apply, carrierHomotopyAux, unitInterval.coe_symm_eq,
      StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hA).add
      ((continuous_subtype_val.comp continuous_fst).mul hB)
  refine
    { toFun := fun p ↦ ⟨carrierHomotopyAux f g π p, ⟨p.2, carrierHomotopyAux_support_subset f g π hSub p⟩⟩
      continuous_toFun := hContH.subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro x
    ext1
    change carrierHomotopyAux f g π (0, x) = a x
    simp [carrierHomotopyAux, a]
  · intro x
    ext1
    change carrierHomotopyAux f g π (1, x) = b x
    simp [carrierHomotopyAux, b]

theorem carrierHomotopy_apply_val {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (t : unitInterval) (x : X) :
    (carrierHomotopy π hSub (t, x)).val =
      convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _)
        (unitInterval.nonneg _) (by simp) ((f x).val.map π) (g x).val := by
  rfl

/-- At every parameter `t ∈ [0, 1]` and point `x : X`, the homotopy `carrierHomotopy π hSub`
stays inside the closed face of `StdSimplex ℝ (Fin k)` spanned by the support of `g x`. -/
theorem carrierHomotopy_support_subset {X : Type u} [TopologicalSpace X] {m k n : ℕ}
    {f : C(X, Skeleton m n)} {g : C(X, Skeleton k n)}
    (π : Fin m → Fin k)
    (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support)
    (t : unitInterval) (x : X) :
    (carrierHomotopy π hSub (t, x)).val.weights.support ⊆ (g x).val.weights.support :=
  carrierHomotopyAux_support_subset f g π hSub (t, x)

end

end BarycentricEpsilonMaps
end HigherToposTheory
