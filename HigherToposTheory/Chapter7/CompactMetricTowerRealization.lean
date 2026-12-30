module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Lattice

/-!
# Compact Metric Inverse-Limit Realization (Metrizable Correction to HTT Remark 7.2.3.3)

Formalization of the compact-metric converse (Freudenthal-style inverse-limit presentation) to
**HTT Remark 7.2.3.3** (April 9, 2017,
[PDF p. 756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756), printed p. 738; Hub `#3319`,
`#3739`).

The literal nonmetrizable converse stated in HTT Remark `7.2.3.3` fails already for `n = 1`
(Mardešić 1960, Theorem 4; Pasynkov 1958). For compact **metric** spaces `X` of covering dimension
`≤ n`, the converse holds via a metrically controlled inverse sequence of finite `≤ n`-dimensional
real polyhedral carriers:

1. **Mesh approximations and finite carriers**:
   - `Skeleton m n`: the `≤ n`-dimensional skeleton of `StdSimplex ℝ (Fin m)` (points with at most
     `n + 1` positive barycentric coordinates).
   - `hasCoveringDimLE_iff_hasMeshApproximations`: on a compact metric space `X`,
     `HasCoveringDimLE X n` holds iff `X` admits continuous maps `f : C(X, Skeleton m n)` whose
     preimages of open vertex stars have arbitrarily small diameter.
   - `carrierSet f` / `Carrier f`: the closed finite face subcomplex of `StdSimplex ℝ (Fin m)`
     actually visited by `f`, with every subface retained.
2. **Neighborhood retraction and metrically controlled bonding**:
   - `retract`: a continuous retraction from an explicit open neighborhood `domain hf` onto a finite
     closed face subcomplex `complex F ⊆ StdSimplex ℝ (Fin m)`, with explicit coordinate error
     bound `retract_error`.
   - `controlled_bond` and `arbitrary_controlled_bond`: given a continuous map `g : C(X, complex F)`
     and tolerances `ε, τ > 0`, constructs a finer carrier `Carrier f` of star mesh `< ε` and a
     continuous bonding map `b : C(Carrier f, complex F)` within `τ` of `g` on all supporting faces.
3. **Coherent inverse-tower realization and `TopCat` limit**:
   - `realize_controlled_tower` and `realize_of_one_step`: any metrically controlled tower of
     complete metric spaces with support-witness relations and shrinking telescoping budgets
     identifies compact metric `X` up to homeomorphism with the literal coherent tuple subspace
     `Threads b`, without assuming surjectivity of the bonding maps.
   - `compact_metric_dimension_presentation` and `threads_universal`: full compact-metric
     presentation (including the empty case) with explicit continuous universal property.
   - `diagram`, `cone`, `isLimit`, and `compact_metric_isLimit`: native `ℕᵒᵖ ⥤ TopCat.{0}`
     inverse-limit cone via `Functor.ofOpSequence` with a `CategoryTheory.Limits.IsLimit` witness
     and `X ≃ₜ c.pt` for any compact metric `X : Type u` with `HasCoveringDimLE X n`.
-/

public section

open CategoryTheory CategoryTheory.Limits Convexity Filter Opposite Set TopologicalSpace Topology
open scoped Topology

universe u v w

namespace HigherToposTheory.CompactMetricTower

/-! ### Section 1: Finite Real Simplex Skeleta, Mesh Approximations, and Carriers -/

section MetricCarrier

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- A finite-dimensional face locus inside Mathlib's actual topological real standard simplex: at
most `n + 1` barycentric coordinates may be nonzero. -/
abbrev Skeleton (m n : ℕ) := { w : StdSimplex ℝ (Fin m) // w.weights.support.card ≤ n + 1 }

/-- The open vertex star of vertex `i` inside `Skeleton m n`. -/
@[expose]
def star {m n : ℕ} (i : Fin m) : Set (Skeleton m n) :=
  { w | 0 < w.val.weights i }

theorem open_star {m n : ℕ} (i : Fin m) : IsOpen (star (n := n) i) :=
  isOpen_lt continuous_const ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val)

private theorem finite_net (δ : ℝ) (hd : 0 < δ) :
    ∃ F : Finset X, ∀ x : X, ∃ p ∈ F, dist x p < δ := by
  classical
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun p : X => Metric.ball p δ)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hd⟩)
  exact ⟨F, fun x => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨i, hi, hx⟩⟩

/-- Normalize finitely many real metric tent functions, aggregating all tents with the same cover
label *before* normalizing. This preserves multiplicity. -/
theorem barycentric_subordinate {m n : ℕ} (V : Fin m → Set X) (ov : ∀ i, IsOpen (V i))
    (cv : ⋃ i, V i = univ) (ord : HasCoverOrderLE V n) :
    ∃ f : C(X, Skeleton m n), ∀ i, f ⁻¹' star i ⊆ V i := by
  classical
  obtain ⟨δ, hd, balls⟩ := lebesgue_number_lemma_of_metric isCompact_univ ov cv.ge
  choose label sub using fun x : X => balls x (mem_univ x)
  obtain ⟨F, net⟩ := finite_net (X := X) δ hd
  let t (p : F) (i : Fin m) (x : X) : ℝ :=
    if label p.val = i then max (δ - dist x p.val) 0 else 0
  have tc (p : F) (i : Fin m) : Continuous (t p i) := by
    dsimp [t]; split <;> fun_prop
  have nn (p : F) (i) (x : X) : 0 ≤ t p i x := by
    dsimp [t]; split <;> simp
  let w (i : Fin m) (x : X) := ∑ p : F, t p i x
  have wc (i) : Continuous (w i) := continuous_finsetSum _ (fun p _ => tc p i)
  have wn (i) (x) : 0 ≤ w i x := Finset.sum_nonneg (fun p _ => nn p i x)
  have wsub (i) {x : X} (pos : 0 < w i x) : x ∈ V i := by
    by_contra out
    have z (p : F) : t p i x = 0 := by
      by_cases hp : label p.val = i
      · have le : δ ≤ dist x p.val := le_of_not_gt (fun lt => out (hp ▸ sub p.val lt))
        simp [t, hp, sub_nonpos.mpr le]
      · simp [t, hp]
    simp [w, z] at pos
  let D (x : X) := ∑ i, w i x
  have dc : Continuous D := continuous_finsetSum _ (fun i _ => wc i)
  have dpos (x : X) : 0 < D x := by
    obtain ⟨p, hp, ep⟩ := net x
    refine Finset.sum_pos' (fun i _ => wn i x) ⟨label p, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun j _ => nn j _ x) ⟨⟨p, hp⟩, Finset.mem_univ _, ?_⟩
    dsimp [t]; simp [sub_pos.mpr ep]
  let f (x : X) : StdSimplex ℝ (Fin m) := {
    weights := Finsupp.equivFunOnFinite.symm (fun i => w i x / D x)
    nonneg i := by simpa using (div_nonneg (wn i x) (dpos x).le)
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change ∑ i, w i x / D x = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (dpos x).ne' }
  have eq (x : X) (i : Fin m) : (f x).weights i = w i x / D x := by simp [f]
  have c : Continuous f := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff.mpr
    (continuous_pi (fun i => by
      have same : (fun x => (f x).weights i) = w i / D := funext (fun x => eq x i)
      change Continuous (fun x => (f x).weights i)
      rw [same]; exact (wc i).div dc (fun x => (dpos x).ne')))
  have subV {x : X} {i : Fin m} (hi : i ∈ (f x).weights.support) : x ∈ V i := by
    apply wsub i
    have ne := Finsupp.mem_support_iff.mp hi
    rw [eq] at ne
    by_contra! le
    exact ne (by simp [le_antisymm le (wn i x)])
  have card (x : X) : (f x).weights.support.card ≤ n + 1 := by
    by_contra! gt
    let e := (Fintype.equivFin ↥(f x).weights.support).symm
    have le : n + 2 ≤ Fintype.card ↥(f x).weights.support := by rw [Fintype.card_coe]; omega
    let g (j : Fin (n + 2)) := (e (j.castLE le)).val
    exact (hasCoverOrderLE_iff_forall_notMem.mp ord) x g
      ((Subtype.val_injective.comp e.injective).comp (Fin.castLE_injective le))
      (fun j => subV (e (j.castLE le)).property)
  refine ⟨⟨fun x => ⟨f x, card x⟩, c.subtype_mk _⟩, ?_⟩
  intro i x hx
  exact subV (Finsupp.mem_support_iff.mpr (show 0 < (f x).weights i from hx).ne')

/-- Uniform small mesh for inverse images of the actual open vertex stars. This is stronger than
merely saying each point-fiber has small diameter. -/
@[expose]
def HasMeshApproximations (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (f : C(X, Skeleton m n)), ∀ i x y,
    x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε

theorem mesh_of_finite_dim {n : ℕ} (h : HasFiniteCoveringDimLE X n) :
    HasMeshApproximations X n := by
  classical
  intro ε hε
  obtain ⟨F, net⟩ := finite_net (X := X) (ε / 2) (half_pos hε)
  let m := Fintype.card F
  let e : Fin m ≃ F := (Fintype.equivFin F).symm
  let U (i : Fin m) := Metric.ball (e i).val (ε / 2)
  have cov : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p, hp, near⟩ := net x
    let j : F := ⟨p, hp⟩
    refine mem_iUnion.mpr ⟨e.symm j, ?_⟩
    simpa [U, j] using near
  obtain ⟨V, vo, vc, vu, ord⟩ := h m U (fun _ => Metric.isOpen_ball) cov
  obtain ⟨f, sub⟩ := barycentric_subordinate V vo vc ord
  refine ⟨m, f, ?_⟩
  intro i x y hx hy
  have hx' := Metric.mem_ball.mp (vu i (sub i hx))
  have hy' := Metric.mem_ball.mp (vu i (sub i hy))
  calc
    dist x y ≤ dist x (e i).val + dist y (e i).val := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx' hy'
    _ = ε := add_halves _

private theorem star_cover {m n : ℕ} (t : Skeleton m n) : ∃ i, t ∈ star i := by
  obtain ⟨i, hi⟩ := t.val.support_weights_nonempty
  exact ⟨i, lt_of_le_of_ne (t.val.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩

omit [CompactSpace X] in
theorem small_fibers {m n : ℕ} {ε : ℝ} {f : C(X, Skeleton m n)}
    (mesh : ∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε) {x y} (eq : f x = f y) :
    dist x y < ε := by
  obtain ⟨i, hi⟩ := star_cover (f x)
  exact mesh i x y hi (show f y ∈ star i from eq ▸ hi)

/-- The converse is the actual same-index arbitrary-cover predicate: pull back positive stars,
choose a covering member via a Lebesgue number, and merge stars with the same label (which preserves
the order bound). -/
theorem dim_of_mesh {n : ℕ} (h : HasMeshApproximations X n) : HasCoveringDimLE X n := by
  classical
  intro α U uo uc
  cases isEmpty_or_nonempty X with
  | inl _ =>
    refine ⟨U, uo, uc, fun _ => Subset.rfl, ?_⟩
    exact hasCoverOrderLE_iff_forall_notMem.mpr (fun x => isEmptyElim x)
  | inr ne =>
    obtain ⟨δ, hd, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ uo uc.ge
    obtain ⟨m, f, mesh⟩ := h δ hd
    let V (i : Fin m) := f ⁻¹' star i
    have cv (x : X) : ∃ i, x ∈ V i := star_cover (f x)
    have chooseLabel (i : Fin m) : ∃ a, V i ⊆ U a := by
      by_cases hn : (V i).Nonempty
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨a, ha⟩ := ball x (mem_univ x)
        exact ⟨a, fun y hy => ha (mesh i y x hy hx)⟩
      · obtain ⟨a, _⟩ := ball ne.some (mem_univ _)
        exact ⟨a, fun y hy => (hn ⟨y, hy⟩).elim⟩
    choose π sub using chooseLabel
    have ord : HasCoverOrderLE V n := by
      apply hasCoverOrderLE_iff_forall_notMem.mpr
      intro x φ inj all
      let S := (f x).val.weights.support
      let g (j : Fin (n + 2)) : S := ⟨φ j, Finsupp.mem_support_iff.mpr
        (show 0 < (f x).val.weights (φ j) from all j).ne'⟩
      have le := Fintype.card_le_of_injective g (fun i j eq => inj (congrArg Subtype.val eq))
      rw [Fintype.card_fin, Fintype.card_coe] at le
      have bd : S.card ≤ n + 1 := (f x).property
      omega
    refine ⟨fun a => ⋃ (i : Fin m) (_ : π i = a), V i,
      fun _ => isOpen_iUnion (fun i => isOpen_iUnion (fun _ => (open_star i).preimage f.continuous)),
      ?_, ?_, hasCoverOrderLE_collapse π ord⟩
    · apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := cv x
      exact mem_iUnion.mpr ⟨π i, mem_iUnion₂.mpr ⟨i, rfl, hi⟩⟩
    · intro a x hx
      obtain ⟨i, rfl, hi⟩ := mem_iUnion₂.mp hx
      exact sub i hi

theorem hasCoveringDimLE_iff_hasMeshApproximations {n : ℕ} :
    HasCoveringDimLE X n ↔ HasMeshApproximations X n :=
  ⟨fun h => mesh_of_finite_dim h.toFinite, dim_of_mesh⟩

/-- The finite subcomplex actually visited by the barycentric map, with every subface retained.
This is *not* merely the image of the map. -/
@[expose]
def carrierSet {m n : ℕ} (f : C(X, Skeleton m n)) : Set (StdSimplex ℝ (Fin m)) :=
  { w | ∃ x : X, w.weights.support ⊆ (f x).val.weights.support }

/-- The subtype of `StdSimplex ℝ (Fin m)` corresponding to `carrierSet f`. -/
abbrev Carrier {m n : ℕ} (f : C(X, Skeleton m n)) := carrierSet f

omit [CompactSpace X] in
theorem carrierSet_isClosed {m n : ℕ} (f : C(X, Skeleton m n)) : IsClosed (carrierSet f) := by
  classical
  let S : Set (Finset (Fin m)) := Set.range (fun x => (f x).val.weights.support)
  let face (I : Finset (Fin m)) : Set (StdSimplex ℝ (Fin m)) :=
    ⋂ i : { i // i ∉ I }, { w | w.weights i.val = 0 }
  have cface (I : Finset (Fin m)) : IsClosed (face I) :=
    isClosed_iInter (fun i => isClosed_eq (StdSimplex.continuous_weights_apply ℝ i.val) continuous_const)
  have mem (I) (w : StdSimplex ℝ (Fin m)) : w ∈ face I ↔ w.weights.support ⊆ I := by
    constructor
    · intro h i hi
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hi) (mem_iInter.mp h ⟨i, hn⟩)
    · intro sub
      apply mem_iInter.mpr
      intro i
      exact Finsupp.notMem_support_iff.mp (fun hi => i.property (sub hi))
  have eq : carrierSet f = ⋃ i : S, face i.val := by
    ext w
    constructor
    · rintro ⟨x, sub⟩
      exact mem_iUnion.mpr ⟨⟨_, ⟨x, rfl⟩⟩, (mem _ w).mpr sub⟩
    · intro hw
      obtain ⟨⟨_, ⟨x, rfl⟩⟩, hx⟩ := mem_iUnion.mp hw
      exact ⟨x, (mem _ w).mp hx⟩
  exact eq ▸ isClosed_iUnion_of_finite (fun i => cface i.val)

omit [CompactSpace X] in
theorem carrier_dim_bound {m n : ℕ} {f : C(X, Skeleton m n)} (w : Carrier f) :
    w.val.weights.support.card ≤ n + 1 := by
  obtain ⟨x, sub⟩ := w.property
  exact (Finset.card_le_card sub).trans (f x).property

/-- The canonical continuous map from `X` into its finite carrier `Carrier f`. -/
@[expose]
noncomputable def intoCarrier {m n : ℕ} (f : C(X, Skeleton m n)) : C(X, Carrier f) :=
  ⟨fun x => ⟨(f x).val, ⟨x, Finset.Subset.refl _⟩⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩

end MetricCarrier

/-! ### Section 2: Neighborhood Retraction onto Finite Face Subcomplexes -/

section Retraction

variable {m : ℕ}

/-- The standard real `(m - 1)`-simplex `StdSimplex ℝ (Fin m)`. -/
abbrev Delta (m : ℕ) := StdSimplex ℝ (Fin m)

/-- Finite families of vertex subsets in `Fin m`. -/
abbrev Families (m : ℕ) := Finset (Finset (Fin m))

/-- The closed geometric subcomplex of `Delta m` generated by a finite family of faces `F`. -/
@[expose]
def complex (F : Families m) : Set (Delta m) :=
  { w | ∃ I ∈ F, w.weights.support ⊆ I }

/-- Total barycentric weight of `w` outside the vertex set `I`. -/
@[expose]
noncomputable def outside (I : Finset (Fin m)) (w : Delta m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), w.weights i

private theorem cOutside (I : Finset (Fin m)) : Continuous (outside I) :=
  continuous_finsetSum _ (fun i _ => StdSimplex.continuous_weights_apply ℝ i)

theorem outside_nonneg (I : Finset (Fin m)) (w : Delta m) : 0 ≤ outside I w :=
  Finset.sum_nonneg (fun i _ => w.weights_nonneg i)

theorem weight_le_outside {I : Finset (Fin m)} {i} (hi : i ∉ I) (w : Delta m) :
    w.weights i ≤ outside I w :=
  Finset.single_le_sum (fun j _ => w.weights_nonneg j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Minimum total weight outside some face of `F`. -/
@[expose]
noncomputable def defect {F : Families m} (hf : F.Nonempty) (w : Delta m) : ℝ :=
  F.inf' hf (fun I => outside I w)

private theorem cDefect {F : Families m} (hf : F.Nonempty) : Continuous (defect hf) :=
  Continuous.finset_inf'_apply hf (fun I _ => cOutside I)

theorem defect_nonneg {F : Families m} (hf : F.Nonempty) (w : Delta m) : 0 ≤ defect hf w :=
  Finset.le_inf' hf _ (fun I _ => outside_nonneg I w)

theorem defect_zero {F : Families m} (hf : F.Nonempty) {w : Delta m} (hw : w ∈ complex F) :
    defect hf w = 0 := by
  classical
  obtain ⟨I, hi, sub⟩ := hw
  apply le_antisymm _ (defect_nonneg hf w)
  apply (Finset.inf'_le (fun J => outside J w) hi).trans
  apply Finset.sum_nonpos
  intro i mem
  exact le_of_eq (Finsupp.notMem_support_iff.mp (fun h => (Finset.mem_filter.mp mem).2 (sub h)))

/-- Coordinatewise clipped barycentric weights obtained by subtracting `defect hf w`. -/
@[expose]
noncomputable def clipped {F : Families m} (hf : F.Nonempty) (w : Delta m) (i : Fin m) : ℝ :=
  max (w.weights i - defect hf w) 0

/-- Total clipped barycentric mass. -/
@[expose]
noncomputable def mass {F : Families m} (hf : F.Nonempty) (w : Delta m) : ℝ :=
  ∑ i, clipped hf w i

private theorem cClip {F : Families m} (hf : F.Nonempty) (i : Fin m) :
    Continuous (fun w => clipped hf w i) :=
  ((StdSimplex.continuous_weights_apply ℝ i).sub (cDefect hf)).max continuous_const

private theorem cMass {F : Families m} (hf : F.Nonempty) : Continuous (mass hf) :=
  continuous_finsetSum _ (fun i _ => cClip hf i)

/-- The open neighborhood of `complex F` in `Delta m` where clipped mass stays positive. -/
@[expose]
def domain {F : Families m} (hf : F.Nonempty) : Set (Delta m) := { w | 0 < mass hf w }

theorem open_domain {F : Families m} (hf : F.Nonempty) : IsOpen (domain hf) :=
  isOpen_lt continuous_const (cMass hf)

theorem mass_eq_one {F : Families m} (hf : F.Nonempty) {w : Delta m} (hw : w ∈ complex F) :
    mass hf w = 1 := by
  simp [mass, clipped, defect_zero hf hw, w.weights_nonneg]

theorem subset_domain {F : Families m} (hf : F.Nonempty) : complex F ⊆ domain hf :=
  fun _ hw => show 0 < mass hf _ by rw [mass_eq_one hf hw]; exact zero_lt_one

private noncomputable def normalized {F : Families m} (hf : F.Nonempty) (w : domain hf) :
    Delta m where
  weights := Finsupp.equivFunOnFinite.symm (fun i => clipped hf w.val i / mass hf w.val)
  nonneg i := by
    change 0 ≤ clipped hf w.val i / mass hf w.val
    exact div_nonneg (le_max_right _ _) w.property.le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i, clipped hf w.val i / mass hf w.val = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ w.property.ne'

private theorem norm_coord {F : Families m} (hf : F.Nonempty) (w : domain hf) (i) :
    (normalized hf w).weights i = clipped hf w.val i / mass hf w.val := by
  simp [normalized]

private theorem cNorm {F : Families m} (hf : F.Nonempty) : Continuous (normalized hf) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff.mpr
  refine continuous_pi (fun i => ?_)
  change Continuous (fun (w : domain hf) => (normalized hf w).weights i)
  simp only [norm_coord]
  exact ((cClip hf i).comp continuous_subtype_val).div ((cMass hf).comp continuous_subtype_val)
    (fun w => w.property.ne')

private theorem norm_mem {F : Families m} (hf : F.Nonempty) (w : domain hf) :
    normalized hf w ∈ complex F := by
  obtain ⟨I, hi, eq⟩ := Finset.exists_mem_eq_inf' hf (fun J => outside J w.val)
  have eq' : defect hf w.val = outside I w.val := eq
  refine ⟨I, hi, ?_⟩
  intro i mem
  by_contra notI
  have zero : clipped hf w.val i = 0 := by
    simp [clipped, eq', sub_nonpos.mpr (weight_le_outside notI _)]
  exact Finsupp.mem_support_iff.mp mem (by simp [norm_coord, zero])

/-- Continuous neighborhood retraction from `domain hf` onto `complex F`. -/
noncomputable def retract {F : Families m} (hf : F.Nonempty) : C(domain hf, complex F) :=
  ⟨fun w => ⟨normalized hf w, norm_mem hf w⟩, (cNorm hf).subtype_mk _⟩

theorem retract_coord {F : Families m} (hf : F.Nonempty) (w : domain hf) (i) :
    (retract hf w).val.weights i = clipped hf w.val i / mass hf w.val :=
  norm_coord hf w i

theorem retract_fixes {F : Families m} (hf : F.Nonempty) (w : complex F) :
    retract hf ⟨w.val, subset_domain hf w.property⟩ = w := by
  apply Subtype.ext
  apply StdSimplex.ext
  ext i
  rw [retract_coord]
  simp [clipped, defect_zero hf w.property, mass_eq_one hf w.property, w.val.weights_nonneg]

private theorem clipped_le {F : Families m} (hf : F.Nonempty) (w : Delta m) (i) :
    clipped hf w i ≤ w.weights i :=
  max_le (sub_le_self _ (defect_nonneg hf w)) (w.weights_nonneg i)

private theorem loss_coord_le {F : Families m} (hf : F.Nonempty) (w : Delta m) (i) :
    w.weights i - clipped hf w i ≤ defect hf w := by
  have e : w.weights i - defect hf w ≤ clipped hf w i := le_max_left _ _
  linarith

theorem mass_le_one {F : Families m} (hf : F.Nonempty) (w : Delta m) : mass hf w ≤ 1 :=
  (Finset.sum_le_sum (fun i _ => clipped_le hf w i)).trans w.total_of_fintype.le

theorem loss_le {F : Families m} (hf : F.Nonempty) (w : Delta m) :
    1 - mass hf w ≤ (m : ℝ) * defect hf w := by
  calc
    1 - mass hf w = ∑ i, (w.weights i - clipped hf w i) := by
      rw [Finset.sum_sub_distrib, w.total_of_fintype]; rfl
    _ ≤ ∑ _ : Fin m, defect hf w := Finset.sum_le_sum (fun i _ => loss_coord_le hf w i)
    _ = _ := by simp

theorem defect_le_mesh {F : Families m} (hf : F.Nonempty) (w : Delta m) {z : Delta m}
    (hz : z ∈ complex F) {η : ℝ} (hn : 0 ≤ η) (near : ∀ i, |w.weights i - z.weights i| ≤ η) :
    defect hf w ≤ (m : ℝ) * η := by
  classical
  obtain ⟨I, hi, sub⟩ := hz
  apply (Finset.inf'_le (fun J => outside J w) hi).trans
  let T := Finset.univ.filter (fun i => i ∉ I)
  have single (i) (hit : i ∈ T) : w.weights i ≤ η := by
    have ni : i ∉ I := (Finset.mem_filter.mp hit).2
    have z0 := Finsupp.notMem_support_iff.mp (fun h => ni (sub h))
    simpa [z0, abs_of_nonneg (w.weights_nonneg i)] using near i
  have ct : (T.card : ℝ) ≤ m := by
    exact_mod_cast (show T.card ≤ m by simpa using Finset.card_le_univ T)
  calc
    outside I w ≤ ∑ _i ∈ T, η := Finset.sum_le_sum single
    _ = (T.card : ℝ) * η := by simp
    _ ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right ct hn

theorem near_in_domain {F : Families m} (hf : F.Nonempty) (w : Delta m) {z : Delta m}
    (hz : z ∈ complex F) {η : ℝ} (hn : 0 ≤ η) (near : ∀ i, |w.weights i - z.weights i| ≤ η)
    (safe : (m : ℝ) * ((m : ℝ) * η) < 1) : w ∈ domain hf := by
  have le := (loss_le hf w).trans (mul_le_mul_of_nonneg_left (defect_le_mesh hf w hz hn near)
    (Nat.cast_nonneg m))
  change 0 < mass hf w
  linarith

theorem retract_error {F : Families m} (hf : F.Nonempty) (w : domain hf) (i) :
    |(retract hf w).val.weights i - w.val.weights i| ≤ ((m : ℝ) + 1) * defect hf w.val := by
  let r := (retract hf w).val.weights i
  have hr : 0 ≤ r := (retract hf w).val.weights_nonneg i
  have hr1 : r ≤ 1 := (retract hf w).val.weights_apply_le_one i
  have hrw : r * mass hf w.val = clipped hf w.val i := by
    dsimp [r]; rw [retract_coord, div_mul_cancel₀ _ w.property.ne']
  have lo := loss_coord_le hf w.val i
  have up := loss_le hf w.val
  have non := defect_nonneg hf w.val
  have mt := mass_le_one hf w.val
  have diff_le : r - clipped hf w.val i ≤ 1 - mass hf w.val := by
    rw [← hrw]; nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr mt)]
  have clip_le_r : clipped hf w.val i ≤ r := by
    rw [← hrw]; nlinarith [mul_nonneg hr (sub_nonneg.mpr mt)]
  have ci := clipped_le hf w.val i
  change |r - w.val.weights i| ≤ _
  apply abs_sub_le_iff.mpr
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) non]

end Retraction

/-! ### Section 3: Metrically Controlled Bonding Maps on Finite Carriers -/

section Bonding

variable {X : Type u} [MetricSpace X] [CompactSpace X] {m k n : ℕ}

theorem barycoord (w : Delta m) (a : Fin m → Delta k) (j : Fin k) :
    (w.iConvexComb a).weights j = ∑ i, w.weights i * (a i).weights j := by
  classical
  have hwt : (w.iConvexComb a).weights = w.weights.sum (fun i r => r • (a i).weights) := by
    simp [iConvexComb, Finsupp.sum_mapDomain_index, add_smul]
  rw [hwt, Finsupp.sum_fintype _ _ (by simp)]
  simp [Finset.sum_apply]

theorem map_cont (a : Fin m → Delta k) :
    Continuous (fun w : Delta m => w.iConvexComb a) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous (fun w : Delta m => (w.iConvexComb a).weights j)
  simp_rw [barycoord]
  exact continuous_finsetSum _ (fun i _ => (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const)

theorem average_le (w : Delta m) (a : Fin m → Delta k) (z : Delta k) {η : ℝ}
    (cl : ∀ i ∈ w.weights.support, ∀ j, |(a i).weights j - z.weights j| ≤ η) (j : Fin k) :
    |(w.iConvexComb a).weights j - z.weights j| ≤ η := by
  rw [barycoord]
  have norm : ∑ i, w.weights i * z.weights j = z.weights j := by
    rw [← Finset.sum_mul, w.total_of_fintype, one_mul]
  rw [← norm, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ i, w.weights i * ((a i).weights j - z.weights j)| ≤
        ∑ i, |w.weights i * ((a i).weights j - z.weights j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w.weights i * η := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (w.weights_nonneg i)]
      by_cases hi : i ∈ w.weights.support
      · exact mul_le_mul_of_nonneg_left (cl i hi j) (w.weights_nonneg i)
      · simp [Finsupp.notMem_support_iff.mp hi]
    _ = η := by rw [← Finset.sum_mul, w.total_of_fintype, one_mul]

theorem uniform_coordinates {F : Families k} (g : C(X, complex F)) {η : ℝ} (hp : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      ∀ j, |(g x).val.weights j - (g y).val.weights j| < η := by
  let v : X → Fin k → ℝ := fun x j => (g x).val.weights j
  have vc : Continuous v := continuous_pi (fun j =>
    (StdSimplex.continuous_weights_apply ℝ j).comp (continuous_subtype_val.comp g.continuous))
  let U (p : X) := v ⁻¹' Metric.ball (v p) (η / 2)
  obtain ⟨δ, hd, balls⟩ := lebesgue_number_lemma_of_metric isCompact_univ (c := U)
    (fun p => Metric.isOpen_ball.preimage vc)
    (fun x _ => mem_iUnion.mpr ⟨x,
      (show v x ∈ Metric.ball (v x) (η / 2) from Metric.mem_ball_self (half_pos hp))⟩)
  refine ⟨δ, hd, ?_⟩
  intro x y xy j
  obtain ⟨p, sub⟩ := balls x (mem_univ x)
  have xp : dist (v x) (v p) < η / 2 := sub (Metric.mem_ball_self hd)
  have yp : dist (v y) (v p) < η / 2 := sub (by simpa [Metric.mem_ball, dist_comm] using xy)
  change |v x j - v y j| < η
  rw [← Real.dist_eq]
  apply (dist_le_pi_dist (v x) (v y) j).trans_lt
  linarith [dist_triangle_right (v x) (v y) (v p)]

/-- Genuine metric bonding to an *old* finite union of faces. Error control holds for every point
of every fine face, relative to ANY covering witness `x`. -/
theorem controlled_bond [Nonempty X] {F : Families k} (hf : F.Nonempty)
    (h : HasMeshApproximations X n) (g : C(X, complex F)) {ε η : ℝ} (he : 0 < ε)
    (hη : 0 < η) (safe : (k : ℝ) * ((k : ℝ) * η) < 1) :
    ∃ (m : ℕ) (f : C(X, Skeleton m n)) (b : C(Carrier f, complex F)),
      (∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε) ∧
      ∀ w : Carrier f, ∀ x : X, w.val.weights.support ⊆ (f x).val.weights.support →
        ∀ j, |(b w).val.weights j - (g x).val.weights j| ≤ (((k : ℝ) + 1) * k + 1) * η := by
  classical
  obtain ⟨δ, hd, osc⟩ := uniform_coordinates g hη
  obtain ⟨m, f, mesh⟩ := h (min δ ε) (lt_min hd he)
  let sample (i : Fin m) : X :=
    if ne : (f ⁻¹' star i).Nonempty then ne.choose else Classical.arbitrary X
  have sm (i : Fin m) (ne : (f ⁻¹' star i).Nonempty) : sample i ∈ f ⁻¹' star i := by
    simpa [sample, ne] using ne.choose_spec
  let a (i : Fin m) := (g (sample i)).val
  let v (w : Carrier f) := w.val.iConvexComb a
  have cont : Continuous v := (map_cont a).comp continuous_subtype_val
  have near (w : Carrier f) (x : X) (sub : w.val.weights.support ⊆ (f x).val.weights.support) :
      ∀ j, |(v w).weights j - (g x).val.weights j| ≤ η := by
    apply average_le
    intro i hi j
    have pos : x ∈ f ⁻¹' star i :=
      lt_of_le_of_ne ((f x).val.weights_nonneg i) (Finsupp.mem_support_iff.mp (sub hi)).symm
    exact (osc (sample i) x ((mesh i _ _ (sm i ⟨x, pos⟩) pos).trans_le (min_le_left _ _)) j).le
  have inside (w : Carrier f) : v w ∈ domain hf := by
    obtain ⟨x, hx⟩ := w.property
    exact near_in_domain hf (v w) (g x).property hη.le (near w x hx) safe
  let lift : C(Carrier f, domain hf) := ⟨fun w => ⟨v w, inside w⟩, cont.subtype_mk _⟩
  let b := (retract hf).comp lift
  refine ⟨m, f, b, fun i x y hi hj => (mesh i x y hi hj).trans_le (min_le_right _ _), ?_⟩
  intro w x sub j
  have raw := near w x sub
  have d := defect_le_mesh hf (v w) (g x).property hη.le raw
  have err : |(b w).val.weights j - (v w).weights j| ≤
      ((k : ℝ) + 1) * defect hf (v w) := retract_error hf (lift w) j
  calc
    _ ≤ |(b w).val.weights j - (v w).weights j| + |(v w).weights j - (g x).val.weights j| :=
      abs_sub_le _ _ _
    _ ≤ ((k : ℝ) + 1) * ((k : ℝ) * η) + η :=
      add_le_add (err.trans (mul_le_mul_of_nonneg_left d (by positivity))) (raw j)
    _ = _ := by ring

/-- Arbitrary-tolerance bonding onto a finite face subcomplex from `HasMeshApproximations`. -/
theorem arbitrary_controlled_bond [Nonempty X] {F : Families k} (hf : F.Nonempty)
    (h : HasMeshApproximations X n) (g : C(X, complex F)) {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) :
    ∃ (m : ℕ) (f : C(X, Skeleton m n)) (b : C(Carrier f, complex F)),
      (∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < ε) ∧
      ∀ w : Carrier f, ∀ x : X, w.val.weights.support ⊆ (f x).val.weights.support →
        ∀ j, |(b w).val.weights j - (g x).val.weights j| < τ := by
  let A := ((k : ℝ) + 1) * k + 1
  let B := (k : ℝ) * k + 1
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  let η := min (τ / A) (1 / B) / 2
  have hp : 0 < min (τ / A) (1 / B) := lt_min (div_pos ht ha) (div_pos zero_lt_one hb)
  have hη : 0 < η := half_pos hp
  have hla : η < τ / A := (half_lt_self hp).trans_le (min_le_left _ _)
  have hlb : η < 1 / B := (half_lt_self hp).trans_le (min_le_right _ _)
  have sa := (lt_div_iff₀ hb).mp hlb
  have safe : (k : ℝ) * ((k : ℝ) * η) < 1 := by dsimp [B] at sa; nlinarith
  obtain ⟨m, f, b, mesh, cl⟩ := controlled_bond hf h g he hη safe
  refine ⟨m, f, b, mesh, fun w x sub j => (cl w x sub j).trans_lt ?_⟩
  simpa [A, mul_comm η] using (lt_div_iff₀ ha).mp hla

end Bonding

/-! ### Section 4: Finite Carrier Stages and Multi-Projection Refinement -/

/-- A single finite real polyhedral stage: a barycentric map `f : C(X, Skeleton m n)`. -/
structure Stage (X : Type u) [MetricSpace X] (n : ℕ) where
  m : ℕ
  f : C(X, Skeleton m n)

namespace Stage

variable {X : Type u} [MetricSpace X] {n : ℕ} (s : Stage X n)

/-- Coordinate embedding of `Carrier s.f` into `Fin s.m → ℝ` equipped with the sup metric. -/
@[expose]
def coor (w : Carrier s.f) : Fin s.m → ℝ := w.val.weights

theorem closedEmb : Topology.IsClosedEmbedding s.coor :=
  (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin s.m)).comp
    (Topology.IsClosedEmbedding.subtypeVal (carrierSet_isClosed s.f))

/-- The realized compact metric carrier of stage `s` as a closed subtype of `Fin s.m → ℝ`. -/
abbrev Space := range s.coor

/-- Homeomorphism identifying `Carrier s.f` with the realized metric carrier `s.Space`. -/
noncomputable def equivSpace : Carrier s.f ≃ₜ s.Space := s.closedEmb.toIsEmbedding.toHomeomorph

instance : CompactSpace s.Space := isCompact_iff_compactSpace.mp <|
  IsCompact.of_isClosed_subset (s := Set.Icc (0 : Fin s.m → ℝ) 1) isCompact_Icc
    s.closedEmb.isClosed_range
    (by rintro _ ⟨w, rfl⟩; exact ⟨fun i => w.val.weights_nonneg i, fun i => w.val.weights_apply_le_one i⟩)

instance : CompleteSpace s.Space := @IsClosed.completeSpace_coe _ _ _ _ s.closedEmb.isClosed_range

/-- The observation map `X → s.Space`. -/
noncomputable def obs : C(X, s.Space) :=
  (⟨s.equivSpace, s.equivSpace.continuous⟩ : C(Carrier s.f, s.Space)).comp (intoCarrier s.f)

/-- Support-witness relation between points of `X` and points of `s.Space`. -/
@[expose]
def Witness (x : X) (v : s.Space) : Prop :=
  ∀ j, v.val j ≠ 0 → (s.f x).val.weights j ≠ 0

theorem witnesses_self (x : X) : s.Witness x (s.obs x) := fun _ h => h

theorem witnesses_cover (w : s.Space) : ∃ x, s.Witness x w := by
  obtain ⟨v, hv⟩ := w.property
  obtain ⟨x, hx⟩ := v.property
  exact ⟨x, fun j hj => Finsupp.mem_support_iff.mp (hx (Finsupp.mem_support_iff.mpr (by
    change s.coor v j ≠ 0; rwa [hv])))⟩

/-- The finite family of faces realized by stage `s`. -/
@[expose]
noncomputable def faces : Families s.m := by
  classical exact Finset.univ.filter (fun I => ∃ x : X, (s.f x).val.weights.support = I)

theorem faces_nonempty [Nonempty X] : s.faces.Nonempty := by
  classical
  let x := Classical.arbitrary X
  exact ⟨(s.f x).val.weights.support, by simp [faces]⟩

theorem face_eq : carrierSet s.f = complex s.faces := by
  classical
  ext w
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, by simp [faces], hx⟩
  · rintro ⟨I, hi, sub⟩
    have hm : ∃ x, (s.f x).val.weights.support = I := by simpa [faces] using hi
    obtain ⟨x, rfl⟩ := hm
    exact ⟨x, sub⟩

theorem face_mem (w : Delta s.m) : w ∈ carrierSet s.f ↔ w ∈ complex s.faces :=
  Set.ext_iff.mp s.face_eq w

/-- Canonical homeomorphism between `Carrier s.f` and `complex s.faces`. -/
noncomputable def eFace : Carrier s.f ≃ₜ complex s.faces where
  toFun w := ⟨w.val, (s.face_mem w.val).mp w.property⟩
  invFun w := ⟨w.val, (s.face_mem w.val).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem common_vertex {x y : X}
    (dis : ∀ j, (s.f x).val.weights j ≠ 0 → (s.f y).val.weights j = 0) :
    1 ≤ (s.m : ℝ) * dist (s.obs x) (s.obs y) := by
  have le (i : Fin s.m) : (s.f x).val.weights i ≤ dist (s.obs x) (s.obs y) := by
    by_cases ne : (s.f x).val.weights i ≠ 0
    · have d := dist_le_pi_dist (s.obs x).val (s.obs y).val i
      change dist ((s.f x).val.weights i) ((s.f y).val.weights i) ≤ dist (s.obs x) (s.obs y) at d
      simpa [Real.dist_eq, dis i ne, abs_of_nonneg ((s.f x).val.weights_nonneg i)] using d
    · simp [not_ne_iff.mp ne, dist_nonneg]
  calc
    1 = ∑ i, (s.f x).val.weights i := (s.f x).val.total_of_fintype.symm
    _ ≤ ∑ _i : Fin s.m, dist (s.obs x) (s.obs y) := Finset.sum_le_sum (fun i _ => le i)
    _ = _ := by simp

/-- Initial separation budget radius `1 / (4 * (s.m + 1))` for stage `s`. -/
@[expose]
noncomputable def radius : ℝ := 1 / (4 * ((s.m : ℝ) + 1))

theorem radius_pos : 0 < s.radius := by dsimp [radius]; positivity

theorem separates {x y : X} {ε : ℝ}
    (mesh : ∀ i x y, x ∈ s.f ⁻¹' star i → y ∈ s.f ⁻¹' star i → dist x y < ε)
    (xy : ε ≤ dist x y) :
    s.radius + s.radius < dist (s.obs x) (s.obs y) := by
  have d := s.common_vertex (x := x) (y := y) (fun i hx => by
    by_contra hy
    exact (not_lt_of_ge xy) (mesh i x y
      (lt_of_le_of_ne ((s.f x).val.weights_nonneg i) hx.symm)
      (lt_of_le_of_ne ((s.f y).val.weights_nonneg i) (Ne.symm hy))))
  have r : s.radius * (4 * ((s.m : ℝ) + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  by_contra! h
  have e := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s.m)
  nlinarith [s.radius_pos]

end Stage

section StageRefinement

variable {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem modulus {A B : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace B]
    (v : C(A, B)) {η : ℝ} (hp : 0 < η) :
    ∃ δ > 0, ∀ x y, dist x y < δ → dist (v x) (v y) < η := by
  let U (p : A) := v ⁻¹' Metric.ball (v p) (η / 2)
  obtain ⟨δ, hd, balls⟩ := lebesgue_number_lemma_of_metric isCompact_univ (c := U)
    (fun _ => Metric.isOpen_ball.preimage v.continuous) (fun x _ =>
      mem_iUnion.mpr ⟨x, (show v x ∈ Metric.ball (v x) (η / 2) from Metric.mem_ball_self (half_pos hp))⟩)
  refine ⟨δ, hd, fun x y xy => ?_⟩
  obtain ⟨p, sub⟩ := balls x (mem_univ x)
  have xp : dist (v x) (v p) < η / 2 := sub (Metric.mem_ball_self hd)
  have yp : dist (v y) (v p) < η / 2 := sub (by simpa [Metric.mem_ball, dist_comm] using xy)
  linarith [dist_triangle_right (v x) (v y) (v p)]

/-- Simultaneously control all finitely many older projections of this bond. The witness applies
to every point of the realized fine carrier. -/
theorem refine [Nonempty X] {J : ℕ} (h : HasMeshApproximations X n) (s : Stage X n)
    (Q : Fin (J + 1) → Type*) [∀ i, MetricSpace (Q i)] (t : ∀ i, C(s.Space, Q i))
    (budget : Fin (J + 1) → ℝ) (pos : ∀ i, 0 < budget i) {ε : ℝ} (he : 0 < ε) :
    ∃ (s' : Stage X n) (b : C(s'.Space, s.Space)),
      (∀ i x y, x ∈ s'.f ⁻¹' star i → y ∈ s'.f ⁻¹' star i → dist x y < ε) ∧
      ∀ i x w, s'.Witness x w → dist (t i (b w)) (t i (s.obs x)) < budget i := by
  classical
  choose d dp osc using fun i => modulus (t i) (pos i)
  let τ := Finset.univ.inf' Finset.univ_nonempty d
  have hp : 0 < τ := (Finset.lt_inf'_iff _).mpr (fun i _ => dp i)
  let g : C(X, complex s.faces) :=
    (⟨s.eFace, s.eFace.continuous⟩ : C(Carrier s.f, complex s.faces)).comp (intoCarrier s.f)
  obtain ⟨m, f, bm, mesh, near⟩ := arbitrary_controlled_bond s.faces_nonempty h g he hp
  let u : Stage X n := ⟨m, f⟩
  let b (w : u.Space) := s.equivSpace (s.eFace.symm (bm (u.equivSpace.symm w)))
  have bc : Continuous b := s.equivSpace.continuous.comp (s.eFace.symm.continuous.comp
    (bm.continuous.comp u.equivSpace.symm.continuous))
  refine ⟨u, ⟨b, bc⟩, mesh, ?_⟩
  intro i x w wi
  apply osc i
  refine lt_of_lt_of_le ?_ (Finset.inf'_le d (Finset.mem_univ i))
  change dist (b w).val (s.obs x).val < τ
  apply (dist_pi_lt_iff hp).mpr
  intro j
  have ww : u.coor (u.equivSpace.symm w) = w.val :=
    congrArg Subtype.val (u.equivSpace.apply_symm_apply w)
  have fo : (u.equivSpace.symm w).val.weights.support ⊆ (f x).val.weights.support := by
    intro j hj
    apply Finsupp.mem_support_iff.mpr
    apply wi j
    rw [← ww]
    exact Finsupp.mem_support_iff.mp hj
  rw [Real.dist_eq]
  exact near _ x fo j

end StageRefinement

/-! ### Section 5: Coherent Inverse-Tower Realization -/

section Tower

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable {P : ℕ → Type v} [∀ i, MetricSpace (P i)]

/-- The actual inverse limit of the given adjacent bonding maps, with its subspace topology, not
merely a space of approximate threads. -/
abbrev Threads (b : ∀ i, C(P (i + 1), P i)) :=
  { z : (i : ℕ) → P i // ∀ i, b i (z (i + 1)) = z i }

/-- A finite initial segment of an inverse tower is composed by going back from the right. The
additionally supplied left-factor identity can equivalently be proved by induction in any genuine
tower. Values of `t` below the diagonal are immaterial. `W` is the support-witness relation of the
mesh carrier. -/
theorem realize_controlled_tower [∀ i, CompleteSpace (P i)]
    (b : ∀ i, C(P (i + 1), P i)) (t : ∀ i j, C(P j, P i)) (f : ∀ i, C(X, P i))
    (idp : ∀ i (w : P i), t i i w = w)
    (right : ∀ i j, i ≤ j → ∀ w, t i (j + 1) w = t i j (b j w))
    (left : ∀ i j, i < j → ∀ w, b i (t (i + 1) j w) = t i j w)
    (W : ∀ i, X → P i → Prop) (self : ∀ i x, W i x (f i x))
    (cover : ∀ i w, ∃ x, W i x w)
    (control : ∀ i, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ j, ∀ x w, W l x w →
      dist (t i l w) (t i j (f j x)) < η)
    (r : ℕ → ℝ) (anchored : ∀ i j, i ≤ j → ∀ x, dist (t i j (f j x)) (f i x) ≤ r i)
    (separate : ∀ x y : X, x ≠ y → ∃ i, r i + r i < dist (f i x) (f i y)) :
    ∃ e : X ≃ₜ Threads b, ∀ i x, Tendsto (fun j => t i j (f j x)) atTop (𝓝 ((e x).val i)) := by
  classical
  let a (i j : ℕ) := (t i j).comp (f j)
  have cauchy (i : ℕ) (x : X) : CauchySeq (fun j => a i j x) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨N, c⟩ := control i ε he
    exact ⟨N, fun j hj => c N le_rfl j hj x _ (self j x)⟩
  choose q qq using fun i x => cauchySeq_tendsto_of_complete (cauchy i x)
  have uniform (i : ℕ) (η : ℝ) (hp : 0 < η) : ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      dist (q i x) (a i j x) < η := by
    obtain ⟨N, c⟩ := control i (η / 2) (half_pos hp)
    refine ⟨N, fun j hj x => lt_of_le_of_lt ?_ (half_lt_self hp)⟩
    apply le_of_tendsto ((qq i x).dist (tendsto_const_nhds (x := a i j x)))
    exact (eventually_ge_atTop j).mono (fun l hl => (c j hj l hl x _ (self l x)).le)
  have cq (i : ℕ) : Continuous (q i) := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    have hp : 0 < ε / 3 := by linarith
    obtain ⟨N, u⟩ := uniform i _ hp
    obtain ⟨δ, hd, c⟩ := Metric.continuous_iff.mp (a i N).continuous x _ hp
    refine ⟨δ, hd, fun y hy => ?_⟩
    have xq := u N le_rfl x
    have yq := u N le_rfl y
    have close := c y hy
    have tri := dist_triangle4 (q i y) (a i N y) (a i N x) (q i x)
    rw [dist_comm (a i N x) (q i x)] at tri
    linarith
  have coherence (x : X) (i : ℕ) : b i (q (i + 1) x) = q i x := by
    have lim := (b i).continuous.continuousAt.tendsto.comp (qq (i + 1) x)
    apply tendsto_nhds_unique _ (qq i x)
    apply lim.congr'
    exact (eventually_ge_atTop (i + 1)).mono (fun j hj => left i j hj _)
  let v (x : X) : Threads b := ⟨fun i => q i x, coherence x⟩
  have vc : Continuous v := (continuous_pi cq).subtype_mk _
  have anchor (i : ℕ) (x : X) : dist (q i x) (f i x) ≤ r i := by
    apply le_of_tendsto ((qq i x).dist (tendsto_const_nhds (x := f i x)))
    exact (eventually_ge_atTop i).mono (fun j hj => anchored i j hj x)
  have inj : Function.Injective v := by
    intro x y eq
    by_contra ne
    obtain ⟨i, away⟩ := separate x y ne
    have same : q i x = q i y := congrArg (fun w : Threads b => w.val i) eq
    have tri := dist_triangle_left (f i x) (f i y) (q i x)
    have h₁ := anchor i x
    have h₂ := anchor i y
    rw [same] at tri h₁
    linarith
  have sur : Function.Surjective v := by
    intro z
    choose y why using fun j => cover j (z.val j)
    have project (i j : ℕ) (le : i ≤ j) : t i j (z.val j) = z.val i := by
      induction j, le using Nat.le_induction with
      | base => exact idp i _
      | succ j le ih => rw [right i j le, z.property j, ih]
    have lim (i : ℕ) : Tendsto (fun j => q i (y j)) atTop (𝓝 (z.val i)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε he
      obtain ⟨N, u⟩ := uniform i (ε / 2) (half_pos he)
      obtain ⟨M, c⟩ := control i (ε / 2) (half_pos he)
      refine ⟨max i (max N M), fun j hj => ?_⟩
      have ij : i ≤ j := (le_max_left _ _).trans hj
      have nj : N ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
      have mj : M ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
      have qclose := u j nj (y j)
      have bclose := c j mj j le_rfl (y j) (z.val j) (why j)
      rw [project i j ij] at bclose
      change dist (z.val i) (a i j (y j)) < ε / 2 at bclose
      have tri := dist_triangle_right (q i (y j)) (z.val i) (a i j (y j))
      linarith
    have hlim : Tendsto (fun j => v (y j)) atTop (𝓝 z) :=
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr lim)
    exact (isCompact_range vc).isClosed.mem_of_tendsto hlim (.of_forall (fun j => ⟨y j, rfl⟩))
  let E := Equiv.ofBijective v ⟨inj, sur⟩
  let e : X ≃ₜ Threads b := Continuous.homeoOfEquivCompactToT2 (f := E) vc
  exact ⟨e, qq⟩

/-- A one-step estimate on all supporting faces, with shrinking budgets, suffices: the infinite
comparison and its surjectivity are not assumptions. -/
theorem realize_of_one_step [∀ i, CompleteSpace (P i)]
    (b : ∀ i, C(P (i + 1), P i)) (t : ∀ i j, C(P j, P i)) (f : ∀ i, C(X, P i))
    (idp : ∀ i (w : P i), t i i w = w)
    (right : ∀ i j, i ≤ j → ∀ w, t i (j + 1) w = t i j (b j w))
    (left : ∀ i j, i < j → ∀ w, b i (t (i + 1) j w) = t i j w)
    (W : ∀ i, X → P i → Prop) (self : ∀ i x, W i x (f i x))
    (cover : ∀ i w, ∃ x, W i x w)
    (a : ℕ → ℕ → ℝ) (nonneg : ∀ i j, 0 ≤ a i j)
    (vanish : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (step : ∀ i j, i ≤ j → ∀ x w, W (j + 1) x w →
      dist (t i (j + 1) w) (t i j (f j x)) ≤ a i j - a i (j + 1))
    (separate : ∀ x y : X, x ≠ y → ∃ i, a i i + a i i < dist (f i x) (f i y)) :
    ∃ e : X ≃ₜ Threads b, ∀ i x, Tendsto (fun j => t i j (f j x)) atTop (𝓝 ((e x).val i)) := by
  have cumulative (i j l : ℕ) (ij : i ≤ j) (jl : j ≤ l) (x : X) :
      dist (t i l (f l x)) (t i j (f j x)) ≤ a i j - a i l := by
    induction l, jl using Nat.le_induction with
    | base => simp
    | succ l jl ih =>
      have e := step i l (ij.trans jl) x _ (self (l + 1) x)
      have tri := dist_triangle (t i (l + 1) (f (l + 1) x)) (t i l (f l x)) (t i j (f j x))
      linarith
  apply realize_controlled_tower b t f idp right left W self cover _ (fun i => a i i) _ separate
  · intro i η pos
    obtain ⟨N, sm⟩ := (Metric.tendsto_atTop.mp (vanish i)) (η / 2) (half_pos pos)
    refine ⟨max i N + 1, fun j hj l jl x w hw => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have is : i ≤ s := by omega
    have ns : N ≤ s := by omega
    have sk : s ≤ k := by omega
    have sm' : a i s < η / 2 := by simpa [Real.dist_eq, abs_of_nonneg (nonneg i s)] using sm _ ns
    have d₁ := step i k (is.trans sk) x w hw
    have d₂ := cumulative i s k is sk x
    have d₃ := step i s is x _ (self (s + 1) x)
    have tri := dist_triangle4 (t i (k + 1) w) (t i k (f k x)) (t i s (f s x))
      (t i (s + 1) (f (s + 1) x))
    rw [dist_comm (t i s (f s x)) (t i (s + 1) (f (s + 1) x))] at tri
    linarith [nonneg i (k + 1), nonneg i (s + 1)]
  · intro i j ij x
    have le := cumulative i i j le_rfl ij x
    rw [idp] at le
    linarith [nonneg i j]

/-- Continuous universal property of `Threads b` transferred along any homeomorphism
`e : X ≃ₜ Threads b`. -/
theorem threads_universal {X : Type u} [TopologicalSpace X]
    {P : ℕ → Type v} [∀ i, MetricSpace (P i)] {b : ∀ i, C(P (i + 1), P i)}
    (e : X ≃ₜ Threads b) {Y : Type w} [TopologicalSpace Y] (g : ∀ i, C(Y, P i))
    (comm : ∀ i y, b i (g (i + 1) y) = g i y) :
    ∃! l : C(Y, X), ∀ i y, (e (l y)).val i = g i y := by
  let l₀ (y : Y) : Threads b := ⟨fun i => g i y, fun i => comm i y⟩
  have c : Continuous l₀ := (continuous_pi (fun i => (g i).continuous)).subtype_mk _
  let l : C(Y, X) := ⟨fun y => e.symm (l₀ y), e.symm.continuous.comp c⟩
  refine ⟨l, fun i y => ?_, fun l' hl => ?_⟩
  · change (e (e.symm (l₀ y))).val i = _
    rw [e.apply_symm_apply]
  · ext y
    apply e.injective
    change e (l' y) = e (e.symm (l₀ y))
    rw [e.apply_symm_apply]
    exact Subtype.ext (funext (fun i => hl i y))

end Tower

/-! ### Section 6: Compact Metric Freudenthal-Style Presentation -/

section Freudenthal

variable {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ}

/-- Star-mesh bound `< ε` for a stage `s`. -/
@[expose]
def Mesh (s : Stage X n) (ε : ℝ) : Prop :=
  ∀ i x y, x ∈ s.f ⁻¹' star i → y ∈ s.f ⁻¹' star i → dist x y < ε

private abbrev Test (s : Stage X n) := (o : Stage X n) × C(s.Space, o.Space)

private def liftTest {s u : Stage X n} (b : C(u.Space, s.Space)) (v : Test s) : Test u :=
  ⟨v.1, v.2.comp b⟩

private inductive Hist {X : Type u} [MetricSpace X] {n : ℕ} : Stage X n → Type u where
  | base (s : Stage X n) : Hist s
  | snoc {s u : Stage X n} (p : Hist s) (b : C(u.Space, s.Space)) : Hist u

private def Hist.test {s : Stage X n} (p : Hist s) : ℕ → Test s
  | 0 => ⟨s, ContinuousMap.id _⟩
  | k + 1 => match p with
    | .base s => ⟨s, ContinuousMap.id _⟩
    | .snoc q b => liftTest b (q.test k)

private noncomputable def scale (j : ℕ) := 1 / ((j : ℝ) + 1)

private theorem scale_pos (j : ℕ) : 0 < scale j := by dsimp [scale]; positivity

private theorem scale_drop (j : ℕ) : scale (j + 1) < scale j := by
  dsimp [scale]
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, sm⟩ := exists_nat_one_div_lt he
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (scale_pos _)]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hj : (N : ℝ) + 1 ≤ (j : ℝ) + 1)) sm

omit [CompactSpace X] in
private theorem seed (h : HasMeshApproximations X n) : ∃ s : Stage X n, Mesh s (scale 0) := by
  obtain ⟨m, f, hm⟩ := h _ (scale_pos 0)
  exact ⟨⟨m, f⟩, hm⟩

private theorem extend [Nonempty X] (h : HasMeshApproximations X n) (j : ℕ) {s : Stage X n}
    (p : Hist s) :
    ∃ (s' : Stage X n) (b : C(s'.Space, s.Space)), Mesh s' (scale (j + 1)) ∧
      ∀ d : Fin (j + 1), ∀ x w, s'.Witness x w →
        dist ((p.test d).2 (b w)) ((p.test d).2 (s.obs x)) <
          (p.test d).1.radius * scale j - (p.test d).1.radius * scale (j + 1) := by
  apply refine h s (fun d : Fin (j + 1) => (p.test d).1.Space) (fun d => (p.test d).2) _ _
    (scale_pos _)
  intro i
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (scale_drop j) (p.test i).1.radius_pos)

private noncomputable def nodes [Nonempty X] (h : HasMeshApproximations X n) :
    ℕ → (s : Stage X n) × Hist s
  | 0 => ⟨(seed h).choose, .base _⟩
  | j + 1 =>
      let p := nodes h j
      let e := extend h j p.2
      ⟨e.choose, .snoc p.2 e.choose_spec.choose⟩

private noncomputable abbrev stageAt [Nonempty X] (h : HasMeshApproximations X n) (j : ℕ) :=
  (nodes h j).1

private noncomputable def bondAt [Nonempty X] (h : HasMeshApproximations X n) (j : ℕ) :
    C((stageAt h (j + 1)).Space, (stageAt h j).Space) :=
  (extend h j (nodes h j).2).choose_spec.choose

private theorem stage_mesh [Nonempty X] (h : HasMeshApproximations X n) (j : ℕ) :
    Mesh (stageAt h j) (scale j) := by
  cases j with
  | zero => exact (seed h).choose_spec
  | succ j => exact (extend h j (nodes h j).2).choose_spec.choose_spec.1

private noncomputable def proj [Nonempty X] (h : HasMeshApproximations X n) (i : ℕ) :
    (d : ℕ) → C((stageAt h (i + d)).Space, (stageAt h i).Space)
  | 0 => ContinuousMap.id _
  | d + 1 => (proj h i d).comp (bondAt h (i + d))

omit [CompactSpace X] in
private theorem Hist.test_zero {s : Stage X n} (p : Hist s) :
    p.test 0 = ⟨s, ContinuousMap.id _⟩ := by
  cases p <;> rfl

private theorem test_proj [Nonempty X] (h : HasMeshApproximations X n) (i d : ℕ) :
    (nodes h (i + d)).2.test d = ⟨stageAt h i, proj h i d⟩ := by
  induction d with
  | zero => exact Hist.test_zero _
  | succ d ih =>
    change liftTest (bondAt h (i + d)) ((nodes h (i + d)).2.test d) = _
    rw [ih]; rfl

private noncomputable def trans [Nonempty X] (h : HasMeshApproximations X n) (i j : ℕ) :
    C((stageAt h j).Space, (stageAt h i).Space) :=
  if le : i ≤ j then
    cast (congrArg (fun k => C((stageAt h k).Space, (stageAt h i).Space)) (Nat.add_sub_of_le le))
      (proj h i (j - i))
  else ContinuousMap.const _ ((stageAt h i).obs (Classical.arbitrary X))

private theorem trans_add [Nonempty X] (h : HasMeshApproximations X n) (i d : ℕ) :
    trans h i (i + d) = proj h i d := by
  unfold trans
  rw [dite_eq_left (Nat.le_add_right i d)]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have transport {a b : ℕ} (e : a = b) : HEq (proj h i a) (proj h i b) := by cases e; rfl
  exact transport (by omega)

private theorem trans_id [Nonempty X] (h : HasMeshApproximations X n) (i : ℕ) (w) :
    trans h i i w = w := by
  rw [show trans h i i = proj h i 0 from trans_add h i 0]; rfl

private theorem trans_right [Nonempty X] (h : HasMeshApproximations X n) (i j : ℕ) (le : i ≤ j)
    (w) : trans h i (j + 1) w = trans h i j (bondAt h j w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  change trans h i (i + (d + 1)) w = _
  rw [trans_add, trans_add]; rfl

private theorem trans_left [Nonempty X] (h : HasMeshApproximations X n) (i j : ℕ) (lt : i < j)
    (w) : bondAt h i (trans h (i + 1) j w) = trans h i j w := by
  induction j, lt using Nat.le_induction with
  | base => rw [trans_id, trans_right h i i le_rfl, trans_id]
  | succ j ij ih => rw [trans_right h (i + 1) j ij, trans_right h i j (by omega), ih]

private theorem realized_bond [Nonempty X] (h : HasMeshApproximations X n) (i j : ℕ) (le : i ≤ j)
    (x : X) (w) (hw : (stageAt h (j + 1)).Witness x w) :
    dist (trans h i (j + 1) w) (trans h i j ((stageAt h j).obs x)) ≤
      (stageAt h i).radius * scale j - (stageAt h i).radius * scale (j + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have e := (extend h (i + d) (nodes h (i + d)).2).choose_spec.choose_spec.2
    (⟨d, by omega⟩ : Fin (i + d + 1)) x w hw
  change dist (((nodes h (i + d)).2.test d).2 (bondAt h (i + d) w))
      (((nodes h (i + d)).2.test d).2 ((stageAt h (i + d)).obs x)) <
    ((nodes h (i + d)).2.test d).1.radius * scale (i + d) -
      ((nodes h (i + d)).2.test d).1.radius * scale (i + d + 1) at e
  rw [test_proj] at e
  rw [trans_right h i (i + d) (by omega), trans_add]
  exact e.le

/-- The nonempty compact *metric* converse: homeomorphism to the actual coherent-product subspace
of a sequence of finite, at-most-`n`-dimensional closed unions of faces of standard real simplices.
No bonding surjectivity is assumed. -/
theorem freudenthal [Nonempty X] (h : HasCoveringDimLE X n) :
    ∃ (u : ℕ → Stage X n) (b : ∀ j, C((u (j + 1)).Space, (u j).Space)),
      Nonempty (X ≃ₜ Threads (P := fun j => (u j).Space) b) := by
  have mesh : HasMeshApproximations X n := hasCoveringDimLE_iff_hasMeshApproximations.mp h
  let u := stageAt mesh
  let a (i j : ℕ) := (u i).radius * scale j
  obtain ⟨e, _⟩ := realize_of_one_step (P := fun j => (u j).Space) (bondAt mesh) (trans mesh)
    (fun j => (u j).obs) (trans_id mesh) (trans_right mesh) (trans_left mesh)
    (fun j => (u j).Witness) (fun j => (u j).witnesses_self) (fun j => (u j).witnesses_cover) a
    (fun i j => mul_nonneg (u i).radius_pos.le (scale_pos j).le)
    (fun i => by simpa [a] using (scale_tendsto.const_mul (u i).radius))
    (realized_bond mesh) (fun x y ne => by
      obtain ⟨i, sm⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
      have sep := (u i).separates (stage_mesh mesh i) sm.le
      have si : scale i ≤ 1 := by
        dsimp [scale]; apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) i]
      have ai : a i i ≤ (u i).radius := mul_le_of_le_one_right (u i).radius_pos.le si
      exact ⟨i, (add_le_add ai ai).trans_lt sep⟩)
  exact ⟨u, bondAt mesh, ⟨e⟩⟩

omit [CompactSpace X] in
theorem finite_carrier (s : Stage X n) :
    Nonempty (s.Space ≃ₜ complex s.faces) ∧ ∀ I ∈ s.faces, I.card ≤ n + 1 := by
  refine ⟨⟨s.equivSpace.symm.trans s.eFace⟩, ?_⟩
  classical
  intro I hI
  have h : ∃ x, (s.f x).val.weights.support = I := by simpa [Stage.faces] using hI
  obtain ⟨x, rfl⟩ := h
  exact (s.f x).property

/-- **Metrizable correction to HTT Remark 7.2.3.3 (coherent-tuple form, including the empty case).**
Every compact metric space `X` of covering dimension `≤ n` is homeomorphic to the full space of
coherent sequences of an inverse sequence of finite `≤ n`-dimensional closed face subcomplexes of
standard real simplices. -/
theorem compact_metric_dimension_presentation (h : HasCoveringDimLE X n) :
    ∃ (u : ℕ → Stage X n) (b : ∀ j, C((u (j + 1)).Space, (u j).Space)),
      Nonempty (X ≃ₜ Threads (P := fun j => (u j).Space) b) ∧
      ∀ j, Nonempty ((u j).Space ≃ₜ complex (u j).faces) ∧
        ∀ I ∈ (u j).faces, I.card ≤ n + 1 := by
  cases isEmpty_or_nonempty X with
  | inr ne =>
    obtain ⟨u, b, E⟩ := freudenthal h
    exact ⟨u, b, E, fun j => finite_carrier (u j)⟩
  | inl em =>
    have mesh := hasCoveringDimLE_iff_hasMeshApproximations.mp h
    let s := (seed mesh).choose
    let b (_ : ℕ) := ContinuousMap.id s.Space
    let _ : IsEmpty s.Space := ⟨fun w => by
      obtain ⟨x, _⟩ := s.witnesses_cover w
      exact isEmptyElim x⟩
    let _ : IsEmpty (Threads (P := fun _ => s.Space) b) := ⟨fun w => isEmptyElim (w.val 0)⟩
    exact ⟨fun _ => s, b, ⟨Homeomorph.empty⟩, fun _ => finite_carrier s⟩

end Freudenthal

/-! ### Section 7: Native `TopCat` Inverse-Limit Presentation -/

section TopCatLimit

variable {P : ℕ → Type v} [∀ i, MetricSpace (P i)] (b : ∀ i, C(P (i + 1), P i))

/-- The contravariant inverse-sequence diagram `ℕᵒᵖ ⥤ TopCat.{v}` induced by `b`. -/
abbrev diagram : ℕᵒᵖ ⥤ TopCat.{v} :=
  Functor.ofOpSequence (X := fun i => TopCat.of (P i)) (fun i => TopCat.ofHom (b i))

/-- The canonical limit cone over `diagram b` with apex `TopCat.of (Threads b)`. -/
@[expose]
def cone : Cone (diagram b) where
  pt := TopCat.of (Threads b)
  π := NatTrans.ofOpSequence (fun i => TopCat.ofHom
    (⟨fun z : Threads b => z.val i, (continuous_apply i).comp continuous_subtype_val⟩ :
      C(Threads b, P i))) (by
      intro i
      simp only [Functor.const_obj_map, diagram, Functor.ofOpSequence_map_homOfLE_succ]
      exact TopCat.ext (fun z => (z.property i).symm))

private theorem compatible (s : Cone (diagram b)) (i : ℕ) (x : s.pt) :
    b i (s.π.app (op (i + 1)) x) = s.π.app (op i) x := by
  have h := s.w (homOfLE (i.le_add_right 1)).op
  simp only [diagram, Functor.ofOpSequence_map_homOfLE_succ] at h
  exact CategoryTheory.congr_fun h x

/-- The universal cone morphism into `cone b`. -/
def lift (s : Cone (diagram b)) : s.pt ⟶ (cone b).pt :=
  TopCat.ofHom ⟨fun x => ⟨fun i => s.π.app (op i) x, fun i => compatible b s i x⟩,
    (continuous_pi (fun i => (s.π.app (op i)).hom.continuous)).subtype_mk _⟩

/-- `cone b` is a limit cone in `TopCat.{v}`. -/
def isLimit : IsLimit (cone b) where
  lift := lift b
  fac _ _ := TopCat.ext (fun _ => rfl)
  uniq _ _ h := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    funext i
    exact CategoryTheory.congr_fun (h (op i)) x

/-- **Metrizable correction to HTT Remark 7.2.3.3 (`TopCat` `IsLimit` form).** Every compact
metric space `X : Type u` of covering dimension `≤ n` is homeomorphic to the apex of a limit cone
in `TopCat.{0}` over an inverse sequence `ℕᵒᵖ ⥤ TopCat.{0}` whose stages are finite real closed
face subcomplexes with every face of cardinality `≤ n + 1`. -/
theorem compact_metric_isLimit {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ}
    (h : HasCoveringDimLE X n) :
    ∃ (s : ℕ → Stage X n) (b : ∀ j, C((s (j + 1)).Space, (s j).Space))
      (c : Cone (diagram (P := fun j => (s j).Space) b)),
      Nonempty (IsLimit c) ∧ Nonempty (X ≃ₜ c.pt) ∧
      ∀ j, Nonempty (((diagram (P := fun j => (s j).Space) b).obj (op j) : Type) ≃ₜ
        complex (s j).faces) ∧
        ∀ I ∈ (s j).faces, I.card ≤ n + 1 := by
  obtain ⟨s, b, e, dim⟩ := compact_metric_dimension_presentation h
  exact ⟨s, b, cone (P := fun j => (s j).Space) b, ⟨isLimit (P := fun j => (s j).Space) b⟩, e, dim⟩

end TopCatLimit

end HigherToposTheory.CompactMetricTower
