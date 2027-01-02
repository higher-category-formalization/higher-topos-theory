/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Natural basepoint change for the induced homotopy-group map

Adapted from `Topology/Homotopy/Cube/{Radius,OpenBox}.lean` and
`Topology/Homotopy/HomotopyGroup/{Collar,BasepointChange}.lean` by the Tau Ceti
contributors at `c7c4564a2d2b8569c6b0b754ab2de02515355909`.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti).
Right cancellation also adapts the same revision's
[`WeakHomotopyEquivalence.lean`](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean#L226-L251)
to the Book's path-component quotient and separate positive group maps.

A cube shrinks into its interior, with the path traced in the surrounding collar.
Radial projection of the
cylinder's top face gives a relative homotopy between the resulting cube
and any endpoint of a homotopy tracing the same boundary path.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Set

namespace HigherToposTheory
noncomputable section

variable {N : Type*}

/-- The centre of the cube `I^N`, all of whose coordinates are `1 / 2`. -/
private def cubeCenter : I^N := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
private theorem cubeCenter_apply (i : N) : ((cubeCenter i : I) : ℝ) = 1 / 2 := by
  unfold cubeCenter
  rfl

/-- Radial rescaling of a cube point about the centre by a factor `s`, clamped back into the
cube so that it is total and jointly continuous. It agrees with the honest rescaling whenever
the rescaled point still lies in the cube; see `cubeScale_apply_coe`. -/
private def cubeScale (s : ℝ) (z : I^N) : I^N :=
  fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + ((z i : ℝ) - 1 / 2) * s)

private theorem continuous_cubeScale : Continuous fun p : ℝ × (I^N) => cubeScale p.1 p.2 :=
  continuous_pi fun _ => continuous_projIcc.comp' (by fun_prop)

@[simp]
private theorem cubeScale_one (z : I^N) : cubeScale 1 z = z := by
  funext i
  apply Subtype.ext
  have h0 := (z i).property.1
  have h1 := (z i).property.2
  simp only [cubeScale]
  rw [Set.coe_projIcc, max_eq_right (by simp; linarith), min_eq_right (by linarith)]
  ring

variable [Fintype N]

/-- The `sup` radius of a cube point around the centre of the cube, normalised so that the
boundary has radius one. -/
private def cubeRadius (z : I^N) : ℝ := 2 * dist z (cubeCenter : I^N)

private theorem cubeRadius_def (z : I^N) : cubeRadius z = 2 * dist z (cubeCenter : I^N) := by
  unfold cubeRadius
  rfl

private theorem continuous_cubeRadius : Continuous (cubeRadius : (I^N) → ℝ) := by
  unfold cubeRadius; fun_prop

private theorem cubeRadius_nonneg (z : I^N) : 0 ≤ cubeRadius z := by
  rw [cubeRadius_def]; positivity

omit [Fintype N] in
private theorem dist_apply_cubeCenter (z : I^N) (i : N) :
    dist (z i) ((cubeCenter : I^N) i) = |(z i : ℝ) - 1 / 2| := by
  rw [Subtype.dist_eq, Real.dist_eq]; rfl

private theorem abs_sub_half_le_cubeRadius (z : I^N) (i : N) :
    |(z i : ℝ) - 1 / 2| ≤ cubeRadius z / 2 := by
  rw [cubeRadius_def, ← dist_apply_cubeCenter]
  have := dist_le_pi_dist z (cubeCenter : I^N) i
  linarith

private theorem cubeRadius_le_one (z : I^N) : cubeRadius z ≤ 1 := by
  have h_one : (1 : ℝ) = 2 * (1 / 2) := by norm_num
  rw [cubeRadius_def, h_one]
  gcongr
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  rw [dist_apply_cubeCenter, abs_le]
  have h0 := (z i).property.1
  have h1 := (z i).property.2
  constructor <;> linarith

/-- A cube point has radius one exactly when it lies on the boundary of the cube. -/
private theorem cubeRadius_eq_one_iff (z : I^N) : cubeRadius z = 1 ↔ z ∈ Cube.boundary N := by
  constructor
  · intro h
    by_contra hz
    simp only [Cube.boundary, Set.mem_ofPred_eq, not_exists, not_or] at hz
    have hlt : dist z (cubeCenter : I^N) < 1 / 2 := by
      rw [dist_pi_lt_iff (by norm_num)]
      intro i
      rw [dist_apply_cubeCenter, abs_lt]
      have h0 := (z i).property.1
      have h1 := (z i).property.2
      have e0 : (z i : ℝ) ≠ 0 := fun hc => (hz i).1 (Subtype.ext hc)
      have e1 : (z i : ℝ) ≠ 1 := fun hc => (hz i).2 (Subtype.ext hc)
      constructor <;> [rcases h0.lt_or_eq with h | h; rcases h1.lt_or_eq with h | h] <;>
        first
          | linarith
          | exact absurd h.symm e0
          | exact absurd h e1
    rw [cubeRadius_def] at h
    linarith
  · rintro ⟨i, hi⟩
    refine le_antisymm (cubeRadius_le_one z) ?_
    have h_one : (1 : ℝ) = 2 * (1 / 2) := by norm_num
    rw [cubeRadius_def, h_one]
    gcongr
    refine le_trans ?_ (dist_le_pi_dist z (cubeCenter : I^N) i)
    rw [dist_apply_cubeCenter]
    rcases hi with hi | hi <;> rw [hi] <;> norm_num

/-- Radial rescaling is honest, that is, the clamping in `cubeScale` is inactive, as
soon as the rescaled radius still fits inside the cube. -/
private theorem cubeScale_apply_coe {s : ℝ} (hs : 0 ≤ s) {z : I^N} (h : s * cubeRadius z ≤ 1) (i : N) :
    ((cubeScale s z i : I) : ℝ) = 1 / 2 + ((z i : ℝ) - 1 / 2) * s := by
  have hb := abs_sub_half_le_cubeRadius z i
  have habs : |((z i : ℝ) - 1 / 2) * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [abs_nonneg ((z i : ℝ) - 1 / 2)]
  rw [abs_le] at habs
  simp only [cubeScale]
  rw [Set.coe_projIcc, max_eq_right (by simp; linarith), min_eq_right (by linarith)]

/-- Rescaling radially by `s` multiplies the radius by `s`, provided the rescaled point still
fits in the cube. -/
private theorem cubeRadius_cubeScale {s : ℝ} (hs : 0 ≤ s) {z : I^N} (h : s * cubeRadius z ≤ 1) :
    cubeRadius (cubeScale s z) = s * cubeRadius z := by
  have key : ∀ i : N, |((cubeScale s z i : I) : ℝ) - 1 / 2| = s * |(z i : ℝ) - 1 / 2| := by
    intro i
    have h_sub : (1 : ℝ) / 2 + ((z i : ℝ) - 1 / 2) * s - 1 / 2 =
        ((z i : ℝ) - 1 / 2) * s := by ring
    rw [cubeScale_apply_coe hs h i, h_sub, abs_mul, abs_of_nonneg hs, mul_comm]
  have hr := cubeRadius_nonneg z
  refine le_antisymm ?_ ?_
  · have h_mul : s * cubeRadius z = 2 * (s * cubeRadius z / 2) := by ring
    rw [cubeRadius_def, h_mul]
    gcongr
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [dist_apply_cubeCenter, key i]
    have := abs_sub_half_le_cubeRadius z i
    nlinarith
  · rcases eq_or_lt_of_le hs with hs0 | hs0
    · rw [← hs0, zero_mul]; exact cubeRadius_nonneg _
    have h_mul : s * (2 * dist z (cubeCenter : I^N)) =
        2 * (s * dist z (cubeCenter : I^N)) := by ring
    rw [cubeRadius_def, cubeRadius_def, h_mul]
    gcongr 2 * ?_
    rw [← le_div_iff₀' hs0, dist_pi_le_iff (by positivity)]
    intro i
    rw [dist_apply_cubeCenter, le_div_iff₀' hs0, ← key i, ← dist_apply_cubeCenter]
    exact dist_le_pi_dist _ _ i

/-! ### Radial projection of the top face -/

private def radialProjection (z : I^N) : I × I^N :=
  (projIcc (0 : ℝ) 1 zero_le_one (2 - 1 / max (cubeRadius z) (1 / 2)),
    cubeScale (1 / max (cubeRadius z) (1 / 2)) z)

private theorem continuous_radialProjection : Continuous (radialProjection (N := N)) := by
  have hs : Continuous fun z : I^N => (1 : ℝ) / max (cubeRadius z) (1 / 2) :=
    continuous_const.div (continuous_cubeRadius.max continuous_const) fun z =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right (cubeRadius z) _)).ne'
  exact (continuous_projIcc.comp (continuous_const.sub hs)).prodMk
    (continuous_cubeScale.comp (hs.prodMk continuous_id))

private theorem radialProjection_inner {z : I^N} (hz : cubeRadius z ≤ 1 / 2) :
    radialProjection z = (0, cubeScale 2 z) := by
  norm_num [radialProjection, max_eq_right hz, projIcc_left]

private theorem radialProjection_outer_boundary {z : I^N} (hz : 1 / 2 < cubeRadius z) :
    (radialProjection z).2 ∈ Cube.boundary N := by
  have hpos : 0 < cubeRadius z := lt_trans (by norm_num) hz
  have hscale : 1 / cubeRadius z * cubeRadius z = 1 := div_mul_cancel₀ _ hpos.ne'
  change cubeScale (1 / max (cubeRadius z) (1 / 2)) z ∈ Cube.boundary N
  rw [max_eq_left hz.le, ← cubeRadius_eq_one_iff, cubeRadius_cubeScale (by positivity) hscale.le, hscale]

private theorem radialProjection_fixed {z : I^N} (hz : z ∈ Cube.boundary N) :
    radialProjection z = (1, z) := by
  norm_num [radialProjection, (cubeRadius_eq_one_iff _).2 hz, projIcc_right, cubeScale_one]

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The collar construction. Given a radius function `r ≥ 1/2`, a family `F` of maps on the cube
and a family `G` of paths agreeing with `F` on the cube boundary at time `0`, this sends a cube
point of radius at most `r` to `F` at the point rescaled by `1 / r`, and a cube point of larger
radius `u` to `G` at the time `2 - 2 * r / u`. -/
private def collar {P : Type*} [TopologicalSpace P] (r : C(P, ℝ))
    (F : C(P × (I^N), X)) (G : C(P × I, X)) (hr : ∀ p, 1 / 2 ≤ r p)
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) :
    C(P × (I^N), X) where
  toFun pz :=
    if cubeRadius pz.2 ≤ r pz.1 then F (pz.1, cubeScale (1 / r pz.1) pz.2)
    else G (pz.1, Set.projIcc (0 : ℝ) 1 zero_le_one
      (2 - 2 * r pz.1 / max (cubeRadius pz.2) (1 / 2)))
  continuous_toFun := by
    have hrpos : ∀ p, (0 : ℝ) < r p := fun p => lt_of_lt_of_le (by norm_num) (hr p)
    have h1 : Continuous fun pz : P × (I^N) => (1 / r pz.1 : ℝ) :=
      continuous_const.div (r.continuous.comp continuous_fst) fun pz => (hrpos pz.1).ne'
    have hmax : ∀ pz : P × (I^N), (0 : ℝ) < max (cubeRadius pz.2) (1 / 2) := fun _ =>
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h2 : Continuous fun pz : P × (I^N) =>
        (2 - 2 * r pz.1 / max (cubeRadius pz.2) (1 / 2) : ℝ) := by
      refine continuous_const.sub (Continuous.div (by fun_prop) ?_ fun pz => (hmax pz).ne')
      exact (continuous_cubeRadius.comp continuous_snd).max continuous_const
    refine Continuous.if_le
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_cubeScale.comp (h1.prodMk continuous_snd))))
      (G.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp h2)))
      (continuous_cubeRadius.comp continuous_snd) (r.continuous.comp continuous_fst) ?_
    rintro ⟨p, z⟩ hpz
    dsimp only at hpz ⊢
    have hrp := hrpos p
    have hbd : cubeScale (1 / r p) z ∈ Cube.boundary N := by
      rw [← cubeRadius_eq_one_iff,
        cubeRadius_cubeScale (by positivity) (by rw [hpz, one_div, inv_mul_cancel₀ hrp.ne']),
        hpz, one_div, inv_mul_cancel₀ hrp.ne']
    rw [hFG p _ hbd, hpz, max_eq_left (hr p)]
    congr 1
    have hzero : (2 : ℝ) - 2 * r p / r p = 0 := by
      rw [mul_div_assoc, div_self hrp.ne']
      ring
    rw [hzero, Set.projIcc_left]
    rfl

private theorem collar_apply {P : Type*} [TopologicalSpace P] (r : C(P, ℝ))
    (F : C(P × (I^N), X)) (G : C(P × I, X)) (hr : ∀ p, 1 / 2 ≤ r p)
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) (p : P) (z : I^N) :
    collar r F G hr hFG (p, z) =
      if cubeRadius z ≤ r p then F (p, cubeScale (1 / r p) z)
      else G (p, Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * r p / max (cubeRadius z) (1 / 2))) :=
  by
    unfold collar
    rfl

namespace GenLoop

/-! ### The collar homotopy and the transported loop -/

/-- The collar homotopy of a generalized loop `f` along a path `γ`: at time `t` it is `f`
shrunk into the cube of radius `(2 - t) / 2`, with `γ` restricted to `[0, t]` filling the
collar outside. -/
private def collarHomotopy (γ : Path x y) (f : Ω^ N X x) : C(I × (I^N), X) :=
  collar ⟨fun t : I => (2 - (t : ℝ)) / 2, by fun_prop⟩
    ((f : C(I^N, X)).comp ContinuousMap.snd) (γ.toContinuousMap.comp ContinuousMap.snd)
    (fun t => by have := t.property.2; dsimp; linarith)
    (fun _ z hz => by simpa using (f.property z hz).trans γ.source.symm)

private theorem collarHomotopy_apply (γ : Path x y) (f : Ω^ N X x) (t : I) (z : I^N) :
    collarHomotopy γ f (t, z) =
      if cubeRadius z ≤ (2 - (t : ℝ)) / 2 then f (cubeScale (1 / ((2 - (t : ℝ)) / 2)) z)
      else γ (Set.projIcc (0 : ℝ) 1 zero_le_one
        (2 - 2 * ((2 - (t : ℝ)) / 2) / max (cubeRadius z) (1 / 2))) :=
  by
    unfold collarHomotopy collar
    rfl

@[simp]
private theorem collarHomotopy_zero (γ : Path x y) (f : Ω^ N X x) (z : I^N) :
    collarHomotopy γ f (0, z) = f z := by
  have h_radius : cubeRadius z ≤ (2 - ((0 : I) : ℝ)) / 2 := by
    have := cubeRadius_le_one z
    norm_num
    linarith
  rw [collarHomotopy_apply, ite_eq_left_of_eq_true _ _ (eq_true h_radius)]
  norm_num

/-- On the cube boundary the collar homotopy traces the path `γ`. -/
private theorem collarHomotopy_boundary (γ : Path x y) (f : Ω^ N X x) (t : I) {z : I^N}
    (hz : z ∈ Cube.boundary N) : collarHomotopy γ f (t, z) = γ t := by
  have hu : cubeRadius z = 1 := (cubeRadius_eq_one_iff z).2 hz
  rw [collarHomotopy_apply, hu]
  have ht0 := t.property.1
  have ht1 := t.property.2
  by_cases h : (1 : ℝ) ≤ (2 - (t : ℝ)) / 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hc0 : ((0 : I) : ℝ) = 0 := by norm_num
    have ht : t = 0 := Subtype.ext (by rw [hc0]; linarith)
    subst ht
    have h_scale : (1 : ℝ) / ((2 - ((0 : I) : ℝ)) / 2) = 1 := by
      rw [hc0]
      norm_num
    rw [h_scale, cubeScale_one, γ.source]
    exact f.property z hz
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), max_eq_left (by norm_num)]
    congr 1
    have h_time : (2 : ℝ) - 2 * ((2 - (t : ℝ)) / 2) / 1 = (t : ℝ) := by ring
    rw [h_time]
    exact Set.projIcc_val _ _

/-- **The generalized loop `f` transported along the path `γ`**: the value at time `1` of the
collar homotopy, a generalized loop based at the far endpoint of `γ`. -/
private def transport (γ : Path x y) (f : Ω^ N X x) : Ω^ N X y :=
  ⟨(collarHomotopy γ f).curry 1, fun _z hz =>
    (collarHomotopy_boundary γ f 1 hz).trans γ.target⟩

private theorem transport_apply (γ : Path x y) (f : Ω^ N X x) (z : I^N) :
    transport γ f z = collarHomotopy γ f (1, z) := by
  unfold transport
  rfl

private theorem transport_apply_eq (γ : Path x y) (f : Ω^ N X x) (z : I^N) :
    transport γ f z =
      if cubeRadius z ≤ 1 / 2 then f (cubeScale 2 z)
      else γ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 1 / max (cubeRadius z) (1 / 2))) := by
  have h_one : ((1 : I) : ℝ) = 1 := by norm_num
  rw [transport_apply, collarHomotopy_apply, h_one]
  norm_num

/-- A homotopy from a generalized loop `f` based at `x` to a generalized loop `g` based at `y`
whose restriction to the cube boundary traces the path `γ` from `x` to `y`. -/
private structure HomotopyAlong (γ : Path x y) (f : Ω^ N X x) (g : Ω^ N X y)
    extends ContinuousMap.Homotopy (f : C(I^N, X)) (g : C(I^N, X)) where
  /-- on the cube boundary the homotopy traces `γ` -/
  map_boundary : ∀ t : I, ∀ z ∈ Cube.boundary N, toHomotopy (t, z) = γ t

omit [Fintype N] in
/-- A homotopy relative to the cube boundary is a homotopy along the constant path: the base
point does not move. -/
private def HomotopyAlong.ofHomotopyRel {f g : Ω^ N X x}
    (K : ContinuousMap.HomotopyRel (f : C(I^N, X)) (g : C(I^N, X)) (Cube.boundary N)) :
    HomotopyAlong (Path.refl x) f g where
  toHomotopy := K.toHomotopy
  map_boundary t z hz := (K.eq_fst t hz).trans (f.property z hz)

/-- The collar homotopy is a homotopy along `γ` from `f` to the transported loop. -/
private def collarHomotopyAlong (γ : Path x y) (f : Ω^ N X x) :
    HomotopyAlong γ f (transport γ f) where
  toContinuousMap := collarHomotopy γ f
  map_zero_left := collarHomotopy_zero γ f
  map_one_left z := (transport_apply γ f z).symm
  map_boundary t _ hz := collarHomotopy_boundary γ f t hz

/-- Radial projection recovers the collar on the top face. -/
private theorem HomotopyAlong.map_radialProjection {γ : Path x y} {f : Ω^ N X x}
    {g : Ω^ N X y} (h : HomotopyAlong γ f g) (z : I^N) :
    h.toHomotopy (radialProjection z) = transport γ f z := by
  rw [transport_apply_eq]
  by_cases hz : cubeRadius z ≤ 1 / 2
  · rw [radialProjection_inner hz, ite_eq_left hz]
    exact h.map_zero_left _
  · rw [ite_eq_right hz]
    exact h.map_boundary _ _ (radialProjection_outer_boundary (lt_of_not_ge hz))

/-- **Canonicity of the transported loop.** A homotopy along `γ` starting at `f` ends at a
generalized loop homotopic, relative to the cube boundary, to `transport γ f`. -/
private theorem HomotopyAlong.homotopic_transport {γ : Path x y} {f : Ω^ N X x} {g : Ω^ N X y}
    (h : HomotopyAlong γ f g) : GenLoop.Homotopic g (transport γ f) := by
  have hr : Continuous fun sz : I × (I^N) => radialProjection sz.2 :=
    continuous_radialProjection.comp continuous_snd
  have hcont : Continuous fun sz : I × (I^N) =>
      ((Set.Icc.convexComb 1 (radialProjection sz.2).1 sz.1 : I),
        (fun i => Set.Icc.convexComb (sz.2 i) ((radialProjection sz.2).2 i) sz.1 : I^N)) := by
    refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
    · fun_prop
    · fun_prop
  let K : C(I × (I^N), X) :=
    ⟨fun sz => h.toHomotopy (Set.Icc.convexComb 1 (radialProjection sz.2).1 sz.1,
      fun i => Set.Icc.convexComb (sz.2 i) ((radialProjection sz.2).2 i) sz.1),
      h.toHomotopy.continuous.comp hcont⟩
  have K_apply (t : I) (z : I^N) :
      K (t, z) = h.toHomotopy (Set.Icc.convexComb 1 (radialProjection z).1 t,
        fun i => Set.Icc.convexComb (z i) ((radialProjection z).2 i) t) := rfl
  refine ⟨⟨⟨K, ?_, ?_⟩, ?_⟩⟩
  · intro z
    exact (K_apply 0 z).trans (by
      simp only [Set.Icc.convexComb_zero]
      exact h.map_one_left z)
  · intro z
    exact (K_apply 1 z).trans (by
      simp only [Set.Icc.convexComb_one]
      exact h.map_radialProjection z)
  · intro t z hz
    exact (K_apply t z).trans (by
      simp only [radialProjection_fixed hz,
        Set.Icc.convexComb_eq]
      exact h.map_one_left z)

end GenLoop

/-- The collar of a continuous family: `collar` at the constant radius `1 / 2`, so that
each member of the family is transported exactly as in
`GenLoop.transport_apply_eq`. -/
private def transportFamily {P : Type*} [TopologicalSpace P] (F : C(P × (I^N), X))
    (G : C(P × I, X)) (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) :
    C(P × (I^N), X) :=
  collar ⟨fun _ => 1 / 2, continuous_const⟩ F G (fun _ => le_rfl) hFG

private theorem transportFamily_apply {P : Type*} [TopologicalSpace P] (F : C(P × (I^N), X))
    (G : C(P × I, X)) (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) (p : P)
    (z : I^N) :
    transportFamily F G hFG (p, z) =
      if cubeRadius z ≤ 1 / 2 then F (p, cubeScale 2 z)
      else G (p, Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 1 / max (cubeRadius z) (1 / 2))) := by
  rw [transportFamily, collar_apply]
  norm_num

/-- At a parameter where the family restricts to `f` and the path family restricts to `γ`, the
collar of the family is the transport of `f` along `γ`. -/
private theorem transportFamily_apply_eq_transport {P : Type*} [TopologicalSpace P]
    (F : C(P × (I^N), X)) (G : C(P × I, X))
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) {p : P} {γ : Path x y}
    {f : Ω^ N X x} (hF : ∀ z, F (p, z) = f z) (hG : ∀ u, G (p, u) = γ u) (z : I^N) :
    transportFamily F G hFG (p, z) = GenLoop.transport γ f z := by
  rw [transportFamily_apply, GenLoop.transport_apply_eq]
  by_cases hz : cubeRadius z ≤ 1 / 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ite_eq_left_of_eq_true _ _ (eq_true hz), hF]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_right_of_eq_false _ _ (eq_false hz), hG]

/-- On the cube boundary the collar of a family is the endpoint of the path family. -/
private theorem transportFamily_apply_of_mem_boundary {P : Type*} [TopologicalSpace P]
    (F : C(P × (I^N), X)) (G : C(P × I, X))
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) (p : P) {z : I^N}
    (hz : z ∈ Cube.boundary N) : transportFamily F G hFG (p, z) = G (p, 1) := by
  have hu : cubeRadius z = 1 := (cubeRadius_eq_one_iff z).2 hz
  rw [transportFamily_apply, hu, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    max_eq_left (by norm_num)]
  norm_num [Set.projIcc_right]

namespace GenLoop

/-! ### Transport respects homotopy -/

/-- Transport along a fixed path sends homotopic generalized loops to homotopic generalized
loops. -/
private theorem homotopic_transport_of_homotopic (γ : Path x y) {f f' : Ω^ N X x}
    (h : GenLoop.Homotopic f f') :
    GenLoop.Homotopic (transport γ f) (transport γ f') := by
  obtain ⟨K⟩ := h
  have hFG : ∀ s : I, ∀ z ∈ Cube.boundary N,
      K.toContinuousMap (s, z) = (γ.toContinuousMap.comp ContinuousMap.snd) (s, 0) :=
    fun s z hz => (K.eq_fst s hz).trans ((f.property z hz).trans γ.source.symm)
  refine ⟨⟨⟨transportFamily K.toContinuousMap
    (γ.toContinuousMap.comp ContinuousMap.snd) hFG, ?_, ?_⟩, ?_⟩⟩
  · intro z
    exact transportFamily_apply_eq_transport _ _ hFG (fun w => K.apply_zero w) (fun _ => rfl) z
  · intro z
    exact transportFamily_apply_eq_transport _ _ hFG (fun w => K.apply_one w) (fun _ => rfl) z
  · intro t z hz
    exact (transportFamily_apply_of_mem_boundary _ _ hFG t hz).trans
      (γ.target.trans ((transport γ f).property z hz).symm)

/-- Transport along homotopic paths gives homotopic generalized loops. -/
private theorem homotopic_transport_of_path_homotopic {γ δ : Path x y} (h : γ.Homotopic δ)
    (f : Ω^ N X x) : GenLoop.Homotopic (transport γ f) (transport δ f) := by
  obtain ⟨G⟩ := h
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := by simp
  have h1 : (1 : I) ∈ ({0, 1} : Set I) := by simp
  have hFG : ∀ s : I, ∀ z ∈ Cube.boundary N,
      ((f : C(I^N, X)).comp ContinuousMap.snd) (s, z) = G.toContinuousMap (s, 0) :=
    fun s z hz => (f.property z hz).trans (γ.source.symm.trans (G.eq_fst s h0).symm)
  refine ⟨⟨⟨transportFamily ((f : C(I^N, X)).comp ContinuousMap.snd) G.toContinuousMap hFG,
    ?_, ?_⟩, ?_⟩⟩
  · intro w
    exact transportFamily_apply_eq_transport _ _ hFG (fun _ => rfl) (fun u => G.apply_zero u) w
  · intro w
    exact transportFamily_apply_eq_transport _ _ hFG (fun _ => rfl) (fun u => G.apply_one u) w
  · intro t w hw
    exact (transportFamily_apply_of_mem_boundary _ _ hFG t hw).trans
      ((G.eq_fst t h1).trans (γ.target.trans ((transport γ f).property w hw).symm))

/-! ### Functoriality of transport -/

/-- The constant homotopy is a homotopy along the constant path. -/
private def HomotopyAlong.refl (f : Ω^ N X x) : HomotopyAlong (Path.refl x) f f :=
  HomotopyAlong.ofHomotopyRel (ContinuousMap.HomotopyRel.refl _ _)

/-- Transport along a constant path does nothing, up to homotopy. -/
private theorem homotopic_transport_refl (f : Ω^ N X x) :
    GenLoop.Homotopic f (transport (Path.refl x) f) :=
  (HomotopyAlong.refl f).homotopic_transport

/-- Concatenating two homotopies along paths, in the time direction, gives a homotopy along the
concatenated path. -/
private def HomotopyAlong.trans {w : X} {γ : Path x y} {δ : Path y w} {f : Ω^ N X x} {g : Ω^ N X y}
    {k : Ω^ N X w} (h₁ : HomotopyAlong γ f g) (h₂ : HomotopyAlong δ g k) :
    HomotopyAlong (γ.trans δ) f k where
  toHomotopy := h₁.toHomotopy.trans h₂.toHomotopy
  map_boundary t z hz := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact h₁.map_boundary _ z hz
    · exact h₂.map_boundary _ z hz

/-- Transport along a concatenation is the composite of the transports. -/
private theorem homotopic_transport_trans {w : X} (γ : Path x y) (δ : Path y w) (f : Ω^ N X x) :
    GenLoop.Homotopic (transport δ (transport γ f)) (transport (γ.trans δ) f) :=
  ((collarHomotopyAlong γ f).trans (collarHomotopyAlong δ (transport γ f))).homotopic_transport

/-- Transport along the reversed path undoes transport, up to homotopy. -/
private theorem homotopic_transport_symm_transport (γ : Path x y) (f : Ω^ N X x) :
    GenLoop.Homotopic (transport γ.symm (transport γ f)) f :=
  ((homotopic_transport_trans γ γ.symm f).trans
    (homotopic_transport_of_path_homotopic (Path.Homotopic.trans_symm γ) f)).trans
      (homotopic_transport_refl f).symm

private theorem postcompose_transport {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (γ : Path x y) (f : Ω^ N X x) :
    postcomposeGenLoop F (transport γ f) =
      transport (γ.map F.continuous) (postcomposeGenLoop F f) := by
  apply _root_.GenLoop.ext
  intro z
  rw [postcomposeGenLoop_apply, transport_apply_eq, transport_apply_eq, apply_ite F]
  split_ifs <;> simp

end GenLoop

/-- Change the basepoint of a homotopy class along a path, with inverse given by
transport along the reverse path. -/
def homotopyGroupEquivOfPath (γ : Path x y) : HomotopyGroup N X x ≃ HomotopyGroup N X y where
  toFun := Quotient.map (GenLoop.transport γ) fun _ _ h =>
    GenLoop.homotopic_transport_of_homotopic γ h
  invFun := Quotient.map (GenLoop.transport γ.symm) fun _ _ h =>
    GenLoop.homotopic_transport_of_homotopic γ.symm h
  left_inv a := Quotient.inductionOn a fun f =>
    Quotient.sound (GenLoop.homotopic_transport_symm_transport γ f)
  right_inv a := Quotient.inductionOn a fun f => by
    have h := GenLoop.homotopic_transport_symm_transport γ.symm f
    rw [Path.symm_symm] at h
    exact Quotient.sound h

/-- The actual induced homomorphism commutes with transport along the path and its
continuous image. -/
theorem homotopyGroupMap_equivOfPath {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (γ : Path x y) (n : ℕ) (a : π_ (n + 1) X x) :
    homotopyGroupMap F y n (homotopyGroupEquivOfPath γ a) =
      homotopyGroupEquivOfPath (γ.map F.continuous) (homotopyGroupMap F x n a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    change (⟦postcomposeGenLoop F (GenLoop.transport γ f)⟧ : π_ (n + 1) Y (F y)) =
      ⟦GenLoop.transport (γ.map F.continuous) (postcomposeGenLoop F f)⟧
    rw [GenLoop.postcompose_transport]

/-- Surjectivity of the actual induced homomorphism is invariant along paths in
the source. -/
theorem homotopyGroupMap_surjective_iff_of_path {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (γ : Path x y) (n : ℕ) :
    Function.Surjective (homotopyGroupMap F x n) ↔ Function.Surjective (homotopyGroupMap F y n) := by
  have h : homotopyGroupMap F y n ∘ homotopyGroupEquivOfPath γ =
      homotopyGroupEquivOfPath (γ.map F.continuous) ∘ homotopyGroupMap F x n :=
    funext (homotopyGroupMap_equivOfPath F γ n)
  rw [← Equiv.surjective_comp (homotopyGroupEquivOfPath γ), h, Equiv.comp_surjective]

/-- Injectivity of the actual induced homomorphism is invariant along paths in
the source. -/
theorem homotopyGroupMap_injective_iff_of_path {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (γ : Path x y) (n : ℕ) :
    Function.Injective (homotopyGroupMap F x n) ↔ Function.Injective (homotopyGroupMap F y n) := by
  have h : homotopyGroupMap F y n ∘ homotopyGroupEquivOfPath γ =
      homotopyGroupEquivOfPath (γ.map F.continuous) ∘ homotopyGroupMap F x n :=
    funext (homotopyGroupMap_equivOfPath F γ n)
  rw [← Equiv.injective_comp (homotopyGroupEquivOfPath γ), h, Equiv.comp_injective]


section RightCancellation

variable {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

/-- Precomposition by a weak homotopy equivalence detects a weak homotopy
equivalence. Each intermediate basepoint is connected by a path to a point in
the image, so the induced group map is tested there by basepoint change. -/
theorem IsWeakHomotopyEquivalence.comp_right_iff {f : C(A, B)}
    (hf : IsWeakHomotopyEquivalence f) (g : C(B, D)) :
    IsWeakHomotopyEquivalence (g.comp f) ↔ IsWeakHomotopyEquivalence g := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.comp hf⟩
  · exact (hf.1.of_comp_iff _).mp (by rw [← zerothHomotopyMap_comp]; exact h.1)
  · intro y n
    obtain ⟨a, ha⟩ := hf.1.surjective (ZerothHomotopy.mk y)
    revert ha
    induction a with
    | mk x =>
      intro hxy
      have hxy' := (zerothHomotopyMap_mk f x).symm.trans hxy
      have hJoined : Joined (f x) y := Quotient.exact hxy'
      let γ := hJoined.somePath
      have hAtImage : Function.Bijective (homotopyGroupMap g (f x) n) :=
        ((hf.2 x n).of_comp_iff _).mp (by
          rw [← MonoidHom.coe_comp, ← homotopyGroupMap_comp]
          exact h.2 x n)
      exact ⟨(homotopyGroupMap_injective_iff_of_path g γ n).mp hAtImage.injective,
        (homotopyGroupMap_surjective_iff_of_path g γ n).mp hAtImage.surjective⟩

end RightCancellation

section HomotopyInverse

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

-- Retain the private name for the existing import-all clients.
private abbrev homotopyPointPath {f g : C(A, B)} (H : f.Homotopy g) (x : A) :
    Path (f x) (g x) := H.evalAt x

private theorem homotopyGroupMap_homotopy {f g : C(A, B)} (H : f.Homotopy g)
    (x : A) (n : ℕ) :
    ⇑(homotopyGroupMap g x n) =
      homotopyGroupEquivOfPath (H.evalAt x) ∘ homotopyGroupMap f x n := by
  funext a
  obtain ⟨p⟩ := a
  let K : GenLoop.HomotopyAlong (H.evalAt x)
      (postcomposeGenLoop f p) (postcomposeGenLoop g p) := {
    toFun t := H (t.1, p t.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    map_zero_left z := H.map_zero_left (p z)
    map_one_left z := H.map_one_left (p z)
    map_boundary t z hz := by
      change H (t, p z) = H (t, x)
      rw [_root_.GenLoop.boundary p z hz] }
  exact Quotient.sound K.homotopic_transport

private theorem weakHomotopyEquivalence_iff_of_homotopy {f g : C(A, B)} (H : f.Homotopy g) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  have h₀ : zerothHomotopyMap f = zerothHomotopyMap g := by
    funext a
    induction a with
    | mk x => exact ZerothHomotopy.sound (H.evalAt x)
  refine and_congr (by rw [h₀]) (forall_congr' fun x => forall_congr' fun n => ?_)
  rw [homotopyGroupMap_homotopy H x n]
  exact ((homotopyGroupEquivOfPath (H.evalAt x)).bijective.of_comp_iff' _).symm

/-- A continuous map with a homotopy inverse is a weak homotopy equivalence.
Surjectivity on based groups transports along the path traced by the first homotopy. -/
theorem isWeakHomotopyEquivalence_of_homotopyInverse (f : C(A, B)) (g : C(B, A))
    (H : (g.comp f).Homotopy (ContinuousMap.id A))
    (K : (f.comp g).Homotopy (ContinuousMap.id B)) :
    IsWeakHomotopyEquivalence f := by
  have h := (weakHomotopyEquivalence_iff_of_homotopy H).mpr (isWeakHomotopyEquivalence_id A)
  have k := (weakHomotopyEquivalence_iff_of_homotopy K).mpr (isWeakHomotopyEquivalence_id B)
  constructor
  · have hi := h.1.injective
    have hs := k.1.surjective
    rw [zerothHomotopyMap_comp] at hi hs
    exact ⟨hi.of_comp, hs.of_comp⟩
  · intro x n
    have hi := (h.2 x n).injective
    have hs := (k.2 (f x) n).surjective
    rw [homotopyGroupMap_comp, MonoidHom.coe_comp] at hi hs
    exact ⟨hi.of_comp,
      (homotopyGroupMap_surjective_iff_of_path f (H.evalAt x) n).mp hs.of_comp⟩

end HomotopyInverse

end
end HigherToposTheory
