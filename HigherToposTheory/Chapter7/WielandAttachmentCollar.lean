module

public import HigherToposTheory.Chapter7.WielandAttachmentTopology
import Mathlib.Analysis.Normed.Module.Connected

/-! # An open collar of the bottom sphere

For the coefficient in [HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the height from the attachment gives an open cover by the open cell and
a neighborhood of the bottom sphere. Radial expansion retracts the latter
onto the sphere, including for noninjective attaching maps. -/

@[expose] public section

open Set Metric Topology
open scoped unitInterval

namespace HigherToposTheory.SphereAttachment

noncomputable section

variable (d : C(Sphere, Sphere))

/-- The radial neighborhood of the bottom. -/
def collar : Set (space d) := {w | height d w < 1/2}

theorem isOpen_collar : IsOpen (collar d) := isOpen_lt (height d).continuous continuous_const

theorem collar_union_openCell : collar d ∪ range (openCell d) = univ := by
  apply eq_univ_of_forall
  intro w
  rcases bottom_or_openCell d w with ⟨s, rfl⟩ | ht
  · exact Or.inl (by change height d (bottom d s) < 1/2; rw [height_bottom]; norm_num)
  · exact Or.inr ht

theorem bottom_mem_collar (s : Sphere) : bottom d s ∈ collar d := by
  change height d (bottom d s) < 1/2
  rw [height_bottom]
  norm_num

/-- The actual bottom inclusion with restricted codomain. -/
def bottomInCollar : C(Sphere, collar d) :=
  ⟨fun s ↦ ⟨bottom d s, bottom_mem_collar d s⟩, (bottom d).continuous.subtype_mk _⟩

/-- A globally continuous radial multiplier. The cutoff avoids division by
zero off the collar and leaves the outer normalization unchanged. -/
def radialScale (t : I) (r : ℝ) : ℝ := (1 - t.val) + t.val / max (1/2) r

private theorem denom_pos (r : ℝ) : 0 < max (1/2) r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem scale_nonneg (t : I) (r : ℝ) : 0 ≤ radialScale t r :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (denom_pos r).le)

private theorem radius_bounds (t : I) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    r ≤ radialScale t r * r ∧ radialScale t r * r ≤ 1 := by
  have hm : max (1/2 : ℝ) r ≤ 1 := max_le (by norm_num) h1
  have hl : r ≤ r / max (1/2) r := (le_div_iff₀ (denom_pos r)).2 (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hm)])
  have hu : r / max (1/2) r ≤ 1 := (div_le_iff₀ (denom_pos r)).2 (by simp)
  rw [show radialScale t r * r = (1-t.val)*r + t.val*(r / max (1/2) r) by unfold radialScale; ring]
  constructor
  · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h1),
      mul_nonneg t.property.1 (sub_nonneg.mpr hu)]

/-- Radial motion of a representative, before using the characteristic map. -/
def diskMotion : C(Disk × I, Disk) where
  toFun p := ⟨radialScale p.2 ‖p.1.val‖ • p.1.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg _ _)]
    exact (radius_bounds p.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.1.property)).2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold radialScale
    fun_prop (disch := intro x; exact (denom_pos _).ne')

private theorem diskMotion_boundary (s : Sphere) (t : I) :
    diskMotion (SphereExtendsToBall.sphereInclusion 2 s, t) = SphereExtendsToBall.sphereInclusion 2 s := by
  apply Subtype.ext
  change radialScale t ‖(SphereExtendsToBall.sphereInclusion 2 s).val‖ • _ = _
  rw [SphereExtendsToBall.sphereInclusion_val, mem_sphere_zero_iff_norm.mp s.property]
  unfold radialScale
  rw [max_eq_right (by norm_num : (1/2 : ℝ) ≤ 1), div_one, sub_add_cancel, one_smul]

/-- Glue the entire path at once; boundary representatives remain stationary. -/
def motionPaths : C(space d, C(I, space d)) :=
  AttachmentHomotopy.glue (((ContinuousMap.const' : C(space d, C(I, space d)))).comp (bottom d))
    (((cell d).comp diskMotion).curry) (fun s ↦ ContinuousMap.ext fun t ↦ by
      change bottom d (d s) = cell d (diskMotion (SphereExtendsToBall.sphereInclusion 2 s, t))
      rw [diskMotion_boundary]
      exact AttachmentHomotopy.seam _ _ _)

theorem motionPaths_bottom (s : Sphere) (t : I) : motionPaths d (bottom d s) t = bottom d s :=
  DFunLike.congr_fun (AttachmentHomotopy.glue_l _ _ _ _) t

theorem motionPaths_cell (b : Disk) (t : I) :
    motionPaths d (cell d b) t = cell d (diskMotion (b,t)) :=
  DFunLike.congr_fun (AttachmentHomotopy.glue_r _ _ _ _) t

private theorem diskMotion_zero (b : Disk) : diskMotion (b, 0) = b := by
  apply Subtype.ext
  change radialScale 0 _ • _ = _
  simp [radialScale]

theorem motion_zero (w : space d) : motionPaths d w 0 = w := by
  rcases bottom_or_openCell d w with ⟨s, rfl⟩ | ⟨b, rfl⟩
  · exact motionPaths_bottom d s 0
  · change motionPaths d (cell d (intoDisk b)) 0 = _
    rw [motionPaths_cell, diskMotion_zero]
    rfl

theorem height_motion_le (w : space d) (t : I) :
    height d (motionPaths d w t) ≤ height d w := by
  rcases bottom_or_openCell d w with ⟨s, rfl⟩ | ⟨b, rfl⟩
  · rw [motionPaths_bottom]
  · change height d (motionPaths d (cell d (intoDisk b)) t) ≤ height d (cell d (intoDisk b))
    rw [motionPaths_cell, height_cell, height_cell]
    apply sub_le_sub_left
    change ‖b.val‖ ≤ ‖radialScale t ‖b.val‖ • b.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg _ _)]
    exact (radius_bounds t (norm_nonneg _) (mem_ball_zero_iff.mp b.property).le).1

/-- Direction on the unit sphere of a disk representative in the outer collar. -/
def direction (b : Disk) (hb : 1/2 < ‖b.val‖) : Sphere :=
  ⟨‖b.val‖⁻¹ • b.val, mem_sphere_zero_iff_norm.mpr (by
    have h : 0 < ‖b.val‖ := lt_trans (by norm_num) hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩

theorem diskMotion_one (b : Disk) (hb : 1/2 < ‖b.val‖) :
    diskMotion (b, 1) = SphereExtendsToBall.sphereInclusion 2 (direction b hb) := by
  apply Subtype.ext
  rw [SphereExtendsToBall.sphereInclusion_val]
  change radialScale 1 _ • _ = ‖b.val‖⁻¹ • _
  rw [radialScale, max_eq_right hb.le]
  simp

theorem motion_one_cell (b : Disk) (hb : 1/2 < ‖b.val‖) :
    motionPaths d (cell d b) 1 = bottom d (d (direction b hb)) := by
  rw [motionPaths_cell, diskMotion_one b hb]
  exact (AttachmentHomotopy.seam _ _ _).symm

theorem cell_mem_collar_iff (b : Disk) : cell d b ∈ collar d ↔ 1/2 < ‖b.val‖ := by
  change height d (cell d b) < 1/2 ↔ _
  rw [height_cell]
  constructor <;> intro h <;> linarith

theorem endpoint_mem_range (w : collar d) : motionPaths d w.val 1 ∈ range (bottom d) := by
  obtain ⟨w, hw⟩ := w
  rcases bottom_or_openCell d w with ⟨s, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨s, (motionPaths_bottom d s 1).symm⟩
  · have hb := (cell_mem_collar_iff d (intoDisk b)).mp hw
    exact ⟨_, (motion_one_cell d (intoDisk b) hb).symm⟩

/-- The retraction lands in the original bottom sphere. -/
def retract : C(collar d, Sphere) :=
  ((isClosedEmbedding_bottom d).isEmbedding.toHomeomorph.symm : C(range (bottom d), Sphere)).comp
    ⟨fun w ↦ ⟨motionPaths d w.val 1, endpoint_mem_range d w⟩,
      ((motionPaths d).uncurry.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

theorem bottom_retract (w : collar d) : bottom d (retract d w) = motionPaths d w.val 1 :=
  congrArg Subtype.val ((isClosedEmbedding_bottom d).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨_, endpoint_mem_range d w⟩)

theorem retract_bottom (s : Sphere) : retract d (bottomInCollar d s) = s := by
  apply (isClosedEmbedding_bottom d).injective
  rw [bottom_retract]
  exact motionPaths_bottom d s 1

theorem retract_cell (b : Disk) (hb : 1/2 < ‖b.val‖) :
    retract d ⟨cell d b, (cell_mem_collar_iff d b).mpr hb⟩ = d (direction b hb) := by
  apply (isClosedEmbedding_bottom d).injective
  rw [bottom_retract]
  exact motion_one_cell d b hb

/-- The homotopy from the identity to the section followed after retraction. -/
def collarHomotopy : (ContinuousMap.id (collar d)).Homotopy ((bottomInCollar d).comp (retract d)) where
  toFun z := ⟨motionPaths d z.2.val z.1, lt_of_le_of_lt (height_motion_le d _ _) z.2.property⟩
  continuous_toFun := ((motionPaths d).uncurry.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
  map_zero_left w := Subtype.ext (motion_zero d w.val)
  map_one_left w := Subtype.ext (bottom_retract d w).symm

theorem collarHomotopy_bottom (t : I) (s : Sphere) :
    collarHomotopy d (t, bottomInCollar d s) = bottomInCollar d s :=
  Subtype.ext (motionPaths_bottom d s t)

theorem collarHomotopy_cell (t : I) (b : Disk) (hb : 1/2 < ‖b.val‖) :
    (collarHomotopy d (t, ⟨cell d b, (cell_mem_collar_iff d b).mpr hb⟩)).val =
      cell d (diskMotion (b, t)) := motionPaths_cell d b t

/-- Homotopy equivalence with the actual sphere using its bottom inclusion. -/
def collarEquiv : ContinuousMap.HomotopyEquiv (collar d) Sphere where
  toFun := retract d
  invFun := bottomInCollar d
  left_inv := ⟨(collarHomotopy d).symm⟩
  right_inv := by
    have h : (retract d).comp (bottomInCollar d) = ContinuousMap.id Sphere :=
      ContinuousMap.ext (retract_bottom d)
    rw [h]

/-- The ordinary Euclidean annulus giving coordinates on the overlap. -/
abbrev Annulus := {v : Ambient // 1/2 < ‖v‖ ∧ ‖v‖ < 1}

def annulusInterior (v : Annulus) : Interior := ⟨v.val, mem_ball_zero_iff.mpr v.property.2⟩

theorem annulus_embedding : IsEmbedding annulusInterior := by
  exact IsEmbedding.subtypeVal.of_comp_iff.mp (IsEmbedding.subtypeVal : IsEmbedding (@Subtype.val Ambient _))

theorem range_annulus : range (fun v ↦ openCell d (annulusInterior v)) =
    collar d ∩ range (openCell d) := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(cell_mem_collar_iff d _).mpr v.property.1, mem_range_self _⟩
  · rintro ⟨hw, b, rfl⟩
    exact ⟨⟨b.val, (cell_mem_collar_iff d (intoDisk b)).mp hw, mem_ball_zero_iff.mp b.property⟩, rfl⟩

/-- The characteristic map restricts to a homeomorphism onto the open overlap. -/
def overlapChart : Annulus ≃ₜ ↥(collar d ∩ range (openCell d)) :=
  ((isOpenEmbedding_openCell d).isEmbedding.comp annulus_embedding).toHomeomorph.trans
    (Homeomorph.setCongr (range_annulus d))

theorem overlapChart_val (v : Annulus) :
    (overlapChart d v).val = openCell d (annulusInterior v) := rfl

private theorem norm_radial (s : Sphere) {r : ℝ} (hr : 0 ≤ r) : ‖r • s.val‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp s.property, mul_one]

theorem pathConnectedSpace_annulus : PathConnectedSpace Annulus := by
  let : PathConnectedSpace Sphere := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; decide)) (0 : Ambient) zero_le_one)
  let : PathConnectedSpace (Ioo (1/2 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo _ _).isPathConnected ⟨3/4, by constructor <;> norm_num⟩)
  let f (p : Sphere × Ioo (1/2 : ℝ) 1) : Annulus :=
    ⟨p.2.val • p.1.val, by
      rw [norm_radial p.1 (le_trans (by norm_num) p.2.property.1.le)]
      exact p.2.property⟩
  have hsurj : Function.Surjective f := by
    intro v
    let b : Disk := ⟨v.val, mem_closedBall_zero_iff.mpr v.property.2.le⟩
    refine ⟨(direction b v.property.1, ⟨‖v.val‖, v.property⟩), Subtype.ext ?_⟩
    change ‖v.val‖ • (‖v.val‖⁻¹ • v.val) = v.val
    exact smul_inv_smul₀ (ne_of_gt (lt_trans (by norm_num) v.property.1)) _
  exact hsurj.pathConnectedSpace (by dsimp [f]; fun_prop)

theorem isPathConnected_overlap : IsPathConnected (collar d ∩ range (openCell d)) := by
  let := pathConnectedSpace_annulus
  exact isPathConnected_iff_pathConnectedSpace.mpr (overlapChart d).pathConnectedSpace

theorem isOpen_openCell_range : IsOpen (range (openCell d)) :=
  (isOpenEmbedding_openCell d).isOpen_range

/-- The collar multiplier sends radius `r` to the linear interpolation of `r` and one. -/
theorem diskMotion_norm (b : Disk) (hb : 1/2 < ‖b.val‖) (t : I) :
    ‖(diskMotion (b,t)).val‖ = (1 - t.val) * ‖b.val‖ + t.val := by
  change ‖radialScale t ‖b.val‖ • b.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg _ _), radialScale,
    max_eq_right hb.le, add_mul, div_mul_cancel₀ _ (ne_of_gt (lt_trans (by norm_num) hb))]

theorem collarHomotopy_height (t : I) (b : Disk) (hb : 1/2 < ‖b.val‖) :
    height d (collarHomotopy d (t, ⟨cell d b, (cell_mem_collar_iff d b).mpr hb⟩)).val =
      (1 - t.val) * (1 - ‖b.val‖) := by
  rw [collarHomotopy_cell d t b hb, height_cell, diskMotion_norm b hb]
  ring

end
end HigherToposTheory.SphereAttachment
