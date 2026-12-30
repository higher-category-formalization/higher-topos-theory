module

import HigherToposTheory.Chapter7.WielandAttachmentCollar

/-! Under a constant attaching map two rays at radius three quarters remain
distinct until the homotopy reaches the boundary, where both hit the bottom. -/

open HigherToposTheory.SphereAttachment Set Metric
open scoped unitInterval

namespace HigherToposTheoryExamples.WielandAttachmentCollar

noncomputable section

private def north : Sphere :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def south : Sphere :=
  ⟨-north.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp north.property])⟩

private abbrev c : C(Sphere, Sphere) := ContinuousMap.const _ north

private theorem scaled_norm (s : Sphere) : ‖(3/4 : ℝ) • s.val‖ = 3/4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (3/4 : ℝ)),
    mem_sphere_zero_iff_norm.mp s.property, mul_one]

private def ray (s : Sphere) : Disk :=
  ⟨(3/4 : ℝ) • s.val, mem_closedBall_zero_iff.mpr (by rw [scaled_norm]; norm_num)⟩

private theorem ray_outer (s : Sphere) : 1/2 < ‖(ray s).val‖ := by
  change 1/2 < ‖(3/4 : ℝ) • s.val‖
  rw [scaled_norm]
  norm_num

private def start (s : Sphere) : collar c :=
  ⟨cell c (ray s), (cell_mem_collar_iff c _).mpr (ray_outer s)⟩

private def radius (t : I) : ℝ := (1-t.val)*(3/4) + t.val

private theorem motion_vector (t : I) (s : Sphere) :
    (diskMotion (ray s,t)).val = radius t • s.val := by
  change radialScale t ‖(3/4 : ℝ) • s.val‖ • ((3/4 : ℝ) • s.val) = _
  rw [scaled_norm, smul_smul, radialScale, max_eq_right (by norm_num : (1/2 : ℝ) ≤ 3/4)]
  congr 1
  unfold radius
  ring

private def beforeSeam (t : I) (ht : t.val < 1) (s : Sphere) : Interior :=
  ⟨(diskMotion (ray s,t)).val, mem_ball_zero_iff.mpr (by
    rw [diskMotion_norm _ (ray_outer s)]
    change (1-t.val)*‖(3/4 : ℝ) • s.val‖ + t.val < 1
    rw [scaled_norm]
    linarith)⟩

private theorem beforeSeam_image (t : I) (ht : t.val < 1) (s : Sphere) :
    (collarHomotopy c (t, start s)).val = openCell c (beforeSeam t ht s) :=
  collarHomotopy_cell c t (ray s) (ray_outer s)

example (t : I) (ht : t.val < 1) :
    collarHomotopy c (t, start north) ≠ collarHomotopy c (t, start south) := by
  intro h
  have hval := congrArg Subtype.val h
  rw [beforeSeam_image t ht north, beforeSeam_image t ht south] at hval
  have hvec := congrArg Subtype.val ((isOpenEmbedding_openCell c).injective hval)
  change (diskMotion (ray north,t)).val = (diskMotion (ray south,t)).val at hvec
  rw [motion_vector, motion_vector] at hvec
  have hr : radius t ≠ 0 := by unfold radius; linarith [t.property.1]
  have hdir := (smul_right_injective _ hr) hvec
  have hcoord := congrArg (fun v : Ambient ↦ v (0 : Fin 3)) hdir
  norm_num [north, south] at hcoord

-- At the midpoint the radius is 7/8 and the collar height is 1/8.
example (s : Sphere) :
    height c (collarHomotopy c (⟨1/2, by constructor <;> norm_num⟩, start s)).val = 1/8 := by
  rw [show start s = ⟨cell c (ray s), (cell_mem_collar_iff c _).mpr (ray_outer s)⟩ from rfl,
    collarHomotopy_height c _ _ (ray_outer s)]
  change (1 - (1/2 : ℝ)) * (1 - ‖(3/4 : ℝ) • s.val‖) = 1/8
  rw [scaled_norm]
  norm_num

example (s : Sphere) : collarHomotopy c (1, start s) = bottomInCollar c north := by
  apply Subtype.ext
  exact motion_one_cell c (ray s) (ray_outer s)

end
end HigherToposTheoryExamples.WielandAttachmentCollar
