module

import HigherToposTheory.Chapter7.WielandAttachmentTopology

/-! A constant attaching map identifies antipodal boundary points. The same
characteristic map is still injective on the open three-ball. -/

open HigherToposTheory.SphereAttachment
open Set Metric

namespace HigherToposTheoryExamples.WielandAttachmentTopology

noncomputable section

private def north : Sphere :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def south : Sphere :=
  ⟨-north.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp north.property])⟩

private abbrev c : C(Sphere, Sphere) := ContinuousMap.const _ north

-- Distinct points in the actual closed disk are glued to the same point.
example : ∃ a b : Disk, a ≠ b ∧ cell c a = cell c b := by
  let i := HigherToposTheory.SphereExtendsToBall.sphereInclusion 2
  refine ⟨i north, i south, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun t : Disk ↦ t.val (0 : Fin 3)) h
    change (i north).val 0 = (i south).val 0 at hv
    norm_num [i, north, south] at hv
  · exact (HigherToposTheory.AttachmentHomotopy.seam i c north).symm.trans
      (HigherToposTheory.AttachmentHomotopy.seam i c south)

-- For this very attachment, equality of two points in the open cell
-- recovers equality of their original Euclidean coordinates.
example (x y : Interior) : cell c (intoDisk x) = cell c (intoDisk y) ↔ x.val = y.val := by
  exact (isOpenEmbedding_openCell c).injective.eq_iff.trans Subtype.ext_iff

end
end HigherToposTheoryExamples.WielandAttachmentTopology
