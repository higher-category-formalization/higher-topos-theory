module

import HigherToposTheory.Chapter7.WielandAttachmentCW

/-! For an attachment constant at the antipode of the zero-cell, the
entire three-cell boundary lands in the open two-cell. -/

open HigherToposTheory HigherToposTheory.SphereAttachment
open HigherToposTheory.SphereAttachmentCW Set Metric Topology

namespace HigherToposTheoryExamples.WielandAttachmentCW

noncomputable section

private def antipode : Sphere :=
  ⟨-pole.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp pole.property])⟩

private theorem antipode_ne : antipode ≠ pole := by
  intro h
  have hz : pole.val = 0 := by
    ext i
    have hh := congrArg (fun s : Sphere ↦ s.val i) h
    change -pole.val i = pole.val i at hh
    change pole.val i = 0
    linarith
  have hn := mem_sphere_zero_iff_norm.mp pole.property
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

private abbrev d : C(Sphere, Sphere) := ContinuousMap.const _ antipode

example : letI := structureOn d
    ∀ s : Sphere, (structureOn d).map 3 (indexEquiv d 3 .solid) (classicalCWDiskChart 3 s.val) ∈
      RelCWComplex.openCell (C := (univ : Set (space d))) 2 (indexEquiv d 2 .face) := by
  intro s
  rw [solid_apply_boundary, open_face]
  exact ⟨mem_range_self _, fun h ↦ antipode_ne ((isClosedEmbedding_bottom d).injective h)⟩

end
end HigherToposTheoryExamples.WielandAttachmentCW
