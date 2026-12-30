import HigherToposTheory

open HigherToposTheory.RelativeDiskAttachment

example : List Lean.Name :=
  [``liftedAttachmentStalkIso, ``liftedAttachmentStalkIso_hom_f, ``liftedAttachmentStalkIso_generator,
    ``liftedAttachmentCellLift, ``liftedAttachmentCellLift_comp_projection,
    ``liftedAttachmentFiniteFreeModel]
