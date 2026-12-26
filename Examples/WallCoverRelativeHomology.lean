module

import HigherToposTheory.Chapter5.WallCoverRelativeHomology

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeDiskAttachment

private noncomputable def disks :
    Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{0} 2)) 2 :=
  fun _ ↦ 𝟙 _

private abbrev Deck := Multiplicative ℤ

private noncomputable def α : simplicialAttachment disks ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

example : liftedAttachmentCellClass disks α false ≠ liftedAttachmentCellClass disks α true := by
  obtain ⟨basis, hb⟩ := exists_basis_liftedAttachmentHomology disks α
  rw [← hb false, ← hb true]
  exact fun h ↦ Bool.false_ne_true (basis.injective h)

example :
    let e := coverNormalizedRelativeIntegralHomologyIso (simplicialAttachmentPair disks) α 2
    e.hom (liftedAttachmentCellClass disks α false) ≠
      e.hom (liftedAttachmentCellClass disks α true) := by
  dsimp only
  intro h
  have h' := (coverNormalizedRelativeIntegralHomologyIso
    (simplicialAttachmentPair disks) α 2).addCommGroupIsoToAddEquiv.injective h
  obtain ⟨basis, hb⟩ := exists_basis_liftedAttachmentHomology disks α
  exact Bool.false_ne_true (basis.injective ((hb false).trans (h'.trans (hb true).symm)))

end HigherToposTheory.RelativeDiskAttachment
