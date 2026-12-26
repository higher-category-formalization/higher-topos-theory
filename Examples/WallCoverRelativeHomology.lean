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

end HigherToposTheory.RelativeDiskAttachment
