module

import HigherToposTheory.Chapter5.SingularDiskAttachment
import HigherToposTheory.Chapter5.SimplicialDiskGenerators

/-!
# Two realized intervals attached along their endpoints

Two copies of the identity disk have the same attaching map. The extension on
each new interval is the original disk map.
-/

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private noncomputable def intervalDisks :
    ULift.{u} Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{u} 1)) 1 :=
  fun _ ↦ 𝟙 _

example (x : SSet.toTop.obj (Δ[1] : SSet.{u})) :
    RelativeDiskAttachment.extend intervalDisks
        (RelativeDiskAttachment.cell intervalDisks (ULift.up true) x) = x ∧
    RelativeDiskAttachment.extend intervalDisks
        (RelativeDiskAttachment.cell intervalDisks (ULift.up false) x) = x :=
  ⟨RelativeDiskAttachment.extend_cell intervalDisks (ULift.up true) x,
   RelativeDiskAttachment.extend_cell intervalDisks (ULift.up false) x⟩

example :
    (RelativeDiskAttachment.characteristicSingularPairMap
      intervalDisks (ULift.up true)).right =
      sSetTopAdj.homEquiv _ _ (TopCat.ofHom
        (RelativeDiskAttachment.cell intervalDisks (ULift.up true))) :=
  RelativeDiskAttachment.characteristicSingularPairMap_right intervalDisks (ULift.up true)

example (x : toTop.obj (simplexDiskPair.{u} 1).left) :
    (sSetTopAdj.counit.app _)
        (toTop.map (RelativeDiskAttachment.attachingMap intervalDisks (ULift.up true)) x) = x :=
  ConcreteCategory.congr_hom
    (RelativeDiskAttachment.realize_attachingMap intervalDisks (ULift.up true)) x

example (x : toTop.obj (Δ[1] : SSet.{u})) :
    RelativeDiskAttachment.realizeComparison intervalDisks
        (toTop.map (RelativeDiskAttachment.simplicialCell intervalDisks (ULift.up false)) x) =
      RelativeDiskAttachment.cell intervalDisks (ULift.up false) x :=
  ConcreteCategory.congr_hom
    (RelativeDiskAttachment.realizeComparison_cell intervalDisks (ULift.up false)) x

example :
    RelativeDiskAttachment.simplicialCellPair intervalDisks (ULift.up false) ≫
        RelativeDiskAttachment.singularComparison intervalDisks =
      RelativeDiskAttachment.characteristicSingularPairMap intervalDisks (ULift.up false) :=
  RelativeDiskAttachment.simplicialCellPair_singularComparison intervalDisks (ULift.up false)

example :
    RelativeDiskAttachment.cellNewSimplexEquiv intervalDisks (ULift.up true) ≠
      RelativeDiskAttachment.cellNewSimplexEquiv intervalDisks (ULift.up false) :=
  fun h ↦ Bool.noConfusion (congrArg ULift.down
    ((RelativeDiskAttachment.cellNewSimplexEquiv intervalDisks).injective h))

example (R : AddCommGrpCat.{u}) :
    (simplexDiskPair.{u} 1).normalizedRelativeGenerator R (RelativeDiskAttachment.diskNewSimplex 1) ≫
        (SSetPair.normalizedRelativeMap R
          (RelativeDiskAttachment.simplicialCellPair intervalDisks (ULift.up false))).f 1 =
      (RelativeDiskAttachment.simplicialAttachmentPair intervalDisks).normalizedRelativeGenerator R
        (RelativeDiskAttachment.cellNewSimplex intervalDisks (ULift.up false)) :=
  SSetPair.normalizedRelativeGenerator_map R _ _ _
    (RelativeDiskAttachment.simplicialCellPair_top intervalDisks (ULift.up false))

end HigherToposTheory
