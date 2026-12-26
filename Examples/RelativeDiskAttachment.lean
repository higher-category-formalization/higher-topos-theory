module

import HigherToposTheory.Chapter5.SingularDiskAttachment
import HigherToposTheory.Chapter5.SimplicialDiskGenerators
import HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology
import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Two realized intervals attached along their endpoints

Two copies of the identity disk have the same attaching map. The extension on
each new interval is the original disk map.
-/

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open RelativeDiskAttachment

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

/-- Reattaching the two characteristic intervals kills the relative degree-one
group of the old endpoint stage in the new cylinder pair. -/
example :
    let disks := fun j ↦ RelativeDiskAttachment.characteristicDisk intervalDisks.{u} j
    let P := mappingCylinderPair (TopCat.toSSet.map (RelativeDiskAttachment.extend disks))
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    IsZero (P.homology R 0) ∧ IsZero (P.homology R 1) := by
  let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  let disks := fun j ↦ characteristicDisk intervalDisks.{u} j
  have hX : FiniteCellAssembly.Model (toTop.obj (simplexDiskPair.{u} 1).left) := by
    let A := (SSet.boundary.{u} 1).toSSet
    exact @FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex
      (toTop.obj A) (realizationCW A) (finite_realizationCWCells A)
  have h0 := isIso_homologyMap_oldImagePairComparison intervalDisks R 0
  have hz : IsZero ((singularPairOfMono (oldIn intervalDisks)).homology R 0) :=
    (isZero_singularAttachmentHomology intervalDisks hX R 0 (by decide)).of_iso
      (asIso (SSetPair.homologyMap (oldImagePairComparison intervalDisks) R 0))
  refine ⟨isZero_mappingCylinderHomology_of_attachment_of_lt disks hX R 0 (by decide) hz, ?_⟩
  let orientation := (diskTopHomologyIso 1 R).addCommGroupIsoToAddEquiv
  obtain ⟨b, hb⟩ := exists_basis_integralSingularAttachmentHomology intervalDisks hX orientation
  let q := SSetPair.homologyMap (oldImagePairComparison intervalDisks.{u}) R 1
  have hq : IsIso q := isIso_homologyMap_oldImagePairComparison intervalDisks.{u} R 1
  let e := (asIso q).addCommGroupIsoToAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := inferInstance)
  let b' := b.map e.symm
  have he (j : ULift.{u} Bool) : b' j =
      SSetPair.homologyMap (singularDiskMap (disks j)) R 1 (orientation (ULift.up 1)) := by
    apply e.injective
    change e (e.symm (b j)) = _
    rw [e.apply_symm_apply, hb]
    change _ = q (SSetPair.homologyMap (singularDiskMap (disks j)) R 1 (orientation (ULift.up 1)))
    rw [← ConcreteCategory.comp_apply, ← SSetPair.homologyMap_comp,
      singularDiskMap_characteristic_oldImage]
  change IsZero ((mappingCylinderPair (TopCat.toSSet.map (extend disks))).homology R 1)
  apply isZero_integralMappingCylinderHomology_of_attachment (m := 0) disks hX (orientation (ULift.up 1))
  rw [show Set.range (fun j ↦
    SSetPair.homologyMap (C := AddCommGrpCat.{u}) (singularDiskMap (disks j)) R 1
      (orientation (ULift.up 1))) = Set.range b' from congrArg Set.range (funext fun j ↦ (he j).symm)]
  exact b'.span_eq

end HigherToposTheory
