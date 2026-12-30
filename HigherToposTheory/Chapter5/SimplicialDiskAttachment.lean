module

public import HigherToposTheory.Chapter5.RelativeDiskAttachment

import HigherToposTheory.Chapter1.RealizedWhitehead
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# A simplicial presentation of the relative disk attachment

Adjoint the given attaching maps into the singular complex of the old stage.
The resulting simplicial pushout has one simplex for every specified disk map.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

abbrev boundaries (J : Type u) (n : ℕ) :=
  ∐ fun _ : J ↦ (simplexDiskPair.{u} n).left

abbrev simplices (J : Type u) (n : ℕ) :=
  ∐ fun _ : J ↦ (simplexDiskPair.{u} n).right

abbrev boundariesIn (J : Type u) (n : ℕ) : boundaries J n ⟶ simplices J n :=
  Limits.Sigma.map (fun _ : J ↦ (simplexDiskPair.{u} n).hom)

def attachingMap (j : J) : (simplexDiskPair.{u} n).left ⟶ TopCat.toSSet.obj X :=
  sSetTopAdj.homEquiv _ _ (disks j).left

@[reassoc (attr := simp)]
theorem realize_attachingMap (j : J) :
    toTop.map (attachingMap disks j) ≫ sSetTopAdj.counit.app X = (disks j).left := by
  exact (sSetTopAdj.homEquiv_counit (X := (simplexDiskPair n).left) (Y := X) (attachingMap disks j)).symm.trans
    ((sSetTopAdj.homEquiv _ _).symm_apply_apply (disks j).left)

abbrev attachingMaps : boundaries J n ⟶ TopCat.toSSet.obj X :=
  Sigma.desc (attachingMap disks)

abbrev simplicialAttachment : SSet.{u} :=
  pushout (attachingMaps disks) (boundariesIn J n)

abbrev simplicialOldIn : TopCat.toSSet.obj X ⟶ simplicialAttachment disks :=
  pushout.inl _ _

abbrev simplicialSheetsIn : simplices J n ⟶ simplicialAttachment disks :=
  pushout.inr _ _

def simplicialCell (j : J) : (simplexDiskPair.{u} n).right ⟶ simplicialAttachment disks :=
  Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).right) j ≫ simplicialSheetsIn disks

instance : Mono (boundariesIn J n) := by
  infer_instance

instance : Mono (simplicialOldIn disks) := by
  exact (MorphismProperty.monomorphisms SSet.{u}).of_isPushout
    (IsPushout.of_hasPushout (attachingMaps disks) (boundariesIn J n))
    (inferInstance : Mono (boundariesIn J n))

abbrev simplicialAttachmentPair : SSetPair.{u} := .of (simplicialOldIn disks)

/-- The literal inclusion of the labelled disk in the simplicial attachment pair. -/
def simplicialCellPair (j : J) : simplexDiskPair n ⟶ simplicialAttachmentPair disks :=
  SSetPair.homMk (attachingMap disks j) (simplicialCell disks j) (by
    change attachingMap disks j ≫ simplicialOldIn disks =
      (simplexDiskPair n).hom ≫
        (Sigma.ι (fun _ : J ↦ (simplexDiskPair n).right) j ≫ simplicialSheetsIn disks)
    have hj : Sigma.ι (fun _ : J ↦ (simplexDiskPair n).left) j ≫ boundariesIn J n =
        (simplexDiskPair n).hom ≫ Sigma.ι (fun _ : J ↦ (simplexDiskPair n).right) j :=
      Sigma.ι_map _ _
    rw [← Category.assoc, ← hj, Category.assoc, ← pushout.condition, Sigma.ι_comp_desc_assoc])

/-- Evaluation on the singular complex of a space with a finite simplicial model
has a continuous homotopy inverse. -/
theorem counit_he_of_model (hX : FiniteCellAssembly.Model X) :
    AttachmentHomotopy.HE (sSetTopAdj.counit.app X).hom := by
  obtain ⟨K, _, ⟨e⟩⟩ := FiniteCellAssembly.finite_simplicialModel_of_model hX
  let r : X ⟶ toTop.obj K := TopCat.ofHom e.invFun
  let p := sSetTopAdj.counit.app X
  have hr := isWeakHomotopyEquivalence_of_homotopyInverse e.invFun e.toFun
    e.right_inv.some e.left_inv.some
  have hp := singularEvaluationCounit_isWeakHomotopyEquivalence X
  have h := hr.comp hp
  have h' : IsWeakHomotopyEquivalence (p ≫ r).hom := h
  apply AttachmentHomotopy.he_cancel (g := r.hom)
  · exact (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).mpr ⟨e.symm, rfl⟩
  · exact (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).mpr
      ⟨realizedWhitehead (p ≫ r) h', realizedWhitehead_toFun (p ≫ r) h'⟩

end

end HigherToposTheory.RelativeDiskAttachment
