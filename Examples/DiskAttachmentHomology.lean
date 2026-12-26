module

import HigherToposTheory.Chapter5.DiskAttachmentHomology

/-!
# Two points attached to an empty old stage

The two labelled zero-dimensional disks give distinct characteristic classes
in degree zero of the singular attachment pair.
-/

open CategoryTheory SSet
open HigherToposTheory
open HigherToposTheory.RelativeDiskAttachment

universe u

private noncomputable def pointDisks :
    ULift.{u} Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{u} 0)) 0 :=
  fun _ ↦ 𝟙 _

example :
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    let P := singularSubsetPair (Set.range (oldIn pointDisks))
    let z := (diskTopHomologyIso 0 R).hom (ULift.up 1)
    ∃ b : Module.Basis (ULift.{u} Bool) ℤ (P.homology (C := AddCommGrpCat.{u}) R 0),
      (∀ j, b j = SSetPair.homologyMap (C := AddCommGrpCat.{u})
        (characteristicSingularPairMap pointDisks j) R 0 z) ∧
      b (ULift.up true) ≠ b (ULift.up false) := by
  let X := toTop.obj (simplexDiskPair.{u} 0).left
  let e : X ≃ₜ PosetRealizationGeometry.ConePair.Sphere (ULift.{u} (Fin 0)) :=
    (RealizedSimplex.sphereHomeo.{u} 0).trans (FiniteCWSimplicialModels.euclideanSphereHomeo.{u} 0)
  have : IsEmpty X := ⟨fun x ↦ (FiniteCellAssembly.emptySphere _).false (e x)⟩
  have hX := FiniteCellAssembly.model_initial X
  let orientation := (diskTopHomologyIso 0 (AddCommGrpCat.of (ULift.{u} ℤ))).addCommGroupIsoToAddEquiv
  obtain ⟨b, hb⟩ := exists_basis_integralSingularAttachmentHomology pointDisks hX orientation
  refine ⟨b, hb, fun h ↦ ?_⟩
  have he : (true : Bool) = false := congrArg ULift.down (b.injective h)
  exact Bool.noConfusion he
