module

public import HigherToposTheory.Chapter5.SimplicialDiskAttachment

import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# The comparison of the simplicial and topological disk attachments

Realization preserves the attachment pushout. Changing its old skeleton by
singular evaluation is a homotopy equivalence for the finite-model stages and
preserves the characteristic maps.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.RelativeDiskAttachment

open AttachmentHomotopy FiniteCellAssembly FiniteCWSimplicialModels

noncomputable section

private def realizeSigmaIso {J : Type u} (A : J → SSet.{u}) :
    toTop.obj (∐ A) ≅ TopCat.of (Σ j, toTop.obj (A j)) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit toTop A (Sigma.ι A) (coproductIsCoproduct A))
    (TopCat.sigmaCofanIsColimit _)

@[reassoc]
private theorem realizeSigmaIso_ι {J : Type u} (A : J → SSet.{u}) (j : J) :
    toTop.map (Sigma.ι A j) ≫ (realizeSigmaIso A).hom =
      TopCat.sigmaι (fun j ↦ toTop.obj (A j)) j :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit toTop A (Sigma.ι A) (coproductIsCoproduct A))
    (TopCat.sigmaCofanIsColimit _) ⟨j⟩

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

private abbrev realizedAttaching (j : J) := (toTop.map (attachingMap disks j)).hom

private abbrev diskInclusion : C((Σ _ : J, toTop.obj (simplexDiskPair.{u} n).left),
    (Σ _ : J, toTop.obj (simplexDiskPair.{u} n).right)) :=
  FiniteFamily.sigInc (inclusion n)

private abbrev realizedSheetsIn : TopCat.of (Σ _ : J, toTop.obj (simplexDiskPair.{u} n).right) ⟶
    toTop.obj (simplicialAttachment disks) :=
  (realizeSigmaIso (fun _ : J ↦ (simplexDiskPair n).right)).inv ≫
    toTop.map (simplicialSheetsIn disks)

private theorem realizedPushout :
    IsPushout (TopCat.ofHom (FiniteFamily.sigMap (realizedAttaching disks)))
      (TopCat.ofHom (diskInclusion (J := J) (n := n)))
      (toTop.map (simplicialOldIn disks)) (realizedSheetsIn disks) := by
  let h := (IsPushout.of_hasPushout (attachingMaps disks) (boundariesIn J n)).map toTop
  let eL := realizeSigmaIso (fun _ : J ↦ (simplexDiskPair n).left)
  let eR := realizeSigmaIso (fun _ : J ↦ (simplexDiskPair n).right)
  refine h.of_iso eL (Iso.refl _) eR (Iso.refl _) ?_ ?_ (by simp) ?_
  · apply (isColimitCofanMkObjOfIsColimit toTop _ (Sigma.ι _) (coproductIsCoproduct _)).hom_ext
    rintro ⟨j⟩
    change toTop.map (Sigma.ι _ j) ≫ toTop.map (attachingMaps disks) ≫ 𝟙 _ =
      toTop.map (Sigma.ι _ j) ≫ eL.hom ≫
        TopCat.ofHom (FiniteFamily.sigMap (realizedAttaching disks))
    rw [Category.comp_id, ← Functor.map_comp, Sigma.ι_comp_desc, realizeSigmaIso_ι_assoc]
    rfl
  · apply (isColimitCofanMkObjOfIsColimit toTop _ (Sigma.ι _) (coproductIsCoproduct _)).hom_ext
    rintro ⟨j⟩
    change toTop.map (Sigma.ι _ j) ≫ toTop.map (boundariesIn J n) ≫ eR.hom =
      toTop.map (Sigma.ι _ j) ≫ eL.hom ≫ TopCat.ofHom diskInclusion
    rw [← Functor.map_comp_assoc]
    have hj : Sigma.ι (fun _ : J ↦ (simplexDiskPair n).left) j ≫ boundariesIn J n =
        (simplexDiskPair n).hom ≫ Sigma.ι (fun _ : J ↦ (simplexDiskPair n).right) j :=
      Sigma.ι_map _ _
    rw [hj, Functor.map_comp, Category.assoc, realizeSigmaIso_ι, realizeSigmaIso_ι_assoc]
    rfl
  · simp [realizedSheetsIn, eR]

private theorem hep_inclusion : HEP (inclusion.{u} n) := by
  let a : toTop.obj ((𝟭 SSet).obj (simplexDiskPair.{u} n).left) ≃ₜ _ :=
    (RealizedSimplex.sphereHomeo.{u} n).trans
      (FiniteCWSimplicialModels.euclideanSphereHomeo.{u} n)
  let b : toTop.obj ((𝟭 SSet).obj (simplexDiskPair.{u} n).right) ≃ₜ _ :=
    (RealizedSimplex.diskHomeo.{u} n).trans
      (FiniteCWSimplicialModels.euclideanDiskHomeo.{u} n)
  have hab (x) : b (inclusion n x) = sphInc (a x) := by
    change FiniteCWSimplicialModels.euclideanDiskHomeo n
      (RealizedSimplex.diskHomeo n (toTop.map (boundary n).ι x)) = _
    rw [show RealizedSimplex.diskHomeo.{u} n (toTop.map (boundary n).ι x) =
      TopCat.diskBoundaryInclusion n (RealizedSimplex.sphereHomeo.{u} n x) from
      ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square n) x]
    exact FiniteCWSimplicialModels.euclideanPair_comm n _
  intro T g h hh
  obtain ⟨G, G₀, G₁⟩ := lInfSphere_hep (ULift.{u} (Fin n)) T
    (g.comp ⟨b.symm, b.symm.continuous⟩)
    (h.comp ((ContinuousMap.id I).prodMap ⟨a.symm, a.symm.continuous⟩)) (by
      intro x
      change h (0, a.symm x) = g (b.symm (sphInc x))
      have hx := hab (a.symm x)
      rw [a.apply_symm_apply] at hx
      rw [hh, ← hx, b.symm_apply_apply])
  refine ⟨G.comp ((ContinuousMap.id I).prodMap ⟨b, b.continuous⟩), ?_, ?_⟩
  · intro x
    have h₀ := G₀ (b x)
    change G (0, b x) = g (b.symm (b x)) at h₀
    change G (0, b x) = g x
    rwa [b.symm_apply_apply] at h₀
  · intro t x
    have h₁ := G₁ t (a x)
    change G (t, sphInc (a x)) = h (t, a.symm (a x)) at h₁
    change G (t, b (inclusion n x)) = h (t, x)
    rwa [← hab, a.symm_apply_apply] at h₁

private theorem hep_diskInclusion : HEP (diskInclusion (J := J) (n := n)) := by
  intro T g h hh
  have hex (j : J) := hep_inclusion (n := n) T
    (g.comp (ContinuousMap.sigmaMk (X := fun _ : J ↦ toTop.obj (simplexDiskPair n).right) j))
    (h.comp ((ContinuousMap.id I).prodMap
      (ContinuousMap.sigmaMk (X := fun _ : J ↦ toTop.obj (simplexDiskPair n).left) j)))
    (fun x ↦ hh ⟨j, x⟩)
  choose G G₀ G₁ using hex
  let e := (Homeomorph.prodComm I (Σ _ : J, toTop.obj (simplexDiskPair n).right)).trans
    Homeomorph.sigmaProdDistrib
  refine ⟨⟨fun p ↦ G p.2.1 (p.1, p.2.2), ?_⟩, ?_, ?_⟩
  · have hc : Continuous (fun z : Σ _ : J, (toTop.obj (simplexDiskPair n).right : Type u) × I ↦
        G z.1 (z.2.2, z.2.1)) := continuous_sigma fun j ↦
          (G j).continuous.comp continuous_swap
    exact hc.comp e.continuous
  · rintro ⟨j, x⟩
    exact G₀ j x
  · rintro t ⟨j, x⟩
    exact G₁ j t x

private theorem counit_attaching :
    (sSetTopAdj.counit.app X).hom.comp (FiniteFamily.sigMap (realizedAttaching disks)) =
      FiniteFamily.sigMap (fun j ↦ (disks j).left.hom) := by
  ext ⟨j, x⟩
  exact ConcreteCategory.congr_hom (realize_attachingMap disks j) x

private def attachmentBase {A B U V : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace U] [TopologicalSpace V] (i : C(A, B)) (a : C(A, U)) (p : C(U, V))
    (g : C(A, V)) (hg : p.comp a = g) : C(PO i a, PO i g) :=
  glue ((left i g).comp p) (right i g) (fun x ↦ by
    change left i g ((p.comp a) x) = _
    rw [hg]
    exact seam i g x)

private theorem attachmentBase_he {A B U V : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace U] [TopologicalSpace V] (i : C(A, B)) (a : C(A, U)) (p : C(U, V))
    (g : C(A, V)) (hg : p.comp a = g) (hi : HEP i) (hp : HE p) :
    HE (attachmentBase i a p g hg) := by
  subst g
  exact changeSkeleton i a p hp hi

/-- The realization comparison is evaluation on the old stage and identity on the disks. -/
def realizeComparison : toTop.obj (simplicialAttachment disks) ⟶ attachment disks :=
  (realizedPushout disks).isoPushout.hom ≫ TopCat.ofHom
    (attachmentBase diskInclusion _ _ _ (counit_attaching disks))

@[reassoc]
theorem realizeComparison_old :
    toTop.map (simplicialOldIn disks) ≫ realizeComparison disks =
      sSetTopAdj.counit.app X ≫ oldIn disks := by
  rw [realizeComparison, (realizedPushout disks).inl_isoPushout_hom_assoc]
  apply ConcreteCategory.hom_ext
  intro x
  exact glue_l _ _ _ x

@[reassoc]
theorem realizeComparison_cell (j : J) :
    toTop.map (simplicialCell disks j) ≫ realizeComparison disks = TopCat.ofHom (cell disks j) := by
  have hj : toTop.map (simplicialCell disks j) =
      TopCat.sigmaι (fun _ : J ↦ toTop.obj (simplexDiskPair n).right) j ≫
        realizedSheetsIn disks := by
    dsimp [simplicialCell, realizedSheetsIn]
    rw [Functor.map_comp, ← realizeSigmaIso_ι_assoc, Iso.hom_inv_id_assoc]
  rw [hj, Category.assoc, realizeComparison, (realizedPushout disks).inr_isoPushout_hom_assoc]
  apply ConcreteCategory.hom_ext
  intro x
  exact glue_r _ _ _ (⟨j, x⟩ : Σ _ : J, toTop.obj (simplexDiskPair n).right)

theorem realizeComparison_he (hX : Model X) : HE (realizeComparison disks).hom := by
  rw [realizeComparison, TopCat.hom_comp]
  apply he_comp
  · exact (he_iff_nonempty_homotopyEquiv _).mpr
      ⟨(TopCat.homeoOfIso (realizedPushout disks).isoPushout).toHomotopyEquiv, rfl⟩
  · exact attachmentBase_he _ _ _ _ (counit_attaching disks) hep_diskInclusion
      (counit_he_of_model hX)

end

end HigherToposTheory.RelativeDiskAttachment
