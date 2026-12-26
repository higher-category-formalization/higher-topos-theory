module

public import HigherToposTheory.Chapter5.RelativeDiskAttachment
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

import HigherToposTheory.Chapter5.DiskAttachmentFundamentalGroup
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy

/-!
# The based fundamental group of a retargeted Wall stage

For the connected converse of HTT Remark 5.4.1.6, a finite batch of disks of
dimension at least two preserves the fundamental-group isomorphism of a stage
over the original target. A finite simplicial retargeting of the actual
attachment preserves this isomorphism and carries the old homotopy section.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory.WallBoundary

open RelativeDiskAttachment

set_option backward.isDefEq.respectTransparency false in
/-- Retargeting the actual disk attachment into the original target preserves
path-connectedness, the prescribed based fundamental-group bijection, and the
homotopy section obtained by following the old section with the old inclusion
and the inverse of the retargeting equivalence. -/
theorem retargetedDiskAttachment_fundamentalGroup_and_section
    {A X K : SSet.{u}} [PathConnectedSpace (toTop.obj A)] {f : A ⟶ X}
    {J : Type u} [Finite J] {d : ℕ} (hd : 2 ≤ d)
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d)
    (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (attachment disks)) (g : K ⟶ X)
    (hg : (toTop.map g).hom.Homotopic
      ((extend disks ≫ RealizedMappingCylinder.projection f).hom.comp e.toFun))
    (a : toTop.obj A) {x : toTop.obj X} (p : Path (toTop.map f a) x)
    (hf : Function.Bijective (FundamentalGroup.map (toTop.map f).hom a))
    (s : C(toTop.obj X, toTop.obj A))
    (hs : ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)) :
    PathConnectedSpace (toTop.obj K) ∧
      Nonempty (Path (toTop.map g (e.symm (oldIn disks a))) x) ∧
      Function.Bijective (FundamentalGroup.map (toTop.map g).hom (e.symm (oldIn disks a))) ∧
      ((toTop.map g).hom.comp ((e.invFun.comp (oldIn disks).hom).comp s)).Homotopic
        (ContinuousMap.id _) := by
  let i := oldIn disks
  let q := extend disks ≫ RealizedMappingCylinder.projection f
  let cells := actualDiskAttachment disks
  have hfactor : i ≫ q = toTop.map f :=
    (oldIn_comp_extend_assoc disks (RealizedMappingCylinder.projection f)).trans
      (RealizedMappingCylinder.source_comp_projection f)
  have hqπ : Function.Bijective (FundamentalGroup.map q.hom (i a)) := by
    refine fundamentalGroupMap_bijective_of_diskAttachment q cells hd a ∅ ?_ ?_ ?_
    · rw [hfactor]
      exact hf.surjective
    · rw [hfactor, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_eq_bot _ hf.injective
    · simp
  have hjoined (b c : attachment disks) : Joined b c := by
    obtain ⟨b', hb⟩ := DiskAttachment.exists_joined_oldIn cells hd b
    obtain ⟨c', hc⟩ := DiskAttachment.exists_joined_oldIn cells hd c
    exact hb.symm.trans (((PathConnectedSpace.joined (X := toTop.obj A) b' c').map i.hom.continuous).trans hc)
  have hconn : PathConnectedSpace (toTop.obj K) := by
    refine ⟨⟨e.symm (i a)⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((hjoined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  have hinv : ((toTop.map g).hom.comp e.invFun).Homotopic q.hom :=
    (hg.comp (.refl e.invFun)).trans (by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl q.hom).comp e.right_inv)
  have hgπ : Function.Bijective (FundamentalGroup.map (toTop.map g).hom (e.symm (i a))) :=
    (fundamentalGroup_map_bijective_iff_of_homotopic_comp_homotopyEquiv e.symm
      hinv.symm (i a)).mp hqπ
  have hold : (q.hom.comp i.hom).Homotopic (toTop.map f).hom := by
    rw [← TopCat.hom_comp, hfactor]
  have hOld : ((toTop.map g).hom.comp (e.invFun.comp i.hom)).Homotopic (toTop.map f).hom := by
    rw [← ContinuousMap.comp_assoc]
    exact (hinv.comp (.refl i.hom)).trans hold
  refine ⟨hconn, ?_, hgπ, ?_⟩
  · obtain ⟨H⟩ := hOld
    exact ⟨(H.evalAt a).trans p⟩
  · rw [← ContinuousMap.comp_assoc]
    exact (hOld.comp (.refl s)).trans hs

end HigherToposTheory.WallBoundary
