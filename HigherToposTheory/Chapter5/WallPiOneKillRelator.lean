module

public import HigherToposTheory.Chapter5.RelativeDiskAttachment
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Contractible

import HigherToposTheory.Chapter1.RealizedSimplexBoundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Based boundary loops in an actual disk attachment

This is the forward kernel inclusion used for the finite fundamental-group stage of
the Wall converse cited by HTT Remark 5.4.1.6 (printed pp. 422–423).
-/

public section

open CategoryTheory TopCat

universe u

namespace HigherToposTheory.WallBoundary

/-- A loop whose image factors through a contractible space along the given square
maps to the identity. The old basepoint is the image of the chosen boundary point. -/
theorem fundamentalGroupMap_boundary_eq_one {S D Y Z : TopCat.{u}} [ContractibleSpace D]
    {i : Y ⟶ Z} (attaching : S ⟶ Y) (j : S ⟶ D) (disk : D ⟶ Z)
    (comm : attaching ≫ i = j ≫ disk) (b : S) (γ : Path b b) :
    FundamentalGroup.map i.hom (attaching b)
      (FundamentalGroup.fromPath (.mk (γ.map attaching.hom.continuous))) = 1 := by
  have hb : disk (j b) = i (attaching b) := (congrArg (fun f : S ⟶ Z => f b) comm).symm
  have hγ : (γ.map attaching.hom.continuous).map i.hom.continuous =
      ((γ.map j.hom.continuous).map disk.hom.continuous).cast hb.symm hb.symm := by
    ext t
    exact congrArg (fun f : S ⟶ Z => f (γ t)) comm
  have hnull : FundamentalGroup.fromPath (.mk (γ.map j.hom.continuous)) =
      (1 : FundamentalGroup D (j b)) := Subsingleton.elim _ _
  have h := congrArg (FundamentalGroup.mapOfEq disk.hom hb) hnull
  rw [map_one, FundamentalGroup.mapOfEq_apply] at h
  change FundamentalGroup.fromPath
    (.mk ((γ.map attaching.hom.continuous).map i.hom.continuous)) = 1
  rw [hγ]
  exact h

end HigherToposTheory.WallBoundary

namespace HigherToposTheory.RelativeDiskAttachment

open WallBoundary


/-- In the literal realized attachment, the old inclusion kills the based loop
given by the chosen cell's attaching map. -/
theorem fundamentalGroupMap_oldIn_relator_eq_one {Y Z : TopCat.{u}} {f : Y ⟶ Z}
    {J : Type u} {n : ℕ} (disks : J → RealizedRelativeDisk (Arrow.mk f) n)
    (k : J) (b : SSet.toTop.obj (simplexDiskPair.{u} n).left) (γ : Path b b)
    {y : Y} (hb : (disks k).left b = y) :
    FundamentalGroup.map (oldIn disks).hom y
      (FundamentalGroup.mapOfEq (disks k).left.hom hb (FundamentalGroup.fromPath (.mk γ))) = 1 := by
  rw [FundamentalGroup.mapOfEq_apply]
  subst y
  let : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let e : (𝔻 n : TopCat.{u}) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Homeomorph.ulift
  have hD : ContractibleSpace (SSet.toTop.obj (simplexDiskPair.{u} n).right) :=
    ((RealizedSimplex.diskHomeo n).trans e).contractibleSpace
  have comm := Arrow.w (characteristicDisk disks k)
  rw [characteristicDisk_left] at comm
  exact @fundamentalGroupMap_boundary_eq_one _ _ _ _ hD _ (disks k).left
    (SSet.toTop.map (simplexDiskPair n).hom) (characteristicDisk disks k).right comm b γ

end HigherToposTheory.RelativeDiskAttachment
