module

import HigherToposTheory.Chapter5.WallRelatorDisk
import HigherToposTheory.Chapter1.RealizedIntervalGrid

open CategoryTheory HigherToposTheory
open HigherToposTheory.WallRelatorDisk
open scoped Topology unitInterval

namespace WallRelatorDiskMoving

noncomputable section

private abbrev interval := RealizedGrid.intervalGrid.{1} 0

private def point (t : I) : SSet.toTop.obj interval :=
  (RealizedGrid.intervalHomeomorph.{1} 0).symm t

private def cross : Path (point 0) (point 1) where
  toFun := point
  continuous_toFun := (RealizedGrid.intervalHomeomorph.{1} 0).symm.continuous
  source' := rfl
  target' := rfl

private def thereAndBack : Path (point 0) (point 0) := cross.trans cross.symm

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem thereAndBack_half : thereAndBack half = point 1 := by
  rw [thereAndBack, Path.trans_apply, dite_eq_left (show (half : ℝ) ≤ 1 / 2 from le_rfl)]
  have ht : (⟨2 * (half : ℝ), by constructor <;> norm_num [half]⟩ : I) = 1 := by
    apply Subtype.ext
    norm_num [half]
  exact (congrArg cross ht).trans cross.target

private def mappedNullhomotopy :
    (thereAndBack.map (SSet.toTop.map (𝟙 interval)).hom.continuous).Homotopy
      (Path.refl (SSet.toTop.map (𝟙 interval) (point 0))) := by
  have H := (Path.Homotopy.reflTransSymm cross).symm.map (SSet.toTop.map (𝟙 interval)).hom
  have hconst : (Path.refl (point 0)).map (SSet.toTop.map (𝟙 interval)).hom.continuous =
      Path.refl (SSet.toTop.map (𝟙 interval) (point 0)) := by ext t; rfl
  exact H.cast rfl hconst

private def disk :=
  ofNullhomotopy (𝟙 interval) thereAndBack mappedNullhomotopy

private def boundarySample (t : I) : SSet.toTop.obj (simplexDiskPair.{1} 2).left :=
  (CubeSimplexOrientation.cubeToSimplexPairIso 2).hom.left
    (ULift.up ⟨![t, 0], ⟨1, Or.inl rfl⟩⟩)

/-- The actual realized disk has distinct attaching values at two points of its bottom edge. -/
theorem movingAttachingMap : disk.left (boundarySample 0) ≠ disk.left (boundarySample half) := by
  have h₀ : disk.left (boundarySample 0) = point 0 :=
    (ofNullhomotopy_bottom (𝟙 interval) thereAndBack mappedNullhomotopy 0).trans thereAndBack.source
  have h₁ : disk.left (boundarySample half) = point 1 :=
    (ofNullhomotopy_bottom (𝟙 interval) thereAndBack mappedNullhomotopy half).trans thereAndBack_half
  rw [h₀, h₁]
  exact fun h ↦ zero_ne_one ((RealizedGrid.intervalHomeomorph.{1} 0).symm.injective h)

end

end WallRelatorDiskMoving
