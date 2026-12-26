module

import all HigherToposTheory.Chapter5.WallProjectedDisks
import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.RealizedRelativeDisk
import all HigherToposTheory.Chapter5.SimplicialMappingTelescope

/-!
A lifted time-zero edge over the identity of the interval projects to a disk
that still traverses the interval.
-/

open CategoryTheory SSet
open HigherToposTheory.simplicialCover HigherToposTheory.WallBoundary
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples.WallProjectedDisks

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]

private def classifier : interval ⟶ BG PUnit :=
  SSet.const (nerveEquiv.symm (SingleObj.star PUnit))

private def edge : interval ⟶ simplicialCover (𝟙 interval ≫ classifier) where
  app _ := TypeCat.ofHom fun s ↦ (s, 1)
  naturality _ _ _ := by
    ext s
    exact Prod.ext rfl (Subsingleton.elim _ _)

private def disk :
    RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair (𝟙 interval) classifier)) 1 :=
  let P := liftedMappingCylinderPair (𝟙 interval) classifier
  Arrow.homMk (toTop.map ((simplexDiskPair 1).hom ≫ edge)) (toTop.map (edge ≫ P.hom)) (by
    change toTop.map ((simplexDiskPair 1).hom ≫ edge) ≫ toTop.map P.hom =
      toTop.map (simplexDiskPair 1).hom ≫ toTop.map (edge ≫ P.hom)
    calc
      _ = toTop.map (((simplexDiskPair 1).hom ≫ edge) ≫ P.hom) :=
        (toTop.map_comp _ _).symm
      _ = toTop.map ((simplexDiskPair 1).hom ≫ (edge ≫ P.hom)) :=
        toTop.congr_map (Category.assoc _ _ _)
      _ = _ := toTop.map_comp _ _)

private theorem projected_disk_right :
    (projectLiftedDisk (𝟙 interval) classifier disk).right = 𝟙 _ := by
  rw [projectLiftedDisk_right]
  let f : interval ⟶ interval := 𝟙 interval
  change toTop.map (edge ≫ mapOver (cylLeft f) (cylinderLeft_over f classifier)) ≫
    toTop.map (projection (cylProj f ≫ classifier)) ≫ toTop.map (cylProj f) = 𝟙 _
  have hEdge : edge ≫ projection (f ≫ classifier) = 𝟙 interval := rfl
  simp only [← Functor.map_comp, Category.assoc, mapOver_projection_assoc, cylLeft_comp_proj]
  rw [Category.comp_id, hEdge]
  exact toTop.map_id interval

/-- The projected characteristic map takes distinct values at the two endpoints. -/
theorem projected_disk_moves :
    let e := SSet.stdSimplex.toTopObjIsoI.{0}
    let q := projectLiftedDisk (𝟙 interval) classifier disk
    q.right (e.inv 0) ≠ q.right (e.inv 1) := by
  dsimp only
  rw [projected_disk_right]
  intro h
  let e := SSet.stdSimplex.toTopObjIsoI.{0}
  have h' : e.inv 0 = e.inv 1 := h
  have h₀ : e.hom (e.inv 0) = 0 := ConcreteCategory.congr_hom e.inv_hom_id _
  have h₁ : e.hom (e.inv 1) = 1 := ConcreteCategory.congr_hom e.inv_hom_id _
  have hEnds : (0 : TopCat.I.{0}) = 1 :=
    h₀.symm.trans ((congrArg (fun x ↦ e.hom x) h').trans h₁)
  have hInterval : (0 : unitInterval) = 1 := by
    simpa only [TopCat.I.homeomorph_zero, TopCat.I.homeomorph_one] using
      congrArg TopCat.I.homeomorph hEnds
  exact zero_ne_one hInterval

end

end HigherToposTheory.Examples.WallProjectedDisks
