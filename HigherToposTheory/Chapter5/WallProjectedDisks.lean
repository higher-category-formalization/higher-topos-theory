module

public import HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
public import HigherToposTheory.Chapter5.RealizedRelativeDisk

import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.RealizedRelativeDisk
import all HigherToposTheory.Chapter5.SimplicialMappingTelescope

/-!
# Lifted relative disks over the original map

The realized disk in the actual cover of the mapping-cylinder pair descends
to a disk over the original map. Its attaching map is the projection of its
specified boundary lift.
-/

public section

open CategoryTheory SSet
open HigherToposTheory.simplicialCover

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

private def realizePairMap {P Q : SSetPair.{u}} (g : P ⟶ Q) :
    realizedPairArrow P ⟶ realizedPairArrow Q :=
  Arrow.homMk (toTop.map g.left) (toTop.map g.right) (by
    change toTop.map g.left ≫ toTop.map Q.hom = toTop.map P.hom ≫ toTop.map g.right
    rw [← Functor.map_comp, ← Functor.map_comp, MorphismProperty.Arrow.w])

variable {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X) (α : X ⟶ BG G)

/-- The actual cover projection of the original mapping-cylinder pair. -/
def liftedCylinderProjection : liftedMappingCylinderPair f α ⟶ mappingCylinderPair f :=
  SSetPair.homMk (projection (f ≫ α)) (projection (cylProj f ≫ α))
    (mapOver_projection (cylLeft f) (cylinderLeft_over f α)).symm

/-- The projection written in the cylinder coordinates of the lifted map. -/
def liftedMapCylinderProjection :
    mappingCylinderPair (map f α) ⟶ mappingCylinderPair f :=
  SSetPair.homMk (projection (f ≫ α)) (mappingCylinderProjection f α)
    (cylLeft_mappingCylinderProjection f α).symm

/-- In lifted-map cylinder coordinates the same projection is the checked cylinder map. -/
theorem liftedCylinderProjection_eq :
    liftedCylinderProjection f α =
      (mappingCylinderPairIso f α).hom ≫ liftedMapCylinderProjection f α := by
  apply MorphismProperty.Arrow.Hom.ext
  · exact (Category.id_comp _).symm
  · exact (mappingCylinderIso_projection f α).symm

/-- Project a disk and its specified boundary from the actual lifted pair to the
original map, keeping its dimension. -/
def projectLiftedDisk {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair f α)) d) :
    RealizedRelativeDisk (Arrow.mk (toTop.map f)) d :=
  RealizedRelativeDisk.project (q ≫ realizePairMap (liftedCylinderProjection f α))

@[simp]
theorem projectLiftedDisk_left {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair f α)) d) :
    (projectLiftedDisk f α q).left = q.left ≫ toTop.map (liftedCylinderProjection f α).left :=
  RealizedRelativeDisk.project_left (q ≫ realizePairMap (liftedCylinderProjection f α))

@[simp]
theorem projectLiftedDisk_right {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair f α)) d) :
    (projectLiftedDisk f α q).right =
      q.right ≫ toTop.map (liftedCylinderProjection f α).right ≫
        RealizedMappingCylinder.projection f := by
  rw [projectLiftedDisk, RealizedRelativeDisk.project_right]
  exact Category.assoc _ _ _

end

end HigherToposTheory.WallBoundary
