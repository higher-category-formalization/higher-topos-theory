module

public import HigherToposTheory.Chapter5.RealizedMappingCylinder

/-!
# Realized relative disks

A disk in a topological pair is a map from the realized standard simplex
together with a strict lift of its boundary to the source of the pair.
Projection of a disk in a realized mapping cylinder gives the maps needed
to attach a cell and extend the original map.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A standard simplicial disk with its boundary. -/
abbrev simplexDiskPair (n : ℕ) : SSetPair.{u} :=
  (SSet.boundary.{u} n).pair

/-- The realized inclusion of a simplicial pair, as an object of the arrow category. -/
abbrev realizedPairArrow (P : SSetPair.{u}) : Arrow TopCat.{u} :=
  Arrow.mk (SSet.toTop.map P.hom)

/-- A continuous disk with a specified lift of its boundary along the target arrow. -/
abbrev RealizedRelativeDisk (j : Arrow TopCat.{u}) (n : ℕ) :=
  realizedPairArrow (simplexDiskPair.{u} n) ⟶ j

namespace RealizedRelativeDisk

/-- The adjoints of the disk and its boundary give a map into the singular pair. -/
def adjoint {P : SSetPair.{u}} {n : ℕ} (q : RealizedRelativeDisk (realizedPairArrow P) n) :
    simplexDiskPair n ⟶ realizationSingularPair.obj P := by
  refine SSetPair.homMk (sSetTopAdj.homEquiv _ _ q.left) (sSetTopAdj.homEquiv _ _ q.right) ?_
  change sSetTopAdj.homEquiv _ _ q.left ≫ TopCat.toSSet.map (SSet.toTop.map P.hom) =
    (simplexDiskPair n).hom ≫ sSetTopAdj.homEquiv _ _ q.right
  exact (sSetTopAdj.homEquiv_naturality_left_square (simplexDiskPair n).hom q.right q.left
    (SSet.toTop.map P.hom) (Arrow.w q).symm).symm

@[simp]
theorem adjoint_left {P : SSetPair.{u}} {n : ℕ} (q : RealizedRelativeDisk (realizedPairArrow P) n) :
    q.adjoint.left = sSetTopAdj.homEquiv _ _ q.left := by
  unfold adjoint
  rfl

@[simp]
theorem adjoint_right {P : SSetPair.{u}} {n : ℕ} (q : RealizedRelativeDisk (realizedPairArrow P) n) :
    q.adjoint.right = sSetTopAdj.homEquiv _ _ q.right := by
  unfold adjoint
  rfl

/-- Project the disk to the original target, keeping its attaching map into the original source. -/
def project {A B : SSet.{u}} {f : A ⟶ B} {n : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    RealizedRelativeDisk (Arrow.mk (SSet.toTop.map f)) n :=
  q ≫ Arrow.homMk (𝟙 _) (RealizedMappingCylinder.projection f) (by
    change 𝟙 (SSet.toTop.obj A) ≫ SSet.toTop.map f =
      RealizedMappingCylinder.source f ≫ RealizedMappingCylinder.projection f
    rw [Category.id_comp]
    exact (RealizedMappingCylinder.source_comp_projection f).symm)

@[simp]
theorem project_left {A B : SSet.{u}} {f : A ⟶ B} {n : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    q.project.left = q.left := by
  unfold project
  exact Category.comp_id q.left

@[simp]
theorem project_right {A B : SSet.{u}} {f : A ⟶ B} {n : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    q.project.right = q.right ≫ RealizedMappingCylinder.projection f := by
  unfold project
  rfl

/-- The projected disk restricts strictly to the original map composed with the given boundary. -/
@[reassoc]
theorem projected_boundary {A B : SSet.{u}} {f : A ⟶ B} {n : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    SSet.toTop.map (simplexDiskPair n).hom ≫ q.right ≫ RealizedMappingCylinder.projection f =
      q.left ≫ SSet.toTop.map f := by
  let b : SSet.toTop.obj (simplexDiskPair.{u} n).left ⟶ SSet.toTop.obj A := q.left
  let d : SSet.toTop.obj (simplexDiskPair.{u} n).right ⟶
      SSet.toTop.obj (mappingCylinder f) := q.right
  have h : SSet.toTop.map (simplexDiskPair n).hom ≫ d =
      b ≫ RealizedMappingCylinder.source f := (Arrow.w q).symm
  change SSet.toTop.map (simplexDiskPair n).hom ≫ d ≫ RealizedMappingCylinder.projection f =
    b ≫ SSet.toTop.map f
  rw [← Category.assoc, h, Category.assoc, RealizedMappingCylinder.source_comp_projection]

/-- The connecting homomorphism sends the transported class of a relative disk to the
transported boundary class. This applies in particular to a chosen orientation class
of the disk. -/
theorem homologyMap_boundary {P : SSetPair.{u}} {n : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow P) (n + 1)) (R : AddCommGrpCat.{u}) :
    SSetPair.homologyMap q.adjoint R (n + 1) ≫
        (realizationSingularPair.obj P).homologyδ R (n + 1) n =
      (simplexDiskPair (n + 1)).homologyδ R (n + 1) n ≫
        SSet.homologyMap (sSetTopAdj.homEquiv _ _ q.left) R n := by
  rw [← adjoint_left q]
  exact (relativeSimplicialHomology_boundary_naturality q.adjoint R (n + 1) n rfl).symm

end RealizedRelativeDisk

end

end HigherToposTheory
