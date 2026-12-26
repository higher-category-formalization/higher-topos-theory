module

public import HigherToposTheory.Chapter1.CubeBoundaryExtension
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary

/-!
# The full cube pair and the realized simplex pair

The cube and realized simplex give two models of the same disk pair. This
comparison uses their actual boundary inclusions, including the empty boundary
in dimension zero.
-/

public section

open CategoryTheory SSet
open scoped Topology unitInterval

universe u

namespace HigherToposTheory.CubeSimplexOrientation

noncomputable section

/-- The inclusion of the full cube boundary, with both spaces lifted to `TopCat.{u}`. -/
abbrev cubeBoundaryInclusion (n : ℕ) :
    TopCat.of (ULift.{u} (Cube.boundary (Fin n))) ⟶ TopCat.of (ULift.{u} (I^(Fin n))) :=
  TopCat.ofHom ⟨fun x ↦ ULift.up x.down.val,
    continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)⟩

/-- The cube and its full boundary as an arrow in spaces. -/
abbrev cubePair (n : ℕ) : Arrow TopCat.{u} :=
  Arrow.mk (cubeBoundaryInclusion n)

private def cubeToDiskPairIso : (n : ℕ) →
    cubePair.{u} n ≅ Arrow.mk (TopCat.diskBoundaryInclusion n)
  | 0 => by
    letI : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun x ↦ by
      obtain ⟨i, _⟩ := x.property
      exact Fin.elim0 i⟩
    letI : IsEmpty (TopCat.diskBoundary.{u} 0) :=
      inferInstanceAs (IsEmpty (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)))
    letI : Unique (TopCat.disk.{u} 0) := by
      change Unique (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1))
      exact ⟨⟨ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    let boundary : ULift.{u} (Cube.boundary (Fin 0)) ≃ₜ TopCat.diskBoundary.{u} 0 :=
      Homeomorph.empty
    let cube : ULift.{u} (I^(Fin 0)) ≃ₜ TopCat.disk.{u} 0 :=
      Homeomorph.homeomorphOfUnique _ _
    refine Arrow.isoMk (TopCat.isoOfHomeo boundary) (TopCat.isoOfHomeo cube) ?_
    apply TopCat.ext
    intro x
    obtain ⟨i, _⟩ := (x : ULift.{u} (Cube.boundary (Fin 0))).down.property
    exact Fin.elim0 i
  | d + 1 => by
    let boundary := (Homeomorph.ulift.trans (CubeBoundarySphere.cubeBoundaryToSphere d)).trans
      Homeomorph.ulift.symm
    let cube := (Homeomorph.ulift.trans (CubeBoundarySphere.cubeToBall d)).trans
      Homeomorph.ulift.symm
    refine Arrow.isoMk (TopCat.isoOfHomeo boundary) (TopCat.isoOfHomeo cube) ?_
    apply TopCat.ext
    intro x
    apply ULift.ext
    apply Subtype.ext
    change (CubeBoundarySphere.cubeBoundaryToSphere d x.down).val =
      (CubeBoundarySphere.cubeToBall d x.down.val).val
    have h := DFunLike.congr_fun (CubeBoundarySphere.cubeToBall_comp_subtypeVal d) x.down
    exact (SphereExtendsToBall.sphereInclusion_val d _).symm.trans
      (congrArg Subtype.val h).symm

/-- The strict comparison of the full cube pair with the realized simplex and its boundary. -/
def cubeToSimplexPairIso (n : ℕ) :
    cubePair.{u} n ≅ Arrow.mk (SSet.toTop.map (SSet.boundary.{u} n).ι) :=
  cubeToDiskPairIso n ≪≫ (RealizedSimplex.boundaryArrowIso n).symm

end

end HigherToposTheory.CubeSimplexOrientation
