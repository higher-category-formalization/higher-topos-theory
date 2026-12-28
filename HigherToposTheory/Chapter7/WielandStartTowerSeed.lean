module

public import HigherToposTheory.Chapter7.WielandInitialComparison
public import HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandGeometricStage

/-!
# Initial comparison data for the Wieland tower

For HTT Warning 7.2.2.31, resolve the shifted pointed cohomology of the
target itself. The comparison reads the augmentation of the free cover
and lifts strictly to the first mapping fiber.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} (z : Z _⦋0⦌) (t : ℕ)

/-- Pointed cohomology shifted by the degree offset of the zeroth stage. -/
def input : UnstableModule :=
  shiftedModule (pointedSquares z) (0 + t) (pointedSquares_adem z)

local notation "M" => input z t
local notation "D" => (fun i => coverDegrees M 0 i - (0 + t))
local notation "F" => generatorDegree M 1 (0 + t)

/-- A compatible first differential with a comparison and its strict lift,
both surjective on pointed cohomology. -/
structure Seed where
  q : gem D ⟶ gem F
  hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q
  j : PMap z (gemPoint D)
  b : PMap z (fiberPoint q (gemPoint D) (gemPoint F) hq.point)
  reads : ReadsPoint z (coverDegrees M 0) (0 + t) j.map
    (by simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z))
    (BrownGitler.precomp (coverMap M) (⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩ : (M).Hom M))
  compatible : StageCompatible M 0 t (gemPoint D) q hq.point
  null : RelCylinder (.ofSimplex z) (j.map ≫ q) (SSet.const (gemPoint F))
  over : b.map ≫ fiberProj q (gemPoint F) (pathStart _) (pathEnd _) = j.map
  surj : ∀ n, Function.Surjective (pointPullLinear j n)
  liftSurj : ∀ n, Function.Surjective (pointPullLinear b n)

end HigherToposTheory.WielandTower.StartTower
