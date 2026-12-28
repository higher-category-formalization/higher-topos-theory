module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
import HigherToposTheory.Chapter7.WielandSupportedImage
import HigherToposTheory.Chapter7.WielandGEMBasisLift
import HigherToposTheory.Chapter7.WielandGEMBasisSpan

/-!
# The first projection on a spanning family

For HTT Warning 7.2.2.31, each projected coordinate class lifts from the
restricted product. Assembling these lifts recovers the full projection
up to pointed homotopy, so restriction preserves the entire pullback image.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup SeedBasis

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z) (S : ∀ k, Set (PointH z k))
  (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)

local notation "d" => (fun j : Σ k, (input z 0).grade k => Sigma.fst j)
local notation "w" => (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point)

include hs in
/-- The first projection factors up to pointed homotopy through the spanning family. -/
theorem restriction_factor :
    ∃ g : PMap (gemPoint (deg S)) (gemPoint d),
      RelCylinder (.ofSimplex w) (projection E.R.stage).map ((restrict E S).map ≫ g.map) := by
  obtain ⟨D⟩ := exists_split E
  apply factor_gem d (projection E.R.stage) (restrict E S)
  intro i
  erw [projection_value D i]
  exact restriction_contains D S hs i.1 (i.2 (Nat.zero_le _))

include hs in
/-- Restriction to a homogeneous spanning family preserves the image in every degree. -/
theorem restriction_image :
    ∀ k, LinearMap.range (pointPullLinear (projection E.R.stage) k) =
      LinearMap.range (pointPullLinear (restrict E S) k) := by
  obtain ⟨g, hg⟩ := restriction_factor E S hs
  exact supported_image (projection E.R.stage) (restrict E S) (gemRestrict d (keep S)) g rfl hg

end HigherToposTheory.WielandTower.GEMBasis
