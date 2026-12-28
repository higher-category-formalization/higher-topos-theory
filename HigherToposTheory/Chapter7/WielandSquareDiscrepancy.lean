module

public import HigherToposTheory.Chapter7.WielandCorrectionDifference
public import HigherToposTheory.Chapter7.WielandSquaredContraction
public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# The square discrepancy of a corrected coordinate

For HTT Warning 7.2.2.31, the chosen representative of a square can differ
from the square of the chosen representative. Compare their corrected
coordinates in pointed cohomology modulo pullback from the base.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod AdditiveAttachment

variable {X Y : SSet.{0}} {f : X ⟶ Y} {x : X _⦋0⦌} {y : Y _⦋0⦌} {hf : f.app _ x = y}

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "π₀" => RelativeMorphism.ofSimplex₀ (fiberProj f y (pathStart Y) (pathEnd Y))
  (fiberPoint f x y hf) x (fiberProj_fiberPoint f x y hf)

/-- The discrepancy lies in the image of the projection even for independent
choices of the two contractions. The pullback need not be injective. -/
theorem corrected_square_defect {n : ℕ} (i : ℕ)
    {g : Y ⟶ EM (n + 1)} {c : F ⟶ EM n}
    {r : Y ⟶ EM (n + i + 1)} {d : F ⟶ EM (n + i)}
    (a : Corrected f x y hf g c) (b : Corrected f x y hf r d)
    (hg : g.app _ y = zeroVertex (ZMod 2) _)
    (hr : r.app _ y = zeroVertex (ZMod 2) _)
    (hs : (g ≫ shiftedSq i n).app _ y = zeroVertex (ZMod 2) _)
    (he : pointRep y r hr = pointRep y (g ≫ shiftedSq i n) hs) :
    pointRep v d b.1 - pointSq v i n (pointRep v c a.1) ∈
      LinearMap.range (pointPullLinear π₀ (n + i)) := by
  obtain ⟨K, hK, h⟩ := a.2
  obtain ⟨_, h₀, h₁, hx, hc, hJ⟩ :=
    correctedPath_square f x y hf g hg K hK.1 hK.2.1 hK.2.2 c a.1 h i
  have sq : Corrected f x y hf (g ≫ shiftedSq i n) (c ≫ steenrodSq i n) :=
    ⟨hc, K ≫ shiftedSq i n, ⟨h₀, h₁, hx⟩, hJ⟩
  obtain ⟨w, hw, hw'⟩ := Corrected.difference f x y hf b sq hr hs he
  exact ⟨pointRep x w hw, hw'.symm⟩

end HigherToposTheory.WielandTower
