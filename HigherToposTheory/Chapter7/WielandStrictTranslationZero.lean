module

public import HigherToposTheory.Chapter7.WielandStrictIntegral
public import HigherToposTheory.Chapter7.WielandIntegralCorrection
public import HigherToposTheory.Chapter7.WielandCorrectionIff

/-!
# Vanishing from a strictly additive translation primitive

Integrating the second primitive gives a cochain whose coboundary corrects
the first primitive. The corrected primitive descends to the operation.
-/

public section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "z" => zeroVertex (ZMod 2)

/-- A second primitive satisfying the strict translation identity forces
the original pointed operation to vanish. -/
theorem UniversalPrimitive.zero_of_strict_translation {n j : ℕ}
    {f : EM (n+1) ⟶ EM (j+1+1)} {u : C n ⟶ C (j+1)}
    (hu : UniversalPrimitive f u) (hf : f.app _ (z (n+1)) = z (j+1+1))
    (v : C n ⊗ EM n ⟶ C j)
    (hv : v ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j+1)).ι =
      coDifference u (fst _ _) (snd _ _)) (hs : StrictTranslation v) :
    pointRep (z (n+1)) f hf = 0 := by
  obtain ⟨p, hp⟩ := strict_translation_integral v hs
  exact hu.zero_of_correction hf (correction_of_integral u v hv p hp)

end HigherToposTheory.WielandTower
