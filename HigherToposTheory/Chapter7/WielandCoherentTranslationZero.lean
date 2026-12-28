module

public import HigherToposTheory.Chapter7.WielandStrictTranslationZero
public import HigherToposTheory.Chapter7.WielandStrictifyTranslation

/-!
# Vanishing from a coherent primitive of the translation defect

Integrating a coherent primitive corrects the second primitive without
changing its boundary. Strict translation then gives vanishing.
-/

public section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "z" => zeroVertex (ZMod 2)

/-- A coherent primitive of the defect suffices to kill the pointed operation. -/
theorem UniversalPrimitive.zero_of_coherent_translation {n j : ℕ}
    {f : EM (n+1) ⟶ EM (j+2+1)} {u : C n ⟶ C (j+2)}
    (hu : UniversalPrimitive f u) (hf : f.app _ (z (n+1)) = z (j+2+1))
    (v : C n ⊗ EM n ⟶ C (j+1))
    (hv : v ≫ coboundaryToCocycles (ZMod 2) (j+1) ≫ (cocycles (ZMod 2) (j+2)).ι =
      coDifference u (fst _ _) (snd _ _))
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j)
    (hw : w ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j+1)).ι =
      translationDefect v) (hc : CoherentTranslation w) :
    pointRep (z (n+1)) f hf = 0 := by
  obtain ⟨v', hs, he⟩ := strictify_translation v w hw hc
  exact hu.zero_of_strict_translation hf v' (he.trans hv) hs

end HigherToposTheory.WielandTower
