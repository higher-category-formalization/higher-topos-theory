module

public import HigherToposTheory.Chapter7.WielandCorrectionOfZero
public import HigherToposTheory.Chapter7.WielandZeroOfCorrection
public import HigherToposTheory.Chapter7.WielandUniversalKernel
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Translation corrections and injectivity of unary suspension

For HTT Warning 7.2.2.31, the relative primitive test for the suspension
kernel reduces injectivity to correcting translations of relative primitives.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)

/-- A pointed operation is zero exactly when its universal primitive admits
a cocycle correction with the same translation difference. -/
theorem UniversalPrimitive.zero_iff_correction {n k : ℕ} {f : EM (n+1) ⟶ EM (k+1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (hu : UniversalPrimitive f u)
    (hf : f.app _ (z (n+1)) = z (k+1)) :
    pointRep (z (n+1)) f hf = 0 ↔ HasTranslationCorrection u :=
  ⟨hu.correction_of_zero hf, hu.zero_of_correction hf⟩

/-- Unary suspension is injective exactly when every primitive vanishing
on the cocycle fiber admits a translation correction. -/
theorem unary_injective_iff_correction (n k : ℕ) :
    Function.Injective (unarySuspension n k) ↔
      ∀ (f : EM (n+1) ⟶ EM (k+1)) (_hf : f.app _ (z (n+1)) = z (k+1))
        (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k),
        (cocycles (ZMod 2) n).ι ≫ u = coZero k →
        u ≫ coboundaryToCocycles (ZMod 2) k = coboundaryToCocycles (ZMod 2) n ≫ f →
        HasTranslationCorrection u := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h f hf u h0 hb
    exact ((universal_of_relative u h0 hb).zero_iff_correction hf).mp
      (h _ ((unary_kernel_iff_relative f hf).mpr ⟨u, h0, hb⟩))
  · intro h a ha
    obtain ⟨f, rfl⟩ := a.eq_homotopyClass
    have hf := (pointedMapEquiv _ _ f).property
    obtain ⟨u, h0, hb⟩ := (unary_kernel_iff_relative f.map hf).mp ha
    exact ((universal_of_relative u h0 hb).zero_iff_correction hf).mpr
      (h f.map hf u h0 hb)

end HigherToposTheory.WielandTower
