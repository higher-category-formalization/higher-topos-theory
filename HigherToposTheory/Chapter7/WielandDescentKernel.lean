module

public import HigherToposTheory.Chapter7.WielandCorrectionIff
public import HigherToposTheory.Chapter7.WielandSecondPrimitive
public import HigherToposTheory.Chapter7.WielandUnaryInjectivity

/-!
# Descent below twice the generator degree

In the reverse kernel test for HTT Warning 7.2.2.31, there are no nonzero
decomposables below twice the generator degree. Here a cocycle correction
to the translation difference is necessary and sufficient. Its construction
may use the second primitive with both axis conditions at once.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "C" => cochains (ZMod 2)

/-- The reverse kernel inclusion below the product range is equivalent to
correcting the translation difference of every relative primitive. -/
theorem unary_kernel_below_double_iff_correction {n j : ℕ} (h : j+1+1 < (n+1)+(n+1)) :
    (∀ a, unarySuspension n (j+1) a = 0 → UnaryDecomposable (n+1) (j+1+1) a) ↔
      ∀ (f : EM (n+1) ⟶ EM (j+1+1)), f.app _ (z (n+1)) = z (j+1+1) →
      ∀ u : C n ⟶ C (j+1), UniversalPrimitive f u →
        (cocycles (ZMod 2) n).ι ≫ u = coZero (j+1) →
      ∀ v : C n ⊗ EM n ⟶ C j,
        lift (coZero n) (𝟙 (EM n)) ≫ v = coZero j →
        lift (𝟙 (C n)) (emZero n) ≫ v = coZero j →
        v ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j+1)).ι =
          coDifference u (fst _ _) (snd _ _) → HasTranslationCorrection u := by
  refine (unary_injective_range h).trans ((unary_injective_iff_correction n (j+1)).trans ?_)
  constructor
  · intro ht f hf u hu hr _ _ _ _
    exact ht f hf u hr hu.boundary
  · intro ht f hf u hr hb
    have hu := universal_of_relative (f := f) u hr hb
    obtain ⟨v, h₀, h₁, hv⟩ := hu.universal_second_primitive hr
    exact ht f hf u hu hr v h₀ h₁ hv

end HigherToposTheory.WielandTower
