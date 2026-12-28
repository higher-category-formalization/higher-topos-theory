module

public import HigherToposTheory.Chapter7.WielandBottomStrictification
public import HigherToposTheory.Chapter7.WielandDescentKernel

/-!
# The second suspension gap from exactness of the translation defect

In this degree the correction needs only an ordinary primitive of the defect.
The two trivial-translation restrictions can be removed, after which coherence
follows in the bottom degree.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- To prove the second-gap kernel inclusion it suffices to integrate the closed
translation defect of each relative second primitive. -/
theorem unary_second_kernel_of_defect_exact {n : ℕ} (hn : 1 < n)
    (hex : ∀ v : C n ⊗ EM n ⟶ C (n+1),
      lift (coZero n) (𝟙 (EM n)) ≫ v = coZero (n+1) →
      lift (𝟙 (C n)) (emZero n) ≫ v = coZero (n+1) →
      translationDefect v ≫ D (n+1) = emZero (n+2) →
      ∃ w : (C n ⊗ EM n) ⊗ EM n ⟶ C n,
        w ≫ D n ≫ (cocycles (ZMod 2) (n+1)).ι = translationDefect v) :
    ∀ a, unarySuspension n (n+2) a = 0 → UnaryDecomposable (n+1) (n+2+1) a := by
  apply (unary_kernel_below_double_iff_correction (n := n) (j := n+1) (by omega)).mpr
  intro f _ u _ _ v h₀ h₁ hv
  obtain ⟨w, hw⟩ := hex v h₀ h₁ (translationDefect_closed u v hv)
  obtain ⟨v', hs, he⟩ := strictify_bottom_translation (by omega) v h₁ w hw
  obtain ⟨p, hp⟩ := strict_translation_integral v' hs
  exact correction_of_integral u v' (he.trans hv) p hp

end HigherToposTheory.WielandTower
