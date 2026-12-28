module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandFreeModule

/-!
# Free covers of unstable modules

For the projective resolution used in the Sullivan argument for HTT Warning
7.2.2.31, take one generator for every homogeneous element, in its own degree.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The free module on the graded set underlying `M`. -/
noncomputable abbrev freeCover (M : UnstableModule) := freeOn (fun p : Σ n, M.grade n => p.1)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
