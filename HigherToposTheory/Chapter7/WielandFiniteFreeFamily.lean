module

public import HigherToposTheory.Chapter7.WielandFreeModule
public import HigherToposTheory.Chapter7.WielandLocallyFinite
import HigherToposTheory.Chapter7.WielandFiniteFreeGenerator

/-!
# Finite grades of free unstable modules

In the free resolution for the Sullivan argument toward HTT Warning 7.2.2.31,
the generator degrees may be unbounded. In grade `k` the direct sum embeds
in a product whose factors above degree `k` are trivial.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Each grade is finite when there are finitely many generators in each degree. -/
public theorem freeOn_finite {ι : Type} {d : ι → ℕ}
    (hd : HigherToposTheory.WielandTower.LocallyFinite d) (k : ℕ) :
    Finite ((freeOn d).grade k) := by
  have := hd.pi_finite (fun i => (freeOne (d i)).grade k) k
    (fun i => freeOne_finite (d i) k) (fun i => freeOne_above (d i) k)
  change Finite (DirectSum ι (fun i => (freeOne (d i)).grade k))
  exact Finite.of_injective DFunLike.coe DFunLike.coe_injective

end HigherToposTheory.WielandUnstableSquares.TensorResolution
