module

public import HigherToposTheory.Chapter7.WielandImageBoundKernel
public import HigherToposTheory.Chapter7.WielandImageBoundBase
public import HigherToposTheory.Chapter7.WielandImageBoundConverse

/-!
# An image bound for restricted generation

In the tower for HTT Warning 7.2.2.31, the comparison is surjective on
restricted classes. When the target cohomology is finite, bounding the
restricted image by that target makes the comparison injective on the image.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open RestrictedSpan

variable {X V Y Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y)

local notation "w" => fiberPoint f v y hf
local notation "q" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) w v (fiberProj_fiberPoint f v y hf)

/-- At a compatible lift, the degreewise image bound is equivalent to
generation modulo the kernel of restriction to the next fiber. -/
theorem small_iff_span (j : PMap z w)
    (hfin : ∀ n, Finite (PointH z n))
    (hs : ∀ n, Function.Surjective (pointPullLinear (j.comp q (by simp)) n))
    (hprev : ∀ n, LinearMap.ker
      (pointPullLinear ((j.comp q (by simp) : PMap z v).comp π (by simp)) n) =
        LinearMap.ker (pointPullLinear π n))
    (hp : ∀ n, Function.Surjective
      (pointPullLinear ((j.comp q (by simp) : PMap z v).comp π (by simp)) n)) :
    (∀ n, Small (pointPullLinear q n) (PointH z n)) ↔ ∀ n a, Span π f hf n a := by
  constructor
  · intro h n a
    have := hfin n
    exact span_of_fromBase π f hf n a
      (fromBase_of_ker π q j n (hp n) ((small_iff_ker q j n (hs n)).mp (h n)) a)
  · intro h n
    have := hfin n
    exact (small_iff_ker q j n (hs n)).mpr (span_kernel_step π f hf j hprev h n)

end HigherToposTheory.WielandTower.ImageBound
