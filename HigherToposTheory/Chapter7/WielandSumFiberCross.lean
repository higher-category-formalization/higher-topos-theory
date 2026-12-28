module

public import HigherToposTheory.Chapter7.WielandSeedCupApplication
public import HigherToposTheory.Chapter7.WielandVertexMixProduct

/-!
# Cross terms at a sum of vertices

For the unshifted comparison in HTT Warning 7.2.2.31, evaluate a product
at a fiber vertex representing the sum of two evaluations. Multiplicativity
forces the two mixed terms to agree over the field of two elements.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open VertexMix SeedKernel SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A common sum vertex and the kernel condition force all degree-zero minors to vanish. -/
theorem cross_zero {E : Evaluated z} (D : Split E) (hk : E.R.Kernel) (x y : Z _⦋0⦌)
    (h : ∃ t, ∀ a : PointH z 0, ev (D.value 0 a) t = ev a x + ev a y)
    (a b : PointH z 0) : ev a x * ev b y = ev b x * ev a y := by
  obtain ⟨t, ht⟩ := h
  have e := ht (product a b)
  rw [multiplicative_of_kernel E hk D 0 0 a b, ev_product, ht, ht, ev_product, ev_product] at e
  have cancel : ∀ u v w r : ZMod 2, (u + v) * (w + r) = u * w + v * r → u * r = w * v := by
    decide
  exact cancel _ _ _ _ e

end HigherToposTheory.WielandTower.SumFiber
