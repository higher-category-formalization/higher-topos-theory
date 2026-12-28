module

public import HigherToposTheory.Chapter7.WielandUniversalKernel
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# A relative primitive test for the higher suspension kernels

For HTT Warning 7.2.2.31, the reverse kernel inclusion needed for unary
generation can be tested on pointed maps whose universal pullback has a
primitive vanishing on the cocycle fiber.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)

/-- Decomposability for representatives admitting a relative primitive
implies the higher kernel condition for all pointed classes. -/
theorem kernel_of_relative_test
    (ht : ∀ n, 0 < n → ∀ k, n+1 < k → ∀ f hf,
      HasRelativePrimitive (n := n) (k := k) f →
        UnaryDecomposable (n+1) (k+1) (pointRep (z (n+1)) f hf)) :
    ∀ n, 0 < n → ∀ k, n+1 < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a := by
  intro n hn k hk a ha
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  have hf := (pointedMapEquiv _ _ f).property
  exact ht n hn k hk f.map hf ((unary_kernel_iff_relative f.map hf).mp ha)

end HigherToposTheory.WielandTower
