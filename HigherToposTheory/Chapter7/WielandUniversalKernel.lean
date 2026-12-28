module

public import HigherToposTheory.Chapter7.WielandUniversalAdjust
public import HigherToposTheory.Chapter7.WielandUniversalExist
public import HigherToposTheory.Chapter7.WielandUniversalFiber
public import HigherToposTheory.Chapter7.WielandUniversalRead

/-!
# The kernel of unary suspension

For HTT Warning 7.2.2.31, suspension reads the restriction of a universal
primitive to the cocycle fiber. If this restriction is nullhomotopic, we
can adjust the primitive to vanish strictly on the fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed operation suspends to zero exactly when its pullback along
the universal coboundary admits a primitive relative to the cocycle fiber. -/
theorem unary_kernel_iff_relative {n k : ℕ} (f : EM (n+1) ⟶ EM (k+1))
    (hf : f.app _ (zeroVertex (ZMod 2) (n+1)) = zeroVertex (ZMod 2) (k+1)) :
    unarySuspension n k (pointRep (zeroVertex (ZMod 2) (n+1)) f hf) = 0 ↔
      HasRelativePrimitive f := by
  constructor
  · intro hz
    obtain ⟨u, h⟩ := exists_universal_primitive f hf
    obtain ⟨g, hg, he⟩ := h.restrict hf
    exact h.adjust g hg he ((h.read hf g hg he).symm.trans hz)
  · rintro ⟨u, h0, hb⟩
    have h := universal_of_relative u h0 hb
    exact (h.read hf (emZero k) rfl h0.symm).trans (pointRep_zero _ k)

end HigherToposTheory.WielandTower
