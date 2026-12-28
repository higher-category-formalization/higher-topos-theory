module

public import HigherToposTheory.Chapter7.WielandForgetPoint
public import HigherToposTheory.Chapter7.WielandUniversalClass

/-!
# The pointed universal mod-two class

Postcomposition evaluates a pointed operation on the identity class. Forgetting
the basepoint sends this class to the generator used in ordinary universal tests.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The identity of `EM n` based at the zero cocycle. -/
def pointedGenerator (n : ℕ) : PointH (zeroVertex (ZMod 2) n) n :=
  (RelativeMorphism.ofSimplex₀ (𝟙 (EM n)) _ _ rfl).homotopyClass

/-- The pointed generator represents the ordinary universal class in every degree. -/
theorem forgetPoint_pointedGenerator (n : ℕ) :
    forgetPoint _ n (pointedGenerator n) = emGenerator n :=
  forgetPoint_mk _ _ _

/-- Pushing the generator along a pointed map gives the class of that map. -/
theorem pushClass_pointedGenerator {Y : SSet.{0}} {y : Y _⦋0⦌} {n : ℕ} (f : EM n ⟶ Y)
    (hf : f.app _ (zeroVertex (ZMod 2) n) = y) :
    pushClass f hf (pointedGenerator n) =
      (RelativeMorphism.ofSimplex₀ f _ _ hf).homotopyClass :=
  pushClass_mk f hf _

end HigherToposTheory.WielandTower
