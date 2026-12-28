module

public import HigherToposTheory.Chapter7.WielandUnaryGenerated
public import HigherToposTheory.Chapter7.WielandLoopCoboundary

/-!
# The graph of suspension on unary mod-two operations

For HTT Warning 7.2.2.31 we compare a unary operation evaluated on the
universal loop with a loop on a lower-degree representative. The comparison
is relative to the entire boundary of a pointed cylinder.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The loop on the fundamental class pulls the upper operation back to the
loop on the lower operation, up to pointed homotopy relative to both ends. -/
def UnarySuspends {n k : ℕ}
    (a : PointH (zeroVertex (ZMod 2) (n+1)) (k+1))
    (b : PointH (zeroVertex (ZMod 2) n) k) : Prop :=
  ∃ (f : EM (n+1) ⟶ EM (k+1)) (g : EM n ⟶ EM k)
    (hf : f.app _ (zeroVertex (ZMod 2) (n+1)) = zeroVertex (ZMod 2) (k+1))
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k),
    pointRep _ f hf = a ∧ pointRep _ g hg = b ∧
    RelCylinder (loopSides (zeroVertex (ZMod 2) n))
      (loopCoboundary (𝟙 (EM n)) ≫ f) (loopCoboundary g)

/-- Square words and their sums on the fundamental class, without arbitrary cups. -/
inductive UnarySquareSpan (n : ℕ) :
    ∀ k, PointH (zeroVertex (ZMod 2) n) k → Prop
  | fundamental : UnarySquareSpan n n (pointRep (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl)
  | zero (k : ℕ) : UnarySquareSpan n k 0
  | add {k : ℕ} {a b : PointH (zeroVertex (ZMod 2) n) k} :
      UnarySquareSpan n k a → UnarySquareSpan n k b → UnarySquareSpan n k (a + b)
  | square {k : ℕ} {a : PointH (zeroVertex (ZMod 2) n) k} (i : ℕ) :
      UnarySquareSpan n k a →
        UnarySquareSpan n (k+i) (pointSqLinear (zeroVertex (ZMod 2) n) i k a)

end HigherToposTheory.WielandTower
