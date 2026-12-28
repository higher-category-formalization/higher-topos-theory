module

public import HigherToposTheory.Chapter7.WielandUnarySuspension

/-!
# Decomposable pointed operations

For HTT Warning 7.2.2.31, the decomposables are sums of products of
positive-degree classes. Neither factor needs to be generated in advance.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The additive span of products in strictly positive bidegrees. -/
inductive UnaryDecomposable (n : ℕ) :
    ∀ k, PointH (zeroVertex (ZMod 2) n) k → Prop
  | zero (k : ℕ) : UnaryDecomposable n k 0
  | add {k : ℕ} {a b : PointH (zeroVertex (ZMod 2) n) k} :
      UnaryDecomposable n k a → UnaryDecomposable n k b → UnaryDecomposable n k (a + b)
  | cup {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : EM n ⟶ EM p) (g : EM n ⟶ EM q)
      (hf : f.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) p)
      (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) q)
      (hc : (cupKCocycles f g).app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (p + q)) :
      UnaryDecomposable n (p+q) (pointRep (zeroVertex (ZMod 2) n) (cupKCocycles f g) hc)

end HigherToposTheory.WielandTower
