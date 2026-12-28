module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Generated pointed operations on a single Eilenberg–MacLane space

For HTT Warning 7.2.2.31 we isolate the part of the unary image calculation
that only needs generation, without assuming a presentation by relations.
The cup constructor allows any pointed representatives of its two inputs.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod


/-- The closure of the fundamental class under addition, squares and cup products. -/
inductive UnaryGenerated (n : ℕ) : ∀ k, PointH (zeroVertex (ZMod 2) n) k → Prop
  | fundamental : UnaryGenerated n n (pointRep (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl)
  | zero (k : ℕ) : UnaryGenerated n k 0
  | add {k : ℕ} {a b : PointH (zeroVertex (ZMod 2) n) k} :
      UnaryGenerated n k a → UnaryGenerated n k b → UnaryGenerated n k (a + b)
  | square {k : ℕ} {a : PointH (zeroVertex (ZMod 2) n) k} (i : ℕ) :
      UnaryGenerated n k a →
        UnaryGenerated n (k + i) (pointSqLinear (zeroVertex (ZMod 2) n) i k a)
  | cup {p q : ℕ} (f : EM n ⟶ EM p) (g : EM n ⟶ EM q)
      (hf : f.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) p)
      (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) q)
      (hc : (cupKCocycles f g).app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (p + q)) :
      UnaryGenerated n p (pointRep (zeroVertex (ZMod 2) n) f hf) →
      UnaryGenerated n q (pointRep (zeroVertex (ZMod 2) n) g hg) →
      UnaryGenerated n (p + q) (pointRep (zeroVertex (ZMod 2) n) (cupKCocycles f g) hc)

end HigherToposTheory.WielandTower
