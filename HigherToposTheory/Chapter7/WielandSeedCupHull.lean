module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Generation by pointed classes in the initial comparison

For HTT Warning 7.2.2.31, allow seeds in several degrees and cup products
between distinct seeds. As in `UnaryGenerated`, the two factors may be
represented by any pointed cocycles.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Closure under cup products of pointed representatives in arbitrary degrees. -/
def CupClosed (P : ∀ k, PointH x k → Prop) : Prop :=
  ∀ {p q : ℕ} (f : X ⟶ EM p) (g : X ⟶ EM q)
    (hf : f.app _ x = zeroVertex (ZMod 2) p)
    (hg : g.app _ x = zeroVertex (ZMod 2) q)
    (hc : (cupKCocycles f g).app _ x = zeroVertex (ZMod 2) (p + q)),
    P p (pointRep x f hf) → P q (pointRep x g hg) →
      P (p + q) (pointRep x (cupKCocycles f g) hc)

/-- The classes generated from `P` by finite sums, squares and cup products. -/
inductive Hull (P : ∀ k, PointH x k → Prop) : ∀ k, PointH x k → Prop
  | seed {k : ℕ} {a : PointH x k} (h : P k a) : Hull P k a
  | zero (k : ℕ) : Hull P k 0
  | add {k : ℕ} {a b : PointH x k} : Hull P k a → Hull P k b → Hull P k (a + b)
  | square {k : ℕ} {a : PointH x k} (i : ℕ) :
      Hull P k a → Hull P (k + i) (pointSqLinear x i k a)
  | cup {p q : ℕ} (f : X ⟶ EM p) (g : X ⟶ EM q)
      (hf : f.app _ x = zeroVertex (ZMod 2) p)
      (hg : g.app _ x = zeroVertex (ZMod 2) q)
      (hc : (cupKCocycles f g).app _ x = zeroVertex (ZMod 2) (p + q)) :
      Hull P p (pointRep x f hf) → Hull P q (pointRep x g hg) →
        Hull P (p + q) (pointRep x (cupKCocycles f g) hc)

/-- The hull is closed under cup products, including products across degrees. -/
theorem Hull.cupClosed (P : ∀ k, PointH x k → Prop) : CupClosed (Hull P) :=
  fun f g hf hg hc => Hull.cup f g hf hg hc

end HigherToposTheory.WielandTower.SeedCup
