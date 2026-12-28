module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Action of a family of operations on cyclic classes

Allow the two products to have degree functions propositionally equal to
the shifted generator degrees. This lets us use the resolution products
without changing the presentation of their simplices.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable {ι κ : Type}

/-- Read the cochain on each generator whose shifted degree is positive. -/
def Reads (d : ι → ℕ) (t : ℕ) {D : ι → ℕ} (a : PositiveTuple D)
    (b : (freeOn d).Hom (positivePolynomialTensor (single t))) : Prop :=
  ∀ i (hi : t < d i), shiftedPolynomialEquiv t (d i) hi (b.map (d i) (freeGen d i)) = (a i).val

/-- Read the cochain on a specified family of homogeneous vectors. -/
def ReadsOn (d : ι → ℕ) (e : κ → ℕ) (t : ℕ) (v : ∀ j, (freeOn d).grade (e j))
    {E : κ → ℕ} (a : PositiveTuple E)
    (b : (freeOn d).Hom (positivePolynomialTensor (single t))) : Prop :=
  ∀ j (hj : t < e j), shiftedPolynomialEquiv t (e j) hj (b.map (e j) (v j)) = (a j).val

/-- The same map realizes the given vectors on both classes and loops. -/
structure MatrixAction (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j)) {D : ι → ℕ} {E : κ → ℕ} (q : gem D ⟶ gem E) : Prop where
  point : q.app _ (gemPoint D) = gemPoint E
  coeff : ∀ (a : PClass b2 (gemPoint D)) b,
    Reads d t (cyclicClassEquiv D a) b →
    ReadsOn d e t v (cyclicClassEquiv E (pushClass q point a)) b
  loops : ∀ (a : PositiveTuple (fun i => D i - 1)) b (c : PositiveTuple (fun j => E j - 1)),
    Reads d (t + 1) a b → ReadsOn d e (t + 1) v c b →
    pushClass (loopMap q _ _ point) (loopMap_point q _ _ point) (cyclicLoopClass D a) =
      cyclicLoopClass E c

end HigherToposTheory.WielandTower
