module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi

/-!
# Products of unstable modules

For the Brown–Gitler resolution used in the approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
take products degree by degree. The index type need not be finite.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {ι : Type}

/-- The degreewise product before imposing the Adem relations. -/
abbrev piAction (J : ι → UnstableModule) : SquareAction where
  grade n := ∀ i, (J i).grade n
  sq a n := LinearMap.pi fun i => ((J i).sq a n).comp (LinearMap.proj i)
  sq_zero n x := funext fun i => (J i).sq_zero n (x i)
  unstable h x := funext fun i => (J i).unstable h (x i)

private theorem piAction_composite (J : ι → UnstableModule) (a b n d : ℕ)
    (h : n + b + a = d) (x : (piAction J).grade n) (i : ι) :
    (piAction J).composite a b n d h x i = (J i).composite a b n d h (x i) := by
  subst d
  rfl

/-- The product with pointwise squares and degreewise function spaces. -/
def piModule (J : ι → UnstableModule) : UnstableModule where
  toSquareAction := piAction J
  adem := by
    intro a b h n x
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, piAction_composite]
    exact (J i).adem a b h n (x i)

/-- Assemble a family of square-compatible maps with common source. -/
def piLift {M : UnstableModule} {J : ι → UnstableModule}
    (f : ∀ i, M.Hom (J i)) : M.Hom (piModule J) where
  map n := LinearMap.pi fun i => (f i).map n
  comm_sq a n x := funext fun i => (f i).comm_sq a n x

/-- Evaluate a product at one factor in every degree. -/
def piProj (J : ι → UnstableModule) (i : ι) : (piModule J).Hom (J i) where
  map _ := LinearMap.proj i
  comm_sq _ _ _ := rfl

end HigherToposTheory.WielandUnstableSquares.TensorResolution
