module

public import HigherToposTheory.Chapter7.WielandSeedKernelKernel

/-!
# The section at the first Wieland comparison

For HTT Warning 7.2.2.31, fix one section so that the comparison of images
and the closure conditions refer to the same choice in every degree.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A section of restriction along the strict lift agreeing with projected evaluation. -/
structure Split (E : Evaluated z) where
  S : (input z 0).Hom (input (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) 0)
  eval : ∀ k a, S.map k ((coverMap (input z 0)).map k a) =
    (shiftedPullback (projection E.R.stage) 0 (pointedSquares_adem _)
      (pointedSquares_adem _)).map k (E.A.map k a)
  left : ∀ k u, (shiftedPullback E.R.b 0 (pointedSquares_adem _)
    (pointedSquares_adem _)).map k (S.map k u) = u
  inj : ∀ k, Function.Injective (S.map k)

/-- Every evaluated seed admits such a section. -/
theorem exists_split (E : Evaluated z) : Nonempty (Split E) := by
  obtain ⟨S, he, hl, hi⟩ := E.exists_injective_section
  exact ⟨S, he, hl, hi⟩

variable {E : Evaluated z}

/-- The image of the section in unshifted pointed cohomology. -/
def Split.Image (D : Split E) (k : ℕ)
    (a : PointH (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) k) : Prop :=
  ∃ u, (D.S.map k u) (Nat.zero_le k) = a

end HigherToposTheory.WielandTower.SeedCup
