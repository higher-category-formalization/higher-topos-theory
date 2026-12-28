module

public import HigherToposTheory.Chapter7.WielandBasisReindex

/-!
# The standard basis of normalized permutation chains

Each nondegenerate homogeneous simplex is a unique translate of a reduced
tuple starting at the identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

noncomputable section

/-- Translate each based generator by every permutation. -/
def standard (n : ℕ) : Cofan (fun _ : Exchange.S × Based n => R) :=
  fan (fun z : Exchange.S × Based n => gen z.2.val ≫ (N (L z.1)).f n)

end

end HigherToposTheory.WielandTower.ShuffleBasis
