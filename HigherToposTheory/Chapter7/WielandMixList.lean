module

public import HigherToposTheory.Chapter7.WielandMixCochain
public import HigherToposTheory.Chapter7.WielandMixPair

/-!
# Finite corrections for mixed cup products

For the binomial comparison in the study of HTT Warning 7.2.2.31, each mixed
pair contributes a coboundary. Summing the primitives over a list preserves
the multiplicities of the pairs in the expansion.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {n N : ℕ}

/-- The normalized cochain correcting all mixed pairs in the list. -/
noncomputable def mixCorrections (f : X ⟶ EM n) (L : List (MixPair n N)) :
    X ⟶ cochains (ZMod 2) N :=
  mixCochainSum (L.map (mixPairCorrection f))

/-- The coboundary of the correction is the sum of the paired mixed terms. -/
theorem mixCorrections_cobdry (f : X ⟶ EM n) (L : List (MixPair n N))
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    cobdry ((mixCorrections f L).app m x).1 =
      (L.map fun u => mixPairValue u (f.app m x).1.1).sum := by
  rw [mixCorrections, mixCochainSum_app]
  induction L with
  | nil => funext β; simp [cobdry]
  | cons u L ih =>
    simp only [List.map_cons, List.sum_cons, cobdry_add, mixPairCorrection_cobdry, ih]

end HigherToposTheory.WielandTower
