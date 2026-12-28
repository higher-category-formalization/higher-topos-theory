module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData
import HigherToposTheory.Chapter7.WielandFiniteGEMHull

/-!
# Generation across a split of a Wieland product

For HTT Warning 7.2.2.31, separate one coordinate from its complement.
Every coordinate class comes from one of these two factors.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedCup SeedKernel JointTower StartTower SimplicialEilenbergMacLane

variable {ι : Type} (e : ι → ℕ) (i : ι)

/-- Generation by coordinates implies generation by the two factors of any split. -/
theorem binary_of_generated (hg : Generates e) : Binary e i := by
  intro k a
  refine hull_bind (Factors e i) (Coord e) ?_ k a ((generates_iff e).mp hg k a)
  rintro _ _ ⟨j, rfl, rfl⟩
  apply Hull.seed
  by_cases h : j = i
  · subst j
    exact Or.inl ⟨pointRep _ (𝟙 (EM (e i))) rfl, rfl⟩
  · exact Or.inr ⟨cls (fun t : {t // t ≠ i} => e t.val) ⟨j, h⟩, rfl⟩

end HigherToposTheory.WielandTower.FiniteGEM
