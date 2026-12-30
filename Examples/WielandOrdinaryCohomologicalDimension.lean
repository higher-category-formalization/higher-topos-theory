module

import HigherToposTheory.Chapter7.WielandOrdinaryCohomologicalDimension

/-! Sharpness of the actual ordinary abelian sheaf dimension at the prime five. -/

open CategoryTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandOrdinaryCohomologicalDimension

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- An actual abelian sheaf on the 5-adic site with nonzero degree-two
cohomology and vanishing degree-three and degree-seven cohomology. -/
example : ∃ F : Sheaf (wielandTopology 5) AddCommGrpCat.{0},
    Nontrivial (Sheaf.H F 2) ∧ Subsingleton (Sheaf.H F 3) ∧ Subsingleton (Sheaf.H F 7) := by
  obtain ⟨F, hF⟩ := wielandSheaf_nontrivial_H2 5
  exact ⟨F, hF, wielandSheafH_subsingleton_of_three_le F 3 (by decide),
    wielandSheafH_subsingleton_of_three_le F 7 (by decide)⟩

end HigherToposTheory.Examples.WielandOrdinaryCohomologicalDimension
