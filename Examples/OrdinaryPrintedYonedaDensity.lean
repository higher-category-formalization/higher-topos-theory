module

import HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The printed Yoneda diagram associated to an actual 2-adic covering sieve.
Its source is reindexed by the coordinate equivalence, and its native colimit
has the discrete sieve as apex up to equivalence. -/

noncomputable section

open CategoryTheory Opposite
open HigherToposTheory.OrdinaryPresheafDensity HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.OrdinaryPrintedYonedaDensity

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def cover : Sieve (⟨1⟩ : WielandObj 2) :=
  Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))

/-- The literal printed Yoneda diagram of the original sieve's source functor
has the coherent comparison with its actual ordinary coordinates. -/
example :
    AreHomotopic (strictFamily (ordinaryYonedaFamily (elementSource cover.functor)))
      (printedYonedaFamily (elementSource cover.functor)) :=
  strictFamily_ordinaryYoneda_areHomotopic _

/-- The transported ordinary element index gives an actual printed Yoneda
colimit with apex equivalent to the discrete presheaf of this covering sieve. -/
example : ∃ q : simplicialRightCone (ElementsIndex cover.functor) ⟶
      printedPresheaves (nerve (WielandObj 2)),
    simplicialRightConeDiagram.app (ElementsIndex cover.functor) ≫ q =
      printedYonedaFamily (densityPrintedSource cover.functor) ∧ IsColimitDiagram q ∧
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (discretePresheaf cover.functor)) :=
  exists_printedYoneda_densityCone_apex _

end HigherToposTheory.Examples.OrdinaryPrintedYonedaDensity
