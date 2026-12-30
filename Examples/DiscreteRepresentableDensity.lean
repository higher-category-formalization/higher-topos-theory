module

import HigherToposTheory.Chapter6.DiscreteRepresentableDensity
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The pointwise Yoneda cocone for an actual covering sieve of the Wieland site,
at an object above its least generating level. -/

noncomputable section

open CategoryTheory Opposite HigherToposTheory.RelativeNerve
  HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.DiscreteRepresentableDensity

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def cover : Sieve (⟨1⟩ : WielandObj 2) :=
  Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))

/-- The actual canonical pointwise cocone of this sieve is a colimit in spaces. -/
example : IsColimitDiagram (strictKanCoconeNerve
    (discreteCocone (elementsRepresentablesCocone cover.functor (⟨3⟩ : WielandObj 2)))
    (fun e ↦ kanComplex_const ((elementsRepresentablesAt cover.functor ⟨3⟩).obj e))
    (kanComplex_const (cover.functor.obj (op ⟨3⟩)))) :=
  isColimitDiagram_elementsRepresentablesCocone cover.functor ⟨3⟩

/-- In this example the comma fiber is inhabited at the genuine covering arrow
from the level-three quotient, with an initial identity factorization. -/
example : Nonempty (CategoryTheory.Limits.IsInitial
    (elementsRepresentablesFiberPoint cover.functor (⟨3⟩ : WielandObj 2)
      ⟨proj (by decide : 1 ≤ 3),
        (mem_principalCover_iff (by decide : 1 ≤ 2) (proj (p := 2) (by decide : 1 ≤ 3))).2
          (by decide)⟩)) :=
  elementsRepresentablesFiberPoint_isInitial _ _ _

end HigherToposTheory.Examples.DiscreteRepresentableDensity
