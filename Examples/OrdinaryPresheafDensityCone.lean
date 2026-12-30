module

import HigherToposTheory.Chapter6.OrdinaryPresheafDensityCone
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The canonical element-indexed colimit in the native presheaf category
for a covering sieve of the Wieland site. -/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial
open HigherToposTheory.OrdinaryPresheafDensity HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.OrdinaryPresheafDensityCone

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def cover : Sieve (⟨1⟩ : WielandObj 2) :=
  Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))

/-- The covering sieve as a discrete presheaf is the apex of the specified
colimit in the actual native category of presheaves of spaces. -/
example : IsColimitDiagram (densityCone cover.functor) ∧
    colimitConeApex (densityCone cover.functor) = discretePresheaf cover.functor :=
  ⟨isColimitDiagram_densityCone _, densityCone_apex _⟩

/-- The base vertex indexed by the actual level-three projection is the
discrete representable of that level. -/
example :
    let e := op (cover.functor.elementsMk (op (⟨3⟩ : WielandObj 2))
      ⟨proj (by decide : 1 ≤ 3),
        (mem_principalCover_iff (by decide : 1 ≤ 2) (proj (p := 2) (by decide : 1 ≤ 3))).2
          (by decide)⟩)
    (simplicialRightConeDiagram.app (ElementsIndex cover.functor) ≫ densityCone cover.functor).app
      (op ⦋0⦌) (ULift.up (nerveVertex e)) =
        discretePresheaf (yoneda.obj (⟨3⟩ : WielandObj 2)) := by
  dsimp only
  exact densityCone_base_vertex _ _

end HigherToposTheory.Examples.OrdinaryPresheafDensityCone
