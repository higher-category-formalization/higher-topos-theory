module

import HigherToposTheory.Chapter6.OrdinaryPresheafDensityNaturality
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The genuine canonical leg of an ordinary covering sieve of the Wieland site
agrees with its native density-cone leg after taking path components. -/

noncomputable section

open CategoryTheory Opposite
open HigherToposTheory.OrdinaryPresheafDensity HigherToposTheory.WielandProfiniteSite
open scoped CategoryTheory.Join

namespace HigherToposTheory.Examples.OrdinaryPresheafDensityNaturality

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def cover : Sieve (⟨1⟩ : WielandObj 2) :=
  Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))

private def element : cover.functor.Elementsᵒᵖ :=
  op (cover.functor.elementsMk (op (⟨3⟩ : WielandObj 2))
    ⟨proj (by decide : 1 ≤ 3),
      (mem_principalCover_iff (by decide : 1 ≤ 2) (proj (p := 2) (by decide : 1 ≤ 3))).2
        (by decide)⟩)

/-- The actual native cone leg at the level-three projection is intertwined
by the natural comparison with the ordinary sieve Yoneda leg. -/
example :
    ((liftedNerveHomotopyFunctor ⋙
      SSet.mapHomotopyCategory ((densityConeNerveIso cover.functor).hom ≫ densityCone cover.functor)) ⋙
        presheafπ₀ (WielandObj 2)).map (Join.edge element (ULift.up 0)) ≫
          (densityConeComponentsNatIso cover.functor).hom.app (Join.right (ULift.up 0)) =
      (densityConeComponentsNatIso cover.functor).hom.app (Join.left element) ≫
        (ordinaryCocone cover.functor).ι.app element :=
  densityConeComponentsNatIso_leg cover.functor element

end HigherToposTheory.Examples.OrdinaryPresheafDensityNaturality
