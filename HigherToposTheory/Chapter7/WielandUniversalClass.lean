module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# The universal mod-two cohomology class

Every class is a pullback of the identity class, so a natural relation between
cohomology operations can be tested on this class in each degree.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- The universal degree-`n` class represented by the identity of `EM n`. -/
def emGenerator (n : ℕ) : Mod2Cohomology (EM n) n :=
  Quotient.mk (cocycleSetoid _ _) (𝟙 _)

variable {X : SSet.{0}} {n : ℕ}

/-- Pulling back the universal class along a cocycle gives its homotopy class. -/
theorem mod2CohomologyMap_emGenerator (f : X ⟶ EM n) :
    mod2CohomologyMap f n (emGenerator n) = Quotient.mk (cocycleSetoid X n) f :=
  rfl

/-- Every class is a pullback of the universal class, including in degree zero. -/
theorem exists_emGenerator_pull (a : Mod2Cohomology X n) :
    ∃ f : X ⟶ EM n, mod2CohomologyMap f n (emGenerator n) = a :=
  Quotient.inductionOn a fun f ↦ ⟨f, mod2CohomologyMap_emGenerator f⟩

end HigherToposTheory.WielandTower
