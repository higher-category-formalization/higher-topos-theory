module

public import HigherToposTheory.Chapter7.WielandOrdinarySquares
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Pullback of ordinary square actions

Precomposition with a representative pulls relations on the universal class
back to relations on the represented class. This uses only naturality of the
squares and does not assume the Adem relations.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

attribute [local instance] ordinaryModule

variable {X Y Z : SSet.{0}}

/-- Pullback in mod-two cohomology as a morphism of square actions. -/
def ordinaryPull (f : X ⟶ Y) : (ordinarySquares Y).Hom (ordinarySquares X) where
  map n := (mod2CohomologyMap f n).toZModLinearMap 2
  comm_sq := mod2CohomologySq_natural f

theorem ordinaryPull_apply (f : X ⟶ Y) (n : ℕ) (x : Mod2Cohomology Y n) :
    (ordinaryPull f).map n x = mod2CohomologyMap f n x := rfl

theorem ordinaryPull_mk (f : X ⟶ Y) (n : ℕ) (a : Y ⟶ EM n) :
    (ordinaryPull f).map n (Quotient.mk (cocycleSetoid Y n) a) =
      Quotient.mk (cocycleSetoid X n) (f ≫ a) := rfl

@[simp]
theorem ordinaryPull_id (X : SSet.{0}) (n : ℕ) (x : Mod2Cohomology X n) :
    (ordinaryPull (𝟙 X)).map n x = x := by
  refine Quotient.inductionOn x fun a ↦ ?_
  rw [ordinaryPull_mk, Category.id_comp]

theorem ordinaryPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : Mod2Cohomology Z n) :
    (ordinaryPull (f ≫ g)).map n x = (ordinaryPull f).map n ((ordinaryPull g).map n x) := by
  refine Quotient.inductionOn x fun a ↦ ?_
  rw [ordinaryPull_mk, ordinaryPull_mk, ordinaryPull_mk, Category.assoc]

end HigherToposTheory.WielandTower
