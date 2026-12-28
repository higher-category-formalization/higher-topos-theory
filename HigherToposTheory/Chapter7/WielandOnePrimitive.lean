module

public import HigherToposTheory.Chapter7.WielandBitLift
public import HigherToposTheory.Chapter7.WielandHalf
public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandEMAdd

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The second binary digit of the integral lift of Sq¹, as a normalized cochain. -/
def sqOnePrimitive (n : ℕ) : EM n ⟶ cochains (ZMod 2) (n + 1) where
  app _ := TypeCat.ofHom fun c ↦
    ⟨fun β ↦ halfBit (halfLift c.1.1 β), fun β hβ ↦ by
      exact (congrArg halfBit (halfLift_normalized c.1.2 β hβ)).trans halfBit_zero⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext β
    exact congrArg halfBit (halfLift_comp c.1.1 θ.unop β)

/-- The chosen primitive vanishes wherever the input cocycle vanishes. -/
@[simp]
theorem emZero_comp_sqOnePrimitive {X : SSet.{0}} (n : ℕ) :
    emZero (X := X) n ≫ sqOnePrimitive n = coZero (n + 1) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  funext β
  change halfBit (halfLift (n := n) (m := m.unop) 0 β) = 0
  rw [halfLift_zero]
  exact halfBit_zero

end HigherToposTheory.WielandTower
