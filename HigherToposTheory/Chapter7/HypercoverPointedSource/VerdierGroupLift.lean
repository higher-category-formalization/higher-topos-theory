module

public import HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift
import all HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift

/-! The lifted group chart commutes with the original simplicial restriction maps. -/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u

set_option backward.isDefEq.respectTransparency false

/-- Lifting a based class in the Book universe commutes with its original
pointed simplicial map. -/
theorem uliftMap_of_strict_map {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌)
    (n : ℕ) (c : SimplicialHomotopyGroup X n x) :
    uliftMap Y n (f.app (op ⦋0⦌) x) (map f _ rfl c) =
      map ((SSet.uliftFunctor.{u + 1, u}).map f) _ rfl (uliftMap X n x c) := by
  induction c using induction_on with
  | h c =>
    change mk (liftPt (c.pushforward' f _ rfl)) =
      mk ((liftPt c).pushforward' ((SSet.uliftFunctor.{u + 1, u}).map f) _ rfl)
    apply congrArg mk
    apply RelativeMorphism.ext
    change liftSimplex (c.map ≫ f) =
      liftSimplex c.map ≫ (SSet.uliftFunctor.{u + 1, u}).map f
    apply SSet.yonedaEquiv.injective
    simp only [liftSimplex, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl

end HigherToposTheory.HoyoisEquivalenceRecognition
