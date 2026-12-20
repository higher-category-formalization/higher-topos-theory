module

import HigherToposTheory.Chapter1.OrdinaryLiftingTestFunctor

/-!
# Ordinary lifting against a two-point collapse

An injective map lifts against the collapse of two points. A constant map
with the same domain and codomain admits a square whose top leg separates
the two points, so that square does not lift.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory.OrdinaryLiftingTest

namespace HigherToposTheory.Examples.OrdinaryLiftingTestFunctor

private def collapse : Bool ⟶ Unit := ↾fun _ ↦ ()

private def inclusion : Bool ⟶ Option Bool := ↾some

private def constant : Bool ⟶ Option Bool := ↾fun _ ↦ some true

private def diagonal : Unit ⟶ Bool := ↾fun _ ↦ false

private def positiveTop : Bool ⟶ Bool := ↾fun _ ↦ false

private def positiveBottom : Unit ⟶ Option Bool := ↾fun _ ↦ some false

private def negativeTop : Bool ⟶ Bool := ↾Bool.not

private def negativeBottom : Unit ⟶ Option Bool := ↾fun _ ↦ some true

-- The image of a concrete diagonal has the specified bottom and top legs.
example :
    bottom collapse (Arrow.mk inclusion) (((functor collapse).obj (Arrow.mk inclusion)).hom
      diagonal) = positiveBottom ∧
    top collapse (Arrow.mk inclusion) (((functor collapse).obj (Arrow.mk inclusion)).hom
      diagonal) = positiveTop := by
  constructor
  · exact (bottom_apply collapse (Arrow.mk inclusion) diagonal).trans rfl
  · exact (top_apply collapse (Arrow.mk inclusion) diagonal).trans rfl

example : Function.Surjective ((functor collapse).obj (Arrow.mk inclusion)).hom := by
  apply (surjective_iff_hasLiftingProperty collapse (Arrow.mk inclusion)).2
  refine ⟨fun {t} {b} sq ↦ CommSq.HasLift.mk' ⟨↾fun _ ↦ t false, ?_, ?_⟩⟩
  · ext x
    change t false = t x
    apply Option.some.inj
    exact (types_congr_hom sq.w false).trans (types_congr_hom sq.w x).symm
  · ext x
    cases x
    exact types_congr_hom sq.w false

example : ¬ Function.Surjective ((functor collapse).obj (Arrow.mk constant)).hom := by
  intro h
  have sq : CommSq negativeTop collapse constant negativeBottom := ⟨rfl⟩
  obtain ⟨s, _, hs⟩ := Types.exists_of_isPullback (isPullback collapse (Arrow.mk constant))
    negativeBottom negativeTop sq.w.symm
  obtain ⟨l, hl⟩ := h s
  change Unit ⟶ Bool at l
  have ht : collapse ≫ l = negativeTop :=
    (top_apply collapse (Arrow.mk constant) l).symm.trans
      ((congrArg (top collapse (Arrow.mk constant)) hl).trans hs)
  have hfalse : l () = true := types_congr_hom ht false
  have htrue : l () = false := types_congr_hom ht true
  exact Bool.noConfusion (hfalse.symm.trans htrue)

end HigherToposTheory.Examples.OrdinaryLiftingTestFunctor
