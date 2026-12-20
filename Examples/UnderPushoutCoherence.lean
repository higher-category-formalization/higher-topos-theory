module

import HigherToposTheory.Chapter1.UnderPushoutCoherence
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! Start with a Boolean object rooted at `false` by `Unit`. Enlarge the root first
to `Bool` and then to `Option Bool`. The old point `true` stays separate from the
new root point `none`, as witnessed by a map out of the iterated pushout. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory.UnderPushoutCoherence

namespace HigherToposTheoryExamples.UnderPushoutCoherence

noncomputable section

private def point : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false
private abbrev rootedBool : Under (Unit : Type) := Under.mk point
private def firstRootMap : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false
private def secondRootMap : (Bool : Type) ⟶ Option Bool := ↾Option.some

private def markOld : (Bool : Type) ⟶ Option (Option Bool) :=
  ↾fun b ↦ if b then none else some (some false)
private def markMiddle : (Bool : Type) ⟶ Option (Option Bool) := ↾fun b ↦ some (some b)
private def markNew : (Option Bool : Type) ⟶ Option (Option Bool) := ↾Option.some

private def readFirst : pushout rootedBool.hom firstRootMap ⟶ Option (Option Bool) :=
  pushout.desc markOld markMiddle rfl

private def readSecond :
    pushout (pushout.inr rootedBool.hom firstRootMap) secondRootMap ⟶ Option (Option Bool) :=
  pushout.desc readFirst markNew (by
    erw [readFirst, pushout.inr_desc]
    rfl)

example :
    let comparison := ((Under.pushoutComp firstRootMap secondRootMap).hom.app rootedBool).right
    readSecond (comparison (pushout.inl rootedBool.hom (firstRootMap ≫ secondRootMap) true)) = none ∧
      readSecond (comparison (pushout.inr rootedBool.hom (firstRootMap ≫ secondRootMap) none)) =
        some none := by
  dsimp only
  constructor
  · have evalOld : pushout.inl rootedBool.hom (firstRootMap ≫ secondRootMap) ≫
        ((Under.pushoutComp firstRootMap secondRootMap).hom.app rootedBool).right ≫ readSecond =
        markOld := by
      erw [← Category.assoc, inl_pushoutComp firstRootMap secondRootMap rootedBool,
        Category.assoc, readSecond, pushout.inl_desc, readFirst, pushout.inl_desc]
    exact ConcreteCategory.congr_hom evalOld true
  · have evalNew : pushout.inr rootedBool.hom (firstRootMap ≫ secondRootMap) ≫
        ((Under.pushoutComp firstRootMap secondRootMap).hom.app rootedBool).right ≫ readSecond =
        markNew := by
      erw [← Category.assoc, inr_pushoutComp firstRootMap secondRootMap rootedBool,
        readSecond, pushout.inr_desc]
    exact congrArg (fun (read : (Option Bool : Type) ⟶ Option (Option Bool)) ↦ read none) evalNew

end

end HigherToposTheoryExamples.UnderPushoutCoherence
