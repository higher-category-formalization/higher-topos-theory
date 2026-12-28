module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedStrictification
import all HigherToposTheory.Chapter7.VerdierMarkedIndex

/-! Common original strict refinements give common targets in the marked
nerve's ordinary homotopy category. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

theorem strictMarkedComponentFunctor_joint :
    ∀ p q : (MarkedSourceNerve a).HomotopyCategory,
      ∃ (w : (MarkedSourceNerve a).HomotopyCategory) (_ : p ⟶ w) (_ : q ⟶ w), True := by
  intro p q
  induction p using SSet.HomotopyCategory.rec with | mk p
  induction q using SSet.HomotopyCategory.rec with | mk q
  obtain ⟨p, rfl⟩ := strict_marked_vertex_surj a p
  obtain ⟨q, rfl⟩ := strict_marked_vertex_surj a q
  let A := HypercoverIndex.ObjectClass.split J X
  obtain ⟨w, ⟨r⟩, ⟨s⟩⟩ := VerdierClasses.marked_joint (A := A) (V := a) p q
  exact ⟨SSet.HomotopyCategory.mk (markedVertex a w), SSet.HomotopyCategory.homMk (strictNerveEdge a r),
    SSet.HomotopyCategory.homMk (strictNerveEdge a s), trivial⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
