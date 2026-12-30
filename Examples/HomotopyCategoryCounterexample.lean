module

import HigherToposTheory.Chapter4.HomotopyCategoryCounterexample

/-!
The equivalence of H-enriched homotopy categories in the counterexample to HTT Remark 1.1.3.8 is not
induced by a functor of topological categories, in either direction. The proof uses
the sign action: for multiplication by two on `ℤ/4` with trivial action, the odd object `1` passes
the test which every odd object fails when the action is by the sign.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.AbelianCrossedModule

namespace HomotopyCategoryCounterexampleExamples

/-- No functor from the split to the twisted topological category is an equivalence. -/
example (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0}
    split.topologicalCategory twisted.topologicalCategory) :
    ¬ TopologicalCategory.IsGeometricEquivalence F :=
  fun h ↦ not_areEquivalent_topologicalCategory (.rel _ _ ⟨F, h⟩)

/-- No functor from the twisted to the split topological category is an equivalence. -/
example (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0}
    twisted.topologicalCategory split.topologicalCategory) :
    ¬ TopologicalCategory.IsGeometricEquivalence F :=
  fun h ↦ not_areEquivalent_topologicalCategory (.symm _ _ (.rel _ _ ⟨F, h⟩))

/-- Multiplication by two on `ℤ/4`, with trivial action. -/
def untwisted : AbelianCrossedModule.{0} where
  Base := ZMod 4
  Fiber := ZMod 4
  boundary := AddMonoidHom.mulLeft 2
  act _ := AddMonoidHom.id _
  act_zero _ := rfl
  act_add _ _ _ := rfl
  boundary_act _ _ := rfl
  act_boundary _ _ := rfl

/-- With trivial action, the odd object `1` has an arrow `x : 0 ⟶ 1 + 1` fixed by it. -/
example : ∃ (g : untwisted.Base) (x : untwisted.Fiber), (¬ ∃ a, g = untwisted.boundary a) ∧
    g + g = untwisted.boundary x ∧ untwisted.act g x = x :=
  (by decide : ∃ g x : ZMod 4, (¬ ∃ a, g = 2 * a) ∧ g + g = 2 * x ∧ x = x)

/-- With the sign action, no odd object has such an arrow. -/
example : ¬ ∃ g x : ZMod 4, (¬ ∃ a, g = 2 * a) ∧ g + g = 2 * x ∧ signAct g x = x := by
  decide

end HomotopyCategoryCounterexampleExamples
