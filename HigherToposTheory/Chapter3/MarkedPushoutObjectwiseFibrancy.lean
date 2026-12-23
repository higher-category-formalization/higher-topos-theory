module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
public import HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import Mathlib.CategoryTheory.Limits.Types.Pushouts

public section

open CategoryTheory HomotopicalAlgebra Limits SSet MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem pushoutObjects_cover {A B C P : SmallSimplicialCategory.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    (s : IsPushout i j l r) (x : P) :
    (∃ b, l.obj b = x) ∨ ∃ c, r.obj c = x := by
  let := simplicialCategoryObjects_preservesColimits.{u}
  exact Types.eq_or_eq_of_isPushout (s.map simplicialCategoryObjects) x

variable [ModelCategory MarkedSSet.{u}]

/-- Fibrancy for the original marked projective model is exactly
objectwise fibrancy in the absolute Cartesian marked model. -/
theorem isFibrant_projective_iff_values {B : SmallSimplicialCategory.{u}}
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hP : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    (hM : fibrations MarkedSSet.{u} =
      (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (F : MarkedSimplicialPresheafDiagram B) :
    IsFibrant F ↔ ∀ b : B, IsFibrant (F.value b) := by
  rw [isFibrant_iff, fibration_iff, hP]
  change (∀ b : B, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
    (component (terminal.from F) b)) ↔ _
  simp only [← hM, ← fibration_iff]
  refine forall_congr' (fun b ↦ ?_)
  let e := evaluate b
  let : e.IsRightAdjoint := (freeMarkedEvaluationAdjunction b).isRightAdjoint
  have hT : IsTerminal ((⊤_ (MarkedSimplicialPresheafDiagram B)).value b) :=
    IsTerminal.isTerminalObj e _ terminalIsTerminal
  exact (isFibrant_iff_of_isTerminal (component (terminal.from F) b) hT).symm

/-- Fibrancy of the exact glued diagram is detected on both parts of an
enriched pushout. -/
theorem isFibrant_projective_of_pushoutValues {A B C P : SmallSimplicialCategory.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    (s : IsPushout i j l r) [ModelCategory (MarkedSimplicialPresheafDiagram P)]
    (hP : fibrations (MarkedSimplicialPresheafDiagram P) = projectiveFibrations P)
    (hM : fibrations MarkedSSet.{u} =
      (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (F : MarkedSimplicialPresheafDiagram P)
    (hl : ∀ b : B, IsFibrant (((restrict l).obj F).value b))
    (hr : ∀ c : C, IsFibrant (((restrict r).obj F).value c)) :
    IsFibrant F := by
  apply (isFibrant_projective_iff_values hP hM F).2
  intro x
  obtain ⟨b, rfl⟩ | ⟨c, rfl⟩ := pushoutObjects_cover s x
  · exact hl b
  · exact hr c

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
