module

import HigherToposTheory.Chapter4.DiscreteHomReplacement
import all Examples.DiscreteOppositeRestriction

/-!
Use the two distinct parallel arrows as actual diagrams on `[1]`. The cone
from the source and the cocone to the target have a moving leg. In each Hom
test the limit of the ordinary replacement is evaluated at the initial
object of its index. This tests the native criterion with real replacements.
-/

open CategoryTheory EnrichedOrdinaryCategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory HigherToposTheory.DiscreteIndex HigherToposTheory.StrictEnrichedCocone
open scoped Simplicial

namespace HigherToposTheory.Examples.DiscreteHomReplacement

noncomputable section

open HigherToposTheory.Examples.DiscreteOppositeRestriction (C leg leg_ne zero one)

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local instance : HasTerminal (Presheaves (EnrichedCat.of SSet.{0} (DiscreteSimplicialIndex (Fin 2)))) :=
  hasTerminal_nativePresheaves _

local instance : HasTerminal (Presheaves (EnrichedCat.of SSet.{0} (DiscreteSimplicialIndex (Fin 2))ᵒᵖ)) :=
  hasTerminal_nativePresheaves _

private def arrow (b : Bool) : Fin 2 ⥤ C := ComposableArrows.mk₁ (leg b)
private def left (b : Bool) := coneOfDiagramInitial isInitialBot (arrow b)
private def right (b : Bool) := coconeOfDiagramTerminal isTerminalTop (arrow b)

theorem left_ne : (show zero ⟶ one from (left false).π.app ⊤) ≠ (left true).π.app ⊤ :=
  leg_ne

theorem right_ne : (show zero ⟶ one from (right false).ι.app ⊥) ≠ (right true).ι.app ⊥ :=
  leg_ne

private theorem test {J : Type} [SmallCategory J] {j : J} (hj : IsInitial j)
    {G : J ⥤ SSet.{0}} (c : Cone G) (hc : IsIso (c.π.app j))
    (T : InjectiveFibrantReplacement G) : IsHomotopyLimit c := by
  refine ⟨T, ?_⟩
  let e := (limit.isLimit T.diagram).conePointUniqueUpToIso (limitOfDiagramInitial hj T.diagram)
  let : IsIso (limit.π T.diagram j) := inferInstanceAs (IsIso e.hom)
  rw [← weakEquivalence_postcomp_iff _ (limit.π T.diagram j), InjectiveFibrantReplacement.comparison,
    limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app]
  let : WeakEquivalence (T.hom.app j) := (weakEquivalence_iff _).2 (T.weakEquivalence j)
  infer_instance

/-- The cone with moving leg is a native homotopy limit. -/
theorem movingLimit (b : Bool) : (ordinaryStrictCone (left b)).ExhibitsHomotopyLimit := by
  apply (exhibitsHomotopyLimit_iff _).2
  intro W
  obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement
    (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched (arrow b))) (op W))
  have h : IsIso ((left b).π.app ⊥) := by
    change IsIso ((arrow b).map (isInitialBot.to (⊥ : Fin 2)))
    rw [IsInitial.to_self]
    infer_instance
  exact test isInitialBot _ ((enrichedHomFunctor SSet.{0} C W).map_isIso ((left b).π.app ⊥))
    (covariantReplacement W R)

/-- The cocone with moving leg is a native homotopy colimit. -/
theorem movingColimit (b : Bool) : (ordinaryStrictCocone (right b)).ExhibitsHomotopyColimit := by
  apply (exhibitsHomotopyColimit_iff _).2
  intro W
  obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement
    (homConeTarget (F := discreteIndexEnriched (arrow b)) W)
  have h : IsIso ((right b).ι.app ⊤) := by
    change IsIso ((arrow b).map (isTerminalTop.from (⊤ : Fin 2)))
    rw [IsTerminal.from_self]
    infer_instance
  exact test (IsTerminal.op (Fin 2) isTerminalTop) _
    (((eHomFunctor SSet.{0} C).flip.obj W).map_isIso ((right b).ι.app ⊤).op)
    (contravariantReplacement W R)

end

end HigherToposTheory.Examples.DiscreteHomReplacement
