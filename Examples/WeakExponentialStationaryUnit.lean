module

import HigherToposTheory.Chapter4.WeakExponentialLimit.StationarySymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all Examples.WeakExponentialExponentMate
import all Examples.WeakExponentialCofinalUnit

/-!
# Global readback on the four-element chain

Take minimum and target `1`. The unit moves on `0 ⟶ 3`. In this example
the relative homotopy over the projection forces equality on the entire
twisted indexing set, not only at the identity labels.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

local instance : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op

private theorem movingStationaryUnit :
    ∃ (η : AdjunctionUnitTransformation L R) (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R)),
      η.IsUnit ∧ (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge ∧
      (η.component (point 0)).edge ≠ (η.component (point 3)).edge ∧
      (∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge) ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 0) (η.component (point 0)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 3) (η.component (point 3)).edge ∧
      ∃ hz he, mappingEndPoint (twistedCylinder η.h) hz he = t := by
  obtain ⟨η, hu, ht, t, s, hz, he, hη, hs, H, hH, hc, _⟩ :=
    chosen.exists_stationary_symmetricUnit (point 1) interchange
  refine ⟨η, t, hu, unitAtZero_moves _, ?_, hη, ht _, ht _, ?_⟩
  · intro h
    have eq := (η.component (point 0)).src_eq
    rw [h, (η.component (point 3)).src_eq] at eq
    exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective eq)
  · have := mono_twistedArrowProjection_nerve A
    have h : H = fst _ _ ≫ s := by
      apply (cancel_mono (twistedArrowProjection C)).1
      rw [hH.2.1, Category.assoc]
    rw [hc, h, ι₀_fst_assoc]
    exact ⟨hz, he, hs⟩

/-- Apply the specified adjunction to the original cocone over `0 ⟶ 2`. -/
private theorem movingSymmetricAdjunction :
    IsQuasicategoryLeftAdjoint L R ∧
    L.app (op ⦋0⦌) (point 0) ≠ L.app (op ⦋0⦌) (point 3) ∧
    IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ R) := by
  have ha := chosen.symmetricAdjunction (point 1) interchange
  obtain ⟨_, _, _, _, _, _, _, hL, _⟩ := movingEndUnits
  exact ⟨ha, hL, isLimitDiagram_exponential_of_isColimit originalDiagram
    ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩) R ha⟩

end WeakExponentialExponentMateExamples
