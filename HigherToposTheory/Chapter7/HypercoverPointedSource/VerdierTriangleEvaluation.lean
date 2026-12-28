module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-! Evaluation of the common path witness supplied by a comparison triangle. -/

open CategoryTheory Opposite SSet MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.HoyoisEquivalenceRecognition

/-- Evaluating the cotensor of a Kan complex by a triangle at any of its
vertices is a trivial Kan fibration. -/
public theorem triangleEvaluation_trivialKanFibration (Y : SSet.{u}) [Y.KanComplex]
    (k : (Δ[2] : SSet.{u}) _⦋0⦌) : trivialKanFibrations (evalAtVertex k Y) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← pre_const_comp_pointCotensor]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _).2
    (anodyneExtensions.rlp_pre (anodyneExtensions_vertex_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex _)))

end HigherToposTheory.HoyoisEquivalenceRecognition
