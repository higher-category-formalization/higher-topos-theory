module

import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
import HigherToposTheory.Chapter5.FiniteKanComplexLoops

/-!
# A finite basis for high relative homology of the circle mapping cylinder

Use the finite simplicial circle as source and its original Kan replacement as target.
A large enough degree is simultaneously above the target homology bound and at least
the dimension of the finite source.
-/

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

example :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ f : simplicialLoopCircle.{u} ⟶ circleKan.{u}.obj,
      simplicialGeometricWeakEquivalences f ∧
        ∃ n r : ℕ, Nonempty (Module.Basis (Fin r) ℤ
          ((mappingCylinderPair f).homology (C := AddCommGrpCat.{u}) R (n + 1))) := by
  obtain ⟨f, hf⟩ := exists_geometricWeakEquivalence_circleKan.{u}
  obtain ⟨a, ha⟩ := simplicialLoopCircle.{u}.hasDimensionLT_of_finite
  obtain ⟨b, _, hb⟩ :=
    exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces circleKan.{u}
      isCompactObject_circleKan
  let n := max a b
  have : simplicialLoopCircle.{u}.HasDimensionLT (n + 1) :=
    simplicialLoopCircle.{u}.hasDimensionLT_of_le a (n + 1)
      (le_trans (le_max_left _ _) (Nat.le_succ n))
  exact ⟨f, hf, n, exists_basis_integralMappingCylinderHomology_of_isZero n
    circleKan isCompactObject_circleKan f
    (hb _ (le_trans (le_max_right _ _) (Nat.le_succ n)))⟩

end HigherToposTheory
