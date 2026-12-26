module

import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
import HigherToposTheory.Chapter5.FiniteKanComplexLoops

/-!
# Relative integral homology of a mapping cylinder with finite source

The simplicial circle maps into its Kan replacement. The relative bound applies to the
actual cylinder of that map.
-/

open CategoryTheory Limits
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

example :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ f : simplicialLoopCircle.{u} ⟶ circleKan.{u}.obj,
      simplicialGeometricWeakEquivalences f ∧
        ∃ d : ℕ, (∀ n, Module.Finite ℤ
          ((mappingCylinderPair f).homology (C := AddCommGrpCat.{u}) R n)) ∧
          ∀ n, d ≤ n → IsZero ((mappingCylinderPair f).homology R n) := by
  obtain ⟨f, hf⟩ := exists_geometricWeakEquivalence_circleKan.{u}
  exact ⟨f, hf, exists_finite_bound_integralMappingCylinderHomology circleKan
    isCompactObject_circleKan f⟩

end HigherToposTheory
