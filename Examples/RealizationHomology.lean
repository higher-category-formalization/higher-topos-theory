module

import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter5.RealizationHomology

/-!
# Singular homology of the realized circle and its mapping-cylinder pair

Use the realization comparisons to transport the absolute and relative homological bounds
from the simplicial circle and its Kan replacement.
-/

open CategoryTheory Limits

universe u

namespace HigherToposTheory

example :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    let H n := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj R
    ∃ d : ℕ, (∀ n, Module.Finite ℤ ((H n).obj (SSet.toTop.obj circleKan.{u}.obj))) ∧
      ∀ n, d ≤ n → IsZero ((H n).obj (SSet.toTop.obj circleKan.{u}.obj)) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  obtain ⟨d, hfin, hzero⟩ :=
    exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces circleKan.{u}
      isCompactObject_circleKan
  refine ⟨d, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have : Module.Finite ℤ ((SSet.homologyFunctor R n).obj circleKan.{u}.obj) := hfin n
    let e := (simplicialHomologyIsoSingularHomology R n).app circleKan.{u}.obj
    exact Module.Finite.of_surjective e.hom.hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)
  · exact (hzero n hn).of_iso ((simplicialHomologyIsoSingularHomology R n).app circleKan.{u}.obj).symm

example :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ f : simplicialLoopCircle.{u} ⟶ circleKan.{u}.obj,
      let P := realizationSingularPair.obj (mappingCylinderPair f)
      ∃ d : ℕ, ∀ n, d ≤ n → IsZero (P.homology R n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  obtain ⟨f, _⟩ := exists_geometricWeakEquivalence_circleKan.{u}
  obtain ⟨d, _, hzero⟩ :=
    exists_finite_bound_integralMappingCylinderHomology circleKan isCompactObject_circleKan f
  exact ⟨f, d, fun n hn ↦ (hzero n hn).of_iso
    ((relativeSimplicialHomologyIsoSingularHomology R n).app (mappingCylinderPair f)).symm⟩

end HigherToposTheory
