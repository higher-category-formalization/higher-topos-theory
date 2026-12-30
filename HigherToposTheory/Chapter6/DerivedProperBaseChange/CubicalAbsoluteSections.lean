module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.RawDerivedBoundary

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison

/-!
# Literal cubical inputs to the ordinary and singular section comparison

The topology is supplied by the exact cubical geometry checkpoint
d3bde5713e0884cf9d234887c34cf4a49601b5e8. The resulting map is the absolute
restriction comparison required by the whole-stage and stage-box receiver.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Opposite Pretriangulated
open HigherToposTheory OpenExtensionByZero SingularCochainSheaf ProperBaseChangeCounterexample

namespace HigherToposTheory.DerivedProperBaseChange

local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _

/-- Every literal cubical open has the actual absolute restriction comparison
for its closed-boundary pair, including the whole stage and all stage boxes. -/
def cubeAbsoluteSectionComparison {m : ℕ} (U : Opens (CubeSpace m)) :
    AbsoluteSectionComparison (cubeInterior m) U := by
  let V := cubeInterior m
  let B := boundarySpace V
  have : PseudoMetrizableSpace (CubeSpace m) :=
    inferInstanceAs (PseudoMetrizableSpace (UnitCube m))
  have : PseudoMetrizableSpace B := by
    change PseudoMetrizableSpace {x : UnitCube m // x ∉ V}
    infer_instance
  have hX : LocallyContractibleSpace (CubeSpace m) := by
    let := unitCubeStronglyLocallyContractible m
    exact StronglyLocallyContractibleSpace.locallyContractible
  have hB : LocallyContractibleSpace B := by
    let e : B ≃ₜ unitCubeBoundary m := Homeomorph.setCongr (compl_compl (unitCubeBoundary m))
    let := e.isOpenEmbedding.stronglyLocallyContractibleSpace
    exact StronglyLocallyContractibleSpace.locallyContractible
  exact absoluteSectionComparison_singular V U (quasiIso_sheafAugmentation hX)
    (quasiIso_sheafAugmentation hB)

/-- The corresponding isomorphism on the relative vertices intertwines the
ordinary and singular connecting homomorphisms at each literal cubical open. -/
theorem cubeAbsoluteSectionComparison_connecting {m : ℕ} (U : Opens (CubeSpace m)) (d : ℤ) :
    let c := cubeAbsoluteSectionComparison U
    let e := c.exists_triangleIso.choose
    (DerivedCategory.homologyFunctor _ d).map c.boundary.hom ≫
      DerivedCategory.HomologySequence.δ (singularPairTriangle (literalBoundaryPair (cubeInterior m) U)) d (d + 1) =
    DerivedCategory.HomologySequence.δ (ordinarySectionTriangle (cubeInterior m) U) d (d + 1) ≫
      (DerivedCategory.homologyFunctor _ (d + 1)).map e.hom.hom₁ := by
  intro c e
  rw [← c.exists_triangleIso.choose_spec.2]
  exact (DerivedCategory.homologyFunctor _ 0).homologySequenceδ_naturality e.hom d (d + 1) rfl

end HigherToposTheory.DerivedProperBaseChange
