module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.RelativeBoundaryComparison
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalAbsoluteSections

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology

public noncomputable section

open CategoryTheory TopologicalSpace
open HigherToposTheory OpenExtensionByZero SingularCochainSheaf ProperBaseChangeCounterexample

namespace HigherToposTheory.DerivedProperBaseChange

/-- The actual ordinary and singular boundary triangles compare coherently
under shrinking on every finite cubical stage. -/
def cubeNaturalSectionTriangleComparison (m : ℕ) :
    NaturalSectionTriangleComparison (cubeInterior m) := by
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
  exact naturalSectionComparison V (quasiIso_sheafAugmentation hX) (quasiIso_sheafAugmentation hB)

end HigherToposTheory.DerivedProperBaseChange
