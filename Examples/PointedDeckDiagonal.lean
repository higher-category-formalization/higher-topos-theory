module

import HigherToposTheory.Chapter7.PointedDeckDiagonal
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.BasedKanMappingLoops

/-! The pointed mapping space from the walking arrow is contractible for
every Kan target, including targets with nontrivial homotopy groups. -/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

example {X : SSet.{u}} [X.KanComplex] [X.IsPreconnected] (x : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (FunctorAccessibility.constantDiagramMap (Δ[1] : SSet.{u}) X) := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  apply (constantDiagramMap_weak_iff_weaklyContractible_pointedMaps v x).2
  rw [yonedaEquiv_symm_zero]
  change HigherToposTheory.IsWeaklyContractible (fixedSourceArrows x)
  have h := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_fixedSourceArrows_terminal x)
  apply (isWeaklyContractible_iff_shared _).2
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h)

end
