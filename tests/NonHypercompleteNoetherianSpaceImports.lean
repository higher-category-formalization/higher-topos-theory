module

import HigherToposTheory.Chapter7.ChainSheaves
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace

open HigherToposTheory SequenceChains

example : List Lean.Name := [
  ``IsChainHomotopy,
  ``IsChainContraction,
  ``exists_filler_of_isChainContraction,
  ``not_isFinal_chainDiagram,
  ``IsChainSheaf.exists_sheaf,
  ``IsChainSheaf.isFinal_of_isChainContraction,
  ``IsChainSheaf.hypercompletion_ne_top,
  ``PseudoSphere.isOpen_iff,
  ``PseudoSphere.isLeast_nhds,
  ``PseudoSphere.krullDim_eq_omega0,
  ``hypercompletion_sheavesOfSpace_pseudoSphere_ne_top,
  ``not_hasEnoughPoints_sheavesOfSpace_pseudoSphere,
  ``not_isLocallyOfHomotopyDimensionLE_sheavesOfSpace_pseudoSphere,
  ``exists_sheaf_pseudoSphere_isFinal_nhds]

/-- The open subsets of the infinite pseudosphere are visible as lower sets. -/
example (x : PseudoSphere) : IsOpen {y | y ≤ x} :=
  PseudoSphere.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic x)

/-- The order can be decided from the definition. -/
example : (⟨3, true⟩ : PseudoSphere) ≤ ⟨2, false⟩ := .inr (by decide)
