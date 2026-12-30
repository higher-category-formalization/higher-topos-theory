module

import HigherToposTheory

/-!
Root export and downstream `module` visibility check for
`HigherToposTheory.Chapter7.NegativeSphereHomotopyDimension`.
-/

open HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``HigherToposTheory.nonempty_edge_openSubterminal_bot_iff_isEmpty,
    ``HigherToposTheory.hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty,
    ``HigherToposTheory.exists_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty,
    ``HigherToposTheory.forall_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty,
    ``HigherToposTheory.coveringDim_homotopyDim_sphereExtension_bot_tfae,
    ``HigherToposTheory.coveringDim_homotopyDim_sphereExtension_bot_at_tfae,
    ``HigherToposTheory.HasHomotopyDimensionLE.hasSphereExtensionPropertyWithBot,
    ``HigherToposTheory.coveringDim_homotopyDim_sphereExtension_withBot_tfae,
    ``HigherToposTheory.exists_hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff,
    ``HigherToposTheory.hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff,
    ``HigherToposTheory.coveringDim_le_iff_hasSphereExtensionPropertyWithBot]

-- Downstream check at symbolic universe `u`: unified `WithBot ℕ` TFAE works directly.
example {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (n : WithBot ℕ)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    (h : HasHomotopyDimensionLE
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n) :
    HasSphereExtensionPropertyWithBot X n :=
  h.hasSphereExtensionPropertyWithBot ht le_rfl
