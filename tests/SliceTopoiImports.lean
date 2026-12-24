module

import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposAdjointFunctors

/-!
The module on the geometric morphism of a slice gives the public names on slices of ∞-topoi. Slices
of slices are found without further imports. The adjoint functor theorem for ∞-topoi is in its own
module.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isInfinityTopos_simplicialOvercategory, ``isInfinityTopos_of_presheafEquivalence,
    ``IsInfinityTopos.of_categoricalEquivalences, ``IsInfinityTopos.hasSmallUniversalColimits,
    ``IsInfinityTopos.exists_rightAdjoints_slice, ``IsInfinityTopos.exists_geometricMorphism_slice,
    ``exists_rightAdjoint_simplicialOvercategoryProjection,
    ``IsQuasicategoryLeftAdjoint.exists_rightAdjoint_pullback_fst,
    ``IsInfinityTopos.exists_rightAdjoint]

-- A geometric morphism from an iterated slice.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (y : X _⦋0⦌)
    (z : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    Nonempty (GeometricMorphism.{u, u + 1} (simplicialOvercategory (SSet.const z :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y))) X) := by
  obtain ⟨π, -⟩ := hX.exists_geometricMorphism_slice y
  obtain ⟨ρ, -⟩ := (isInfinityTopos_simplicialOvercategory hX y).exists_geometricMorphism_slice z
  exact ⟨ρ.comp π⟩
