module

public import HigherToposTheory.Chapter7.WielandPrimitiveSection
import Mathlib.Algebra.Category.ModuleCat.EpiMono

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Primitive

/-- Every normalized zero-chain of the point is zero or the unique vertex. -/
public theorem point_gen :
    ∃ x : ((K.obj ⦋0⦌).X 0 : Type), ∀ y : ((K.obj ⦋0⦌).X 0 : Type), y = 0 ∨ y = x := by
  have h : Epi (gen 0) := by
    constructor
    intro Z f g e
    apply (stdSimplex.{0}.obj ⦋0⦌).normalizedChainComplex_hom_ext
    intro v _
    have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    rw [hv]
    exact e
  refine ⟨gen 0 (1 : ZMod 2), fun y => ?_⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (gen 0)).mp h y
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · exact Or.inl (map_zero (gen 0).hom)
  · exact Or.inr rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
