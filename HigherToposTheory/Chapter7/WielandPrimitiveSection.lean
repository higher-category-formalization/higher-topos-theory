module

public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandModelFill

/-!
# Transfer from ordinary to normalized simplex chains

A primitive constructed on ordinary chains can be restricted along the
normalization section. Naturality of the section preserves compatibility
with all simplex maps, including degeneracies.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

/-- The section of the projection to normalized chains commutes with simplicial maps. -/
theorem section_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    normalizedChainComplexMap f R ≫ Y.fromNormalizedChainComplex R =
      X.fromNormalizedChainComplex R ≫ chainComplexMap f R := by
  rw [← cancel_epi (X.toNormalizedChainComplex R),
    toNormalizedChainComplex_normalizedChainComplexMap_assoc,
    toNormalizedChainComplex_fromNormalizedChainComplex, ← Category.assoc,
    toNormalizedChainComplex_fromNormalizedChainComplex, chainComplexMap_PInfty]

/-- The normalized chain represented by the identity simplex of dimension `i`. -/
noncomputable def gen (i : ℕ) : R ⟶ (K.obj ⦋i⦌).X i :=
  (stdSimplex.{0}.obj ⦋i⦌).ιNormalizedChainComplex (stdSimplex.objEquiv.symm (𝟙 ⦋i⦌))

end HigherToposTheory.WielandTower.FourOp.Primitive
