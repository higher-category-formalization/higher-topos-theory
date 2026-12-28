module

public import HigherToposTheory.Chapter7.WielandFourCutBase

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis

/-- A simplex map acts on a leaf by postcomposition. -/
theorem leaf_map {p : ℕ} {m l : SimplexCategory} (α : ⦋p⦌ ⟶ m) (f : m ⟶ l) :
    (K.map f).f p (leaf α) = leaf (α ≫ f) := by
  rw [leaf, leaf, K.map_comp, HomologicalComplex.comp_f]
  rfl

/-- A degenerate face contributes zero to the normalized chain. -/
theorem leaf_zero {p : ℕ} {m : SimplexCategory} (α : ⦋p⦌ ⟶ m) (h : ¬ Mono α) :
    leaf α = 0 := by
  let x : (Δm ⦋p⦌) _⦋p⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)
  have hx : (stdSimplex.map α).app _ x ∈ (Δm m).degenerate p := by
    rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_mono]
    change ¬ Mono (𝟙 _ ≫ α)
    rwa [Category.id_comp]
  have e := (ι_normalizedChainComplexMap_f (stdSimplex.map α) R x).trans
    ((Δm m).ιNormalizedChainComplex_eq_zero _ hx)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (1 : ZMod 2)

end HigherToposTheory.WielandTower.FourOp.Specialize
