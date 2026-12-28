module

public import HigherToposTheory.Chapter7.WielandFourCutBase

/-!
# Extensionality on normalized simplex generators
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Primitive Exchange

/-- A four-output operation is determined by its values on simplex generators. -/
public theorem op_ext {n : ℕ} {u v : Exchange.R ⟶ complex.X n}
    (h : ∀ (m : SimplexCategory) (j : ℕ) (β : ⦋j⦌ ⟶ m),
      (u (1 : ZMod 2)).val m j (leaf β) = (v (1 : ZMod 2)).val m j (leaf β)) :
    u = v := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  apply Subtype.ext
  funext m j
  apply (Δm m).normalizedChainComplex_hom_ext
  intro a _
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  specialize h m j (stdSimplex.objEquiv a)
  unfold leaf Primitive.gen at h
  have e := ι_normalizedChainComplexMap_f (stdSimplex.map (stdSimplex.objEquiv a)) R
    (n := j) (stdSimplex.objEquiv.symm (𝟙 ⦋j⦌))
  erw [e, show (stdSimplex.map (stdSimplex.objEquiv a)).app _ (stdSimplex.objEquiv.symm
    (𝟙 ⦋j⦌)) = a from stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv a))] at h
  exact h

end HigherToposTheory.WielandTower.FourOp.Specialize
