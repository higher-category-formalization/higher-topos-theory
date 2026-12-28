module
public import HigherToposTheory.Chapter7.WielandToggleBase
public import HigherToposTheory.Chapter7.WielandFourCutLeg

/-!
# Evaluating the natural family of nested cuts on simplex generators
-/

public section
open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Exchange Permutation ShuffleWeight.Sum Primitive ShuffleBasis

/-- Transport the identity simplex calculation along an arbitrary simplex map. -/
theorem fourFamily_leaf {n j : ℕ} {m : SimplexCategory} (k s t : ℕ) (hn : k + (s + t) = n)
    (z x y : ZMod 2) (β : ⦋j⦌ ⟶ m) :
    fourFamily k s t hn z x y m j (leaf β) = fourCut k s t hn z x y β := by
  have e := four_leg k s t hn z x y j ⦋j⦌ (stdSimplex.objEquiv.symm (𝟙 ⦋j⦌))
  rw [Equiv.apply_symm_apply] at e
  erw [leaf, ← ModuleCat.comp_apply, Category.assoc, four_natural, ← Category.assoc,
    e, ModuleCat.comp_apply, ModuleCat.ofHom_apply,
    LinearMap.toSpanSingleton_apply, one_smul, four_map, Category.id_comp]

/-- Termwise agreement with the natural family suffices for the cut prescription. -/
theorem OnCuts.of_fourFamily {B : Nested complex}
    (h : ∀ n k s t hn z x y m j,
      (B n k s t hn z x y (1 : ZMod 2)).val m j = fourFamily k s t hn z x y m j) :
    OnCuts B := by
  intro n k s t hn z x y m j β
  rw [h, fourFamily_leaf]

end HigherToposTheory.WielandTower.FourOp.Specialize
