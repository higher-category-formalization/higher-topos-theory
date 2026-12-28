module

public import HigherToposTheory.Chapter7.WielandGlobalPrism
public import HigherToposTheory.Chapter7.WielandGlobalPull
public import HigherToposTheory.Chapter7.WielandGlobalNatural

/-!
# The prism on the universal cocycle

The simplexwise prism defines a normalized cochain on the Eilenberg–Mac Lane
space because evaluation commutes with pullback along every simplex map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis SimplicialEilenbergMacLane SimplicialSteenrod

/-- Evaluate a shifted four-output operation on the universal normalized cocycle. -/
noncomputable def emPrism {k : ℕ} (z : Obj (k+1)) (n i : ℕ) :
    EM n ⟶ cochains (ZMod 2) i where
  app _ := TypeCat.ofHom fun x ↦
    ⟨readLeaf (prismForm z (emForm x) i), fun l hl ↦ by
      rw [readLeaf, leaf_zero l hl, map_zero]⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext l
    change prismForm z (emForm ((EM n).map θ.unop.op x)) i (leaf l) =
      prismForm z (emForm x) i (leaf (l ≫ θ.unop))
    rw [← leaf_map, ← emForm_map θ.unop x]
    exact (ConcreteCategory.congr_hom
      (fourth_val_natural z (show k+1+i = k+(i+1) by omega) θ.unop (emForm x)) (leaf l)).symm

/-- Read the universal primitive on a simplex of its output degree. -/
theorem emPrism_apply {k n i : ℕ} {m : SimplexCategory} (z : Obj (k+1))
    (x : (EM n).obj (Opposite.op m)) (l : ⦋i⦌ ⟶ m) :
    ((emPrism z n i).app _ x).1 l = prismForm z (emForm x) i (leaf l) :=
  rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
