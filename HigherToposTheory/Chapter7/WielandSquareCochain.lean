module

public import HigherToposTheory.Chapter7.WielandSquarePrimitive
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The square primitive on normalized cochains

The path used to represent a loop need not be closed. Both terms of the
primitive preserve normalization and commute with simplex restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The corrected square acts on all normalized mod-two cochains. -/
def sqPrimitive (i n : ℕ) : cochains (ZMod 2) n ⟶ cochains (ZMod 2) (n + i) where
  app k := TypeCat.ofHom fun a ↦
    ⟨sqPrimitiveFun i n a.val, by
      intro β hβ
      rw [sqPrimitiveFun, Pi.add_apply, isNormalized_steenrodSqFun i n a.property β hβ,
        zero_add]
      split
      · exact isNormalized_cupKFun _ a.property (isNormalized_cobdry a.property) β hβ
      · rfl⟩
  naturality k l θ := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext β
    change sqPrimitiveFun i n (fun α ↦ a.val (α ≫ θ.unop)) β =
      sqPrimitiveFun i n a.val (β ≫ θ.unop)
    simp only [sqPrimitiveFun, Pi.add_apply, steenrodSqFun_comp]
    split
    · rw [funext (cobdry_comp a.val θ.unop), cupKFun_comp]
    · rfl

@[simp]
lemma sqPrimitive_app_val (i n : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : (cochains (ZMod 2) n).obj k) :
    ((sqPrimitive i n).app k a).val = sqPrimitiveFun i n a.val := rfl

end HigherToposTheory.WielandTower
