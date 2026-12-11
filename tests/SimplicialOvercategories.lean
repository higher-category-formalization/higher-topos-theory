import HigherToposTheory

/-! Regression for the positive-dimensional diagram and face from Book PR #49. -/

open CategoryTheory
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory

namespace OvercategoryWitness

private def ordinal : ⦋3⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => if i.val = 0 then 0 else if i.val = 3 then 2 else 1
      monotone' := by decide }

private def edge : ⦋1⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkOfLe 1 2 (by decide)

private def face : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0

private def vertex : ⦋0⦌ ⟶ ⦋2⦌ := ⦋0⦌.const ⦋2⦌ 1

private def diagram : (Δ[1] : SSet.{2}) ⟶ Δ[2] := SSet.stdSimplex.map edge

private noncomputable def extension : simplicialJoin (Δ[1] : SSet.{2}) Δ[1] ⟶ Δ[2] :=
  (simplicialJoinStdIso 1 1).hom ≫ SSet.stdSimplex.map ordinal

private theorem right_restriction :
    simplicialJoinInr (Δ[1] : SSet.{2}) Δ[1] ≫ extension = diagram := by
  unfold extension diagram
  rw [← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp]
  exact congrArg (SSet.stdSimplex.{2}.map) (show
    AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌ ≫ ordinal = edge by
      apply SimplexCategory.Hom.ext_one_left <;> rfl)

private noncomputable def lift : (Δ[1] : SSet.{2}) ⟶ simplicialOvercategory diagram :=
  (simplicialOvercategoryStdHomEquiv diagram ⦋1⦌).symm ⟨extension, right_restriction⟩

private theorem extracted :
    (simplicialOvercategoryStdHomEquiv diagram ⦋1⦌ lift).val = extension :=
  congrArg Subtype.val
    ((simplicialOvercategoryStdHomEquiv diagram ⦋1⦌).apply_symm_apply
      ⟨extension, right_restriction⟩)

example : simplicialJoinInl (Δ[0] : SSet.{2}) Δ[1] ≫
    (simplicialOvercategoryStdHomEquiv diagram ⦋0⦌
      (SSet.stdSimplex.map face ≫ lift)).val = SSet.stdSimplex.map vertex := by
  rw [simplicialOvercategoryStdHomEquiv_naturality, extracted, ← Category.assoc,
    simplicialJoinInl_naturality]
  unfold extension
  rw [Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl,
    ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (SSet.stdSimplex.{2}.map)
  ext i
  fin_cases i
  rfl

end OvercategoryWitness
