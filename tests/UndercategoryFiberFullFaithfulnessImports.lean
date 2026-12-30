module

import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness

/-! The narrow module supplies the comparison together with the Kan property of both fibers
and the projection equation, so a cocone in the image lifts to the original category. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : SimplicialMap.IsFullyFaithful q) (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber (p ≫ q) (x ≫ q)) :
    (simplicialUndercategoryFiber p x).KanComplex ∧
      ∃ z : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p,
        z ≫ simplicialUndercategoryProjection p = x := by
  obtain ⟨t, -, -⟩ := hq.hasSimplicialHomotopyInverse_undercategoryFiberPostcomp p x
  refine ⟨kanComplex_simplicialUndercategoryFiber p x, c ≫ t ≫ Limits.pullback.fst _ _, ?_⟩
  rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc t,
    ← Category.assoc c, stdSimplex.isTerminalObj₀.hom_ext (c ≫ t ≫ _) (𝟙 _), Category.id_comp]

example : List Lean.Name :=
  [``hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff]
