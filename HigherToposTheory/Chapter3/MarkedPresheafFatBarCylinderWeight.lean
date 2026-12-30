module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Insert a new initial vertex, extending an injective ordinal map
by the identity on that vertex. -/
def fatBarPrependOperator {p q : SemiSimplexCategory} (k : p ⟶ q) :
    ⦋p.len + 1⦌ₛ ⟶ ⦋q.len + 1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (Fin.cases 0 (fun i ↦ (SemiSimplexCategory.homEquiv k i).succ)) (by
      intro i j h
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl 0 h).elim
        | succ j => exact Fin.succ_pos _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ h).elim
        | succ j =>
          exact Fin.succ_lt_succ_iff.mpr
            ((SemiSimplexCategory.homEquiv k).strictMono (Fin.succ_lt_succ_iff.mp h))))

private theorem fatBarPrependOperator_zero {p q : SemiSimplexCategory} (k : p ⟶ q) :
    SemiSimplexCategory.homEquiv (fatBarPrependOperator k) 0 = 0 := rfl

private theorem fatBarPrependOperator_succ {p q : SemiSimplexCategory} (k : p ⟶ q)
    (i : Fin (p.len + 1)) :
    SemiSimplexCategory.homEquiv (fatBarPrependOperator k) i.succ =
      (SemiSimplexCategory.homEquiv k i).succ := rfl

local notation "I" => SemiSimplexCategory.toSimplexCategory

/-- Join a simplex of the sharp interval with the old barycentric
parameter, using the new initial vertex on the initial segment. -/
def fatBarCylinderParameter {q : SemiSimplexCategory} {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj d) (s : (stdSimplex.{u}.obj ((I).obj q)).obj d) :
    (stdSimplex.{u}.obj ((I).obj ⦋q.len + 1⦌ₛ)).obj d :=
  SSet.stdSimplex.objMk
    { toFun := fun i ↦ if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then 0
        else ((SSet.stdSimplex.objEquiv s).toOrderHom i).succ
      monotone' := by
        intro i j hij
        by_cases hi : (SSet.stdSimplex.objEquiv t).toOrderHom i = 0
        · simp only [hi, ite_eq_left]
          exact Fin.zero_le _
        · have hj : (SSet.stdSimplex.objEquiv t).toOrderHom j ≠ 0 := by
            intro h
            apply hi
            have hle := (SSet.stdSimplex.objEquiv t).toOrderHom.monotone hij
            rw [h] at hle
            exact Fin.le_zero_iff.mp hle
          simpa only [ite_eq_right hi, ite_eq_right hj, Fin.succ_le_succ_iff] using
            (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hij }

private theorem fatBarCylinderParameter_naturality {q : SemiSimplexCategory}
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (t : (Δ[1] : SSet.{u}).obj d) (s : (stdSimplex.{u}.obj ((I).obj q)).obj d) :
    fatBarCylinderParameter ((Δ[1] : SSet.{u}).map k t) ((stdSimplex.obj ((I).obj q)).map k s) =
      (stdSimplex.obj ((I).obj ⦋q.len + 1⦌ₛ)).map k (fatBarCylinderParameter t s) := by
  rfl

private theorem fatBarCylinderParameter_prepend {p q : SemiSimplexCategory}
    {d : SimplexCategoryᵒᵖ} (k : p ⟶ q) (t : (Δ[1] : SSet.{u}).obj d)
    (s : (stdSimplex.{u}.obj ((I).obj p)).obj d) :
    fatBarCylinderParameter t ((stdSimplex.map ((I).map k)).app d s) =
      (stdSimplex.map ((I).map (fatBarPrependOperator k))).app d (fatBarCylinderParameter t s) := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  let b := (SSet.stdSimplex.objEquiv t).toOrderHom i
  let a := (SSet.stdSimplex.objEquiv s).toOrderHom i
  change (if b = 0 then 0 else (SemiSimplexCategory.homEquiv k a).succ) =
    SemiSimplexCategory.homEquiv (fatBarPrependOperator k) (if b = 0 then 0 else a.succ)
  by_cases h : b = 0
  · simp [h, fatBarPrependOperator_zero]
  · simp [h, fatBarPrependOperator_succ]

/-- The marked sharp cylinder parameter is natural in vertical simplex
operators. Every edge of its target parameter is marked. -/
def fatBarCylinderWeight (q : SemiSimplexCategory) :
    MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.sharp.obj (stdSimplex.obj ((I).obj q)) ⟶
      MarkedSSet.sharp.obj (stdSimplex.obj ((I).obj ⦋q.len + 1⦌ₛ)) where
  hom := {
    app _ := ↾fun z ↦ fatBarCylinderParameter z.1 z.2
    naturality _ _ k := by
      apply ConcreteCategory.hom_ext
      rintro ⟨t, s⟩
      exact fatBarCylinderParameter_naturality k t s }
  map_mem _ := trivial

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
