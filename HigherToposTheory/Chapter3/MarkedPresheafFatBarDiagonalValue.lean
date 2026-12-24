module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

/-- A simplex of the sharp cell selects the corresponding horizontal
simplex operator on the original evaluated marked bar. -/
def markedBarDiagonalValueCellUnderlying (q : SimplexCategory) :
    stdSimplex.obj q ⊗ markedBarHorizontalEvaluation F x (op q) ⟶
      markedBarEvaluationDiagonal F x where
  app d := ↾fun a ↦
    (markedBarHorizontalEvaluationMap F x (SSet.stdSimplex.objEquiv a.1).op).app d a.2
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, a⟩
    let c : hChain F x (op q) d := a
    let v := (SimplexCategory.toCat.map k.unop).toFunctor
    let w := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
    let m := markedBarEvaluationDegreeMap F x k
    change (SimplexCategory.toCat.map (k.unop ≫ SSet.stdSimplex.objEquiv t)).toFunctor ⋙ (c ⋙ m) =
      (v ⋙ (w ⋙ c)) ⋙ m
    rw [SimplexCategory.toCat.map_comp]
    rfl

/-- The cell-to-diagonal comparison preserves the actual final-value
marking, since the selected horizontal operator preserves marks. -/
def markedBarDiagonalValueCell (q : SimplexCategory) :
    MarkedSSet.sharp.obj (stdSimplex.obj q) ⊗ markedBarHorizontalEvaluationMarked F x (op q) ⟶
      markedBarEvaluationDiagonalMarked F x where
  hom := markedBarDiagonalValueCellUnderlying F x q
  map_mem {e} he := by
    let d := op ⦋1⦌
    let z := SSet.yonedaEquiv e
    let g : d.unop ⟶ q := SSet.stdSimplex.objEquiv z.1
    let h := markedBarHorizontalEvaluationMapMarked F x g.op
    have hm := h.map_mem he.2
    have hh : SSet.yonedaEquiv (e ≫ markedBarDiagonalValueCellUnderlying F x q) =
      SSet.yonedaEquiv (e ≫ snd _ _ ≫ h.hom) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        rfl
    change SSet.yonedaEquiv.symm
      (markedBarFinalFactorization F x (e ≫ markedBarDiagonalValueCellUnderlying F x q)).2.value ∈
      F.marked (markedBarFinalFactorization F x (e ≫ markedBarDiagonalValueCellUnderlying F x q)).2.label
    unfold markedBarFinalFactorization
    change SSet.yonedaEquiv.symm
      ((show hChain F x d d from SSet.yonedaEquiv
        (e ≫ markedBarDiagonalValueCellUnderlying F x q)).obj 1).2.value ∈ _
    rw [hh]
    exact hm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
