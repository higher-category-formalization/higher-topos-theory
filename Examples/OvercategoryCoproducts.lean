module

import HigherToposTheory.Chapter2.OvercategoryCoproducts
import LeanFormalizations.Quasicategories.DiscreteDiagrams

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

namespace OvercategoryCoproductExamples

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev pointJoin := simplicialJoin (Δ[0] : SSet.{0}) Δ[0]
private abbrev edge : pointJoin ⟶ C := (simplicialJoinStdIso 0 0).hom
private abbrev leftPoint : (Δ[0] : SSet.{0}) ⟶ C := simplicialJoinInl Δ[0] Δ[0] ≫ edge
private abbrev rightPoint : (Δ[0] : SSet.{0}) ⟶ C := simplicialJoinInr Δ[0] Δ[0] ≫ edge

private def point (i : Bool) : (Δ[0] : SSet.{0}) ⟶ C := if i then rightPoint else leftPoint
private def leg (i : Bool) : pointJoin ⟶ C :=
  if i then edge else SSet.stdSimplex.isTerminalObj₀.from pointJoin ≫ leftPoint

private theorem leg_right (i : Bool) : simplicialJoinInr Δ[0] Δ[0] ≫ leg i = point i := by
  cases i
  · change _ ≫ (_ ≫ leftPoint) = leftPoint
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  · rfl

private theorem leg_left (i : Bool) : simplicialJoinInl Δ[0] Δ[0] ≫ leg i = leftPoint := by
  cases i
  · change _ ≫ (_ ≫ leftPoint) = leftPoint
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  · rfl

private def p : (SimplicialObject.const (Type 0)).obj Bool ⟶ C :=
  (LeanFormalizations.Quasicategories.constHomEquiv Bool C).symm (fun i ↦ SSet.yonedaEquiv (point i))

private theorem point_restriction (i : Bool) : discreteSimplicialPoint i ≫ p = point i := by
  apply SSet.yonedaEquiv.injective
  rw [discreteSimplicialPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  exact congrFun (Equiv.apply_symm_apply (LeanFormalizations.Quasicategories.constHomEquiv Bool C)
    (fun j ↦ SSet.yonedaEquiv (point j))) i

private def component (i : Bool) : Over.mk leftPoint ⟶
    Over.mk (simplicialOvercategoryProjection (point i)) := by
  let f := (simplicialOvercategoryHomEquiv (point i) Δ[0]).symm ⟨leg i, leg_right i⟩
  refine Over.homMk f ?_
  change f ≫ simplicialOvercategoryProjection (point i) = leftPoint
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact leg_left i

private abbrev intervalFan := simplicialOvercategoryRestrictionFan discreteSimplicialPoint p
  point point_restriction

-- Over the left endpoint of the interval, glue a constant edge and the
-- actual interval edge to get a single cone with these two restrictions.
example : ∃! l : Over.mk leftPoint ⟶ intervalFan.pt, ∀ i, l ≫ intervalFan.proj i = component i := by
  let h := isLimit_simplicialOvercategoryRestrictionFan discreteSimplicialPoint
    isColimit_discreteSimplicialPoints p point point_restriction
  refine ⟨Fan.IsLimit.lift h component, Fan.IsLimit.fac h component, ?_⟩
  intro l hl
  exact Fan.IsLimit.hom_ext h _ _ (fun i ↦ (hl i).trans (Fan.IsLimit.fac h component i).symm)

private def fiberPoint (i : Bool) : (Δ[0] : SSet.{0}) ⟶
    simplicialOvercategoryFiber (point i) leftPoint :=
  pullback.lift (component i).left (𝟙 _) ((Over.w (component i)).trans (Category.id_comp _).symm)

-- At the fixed source, the same cone restricts to the two chosen fiber points.
example : ∃ l : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategoryFiber p leftPoint,
    ∀ i, l ≫ simplicialOvercategoryFiberRestrict (discreteSimplicialPoint i)
      (point_restriction i) leftPoint = fiberPoint i := by
  let h := isLimit_simplicialOvercategoryFiberRestrictionFan discreteSimplicialPoint
    isColimit_discreteSimplicialPoints p point point_restriction leftPoint
  exact ⟨Fan.IsLimit.lift h fiberPoint, Fan.IsLimit.fac h fiberPoint⟩

-- The overcategory for the empty diagram is terminal over the ambient simplicial set.
example (p₀ : (SimplicialObject.const (Type 0)).obj PEmpty.{1} ⟶ C) (Y : Over C) :
    Nonempty (Unique (Y ⟶ Over.mk (simplicialOvercategoryProjection p₀))) := by
  let h := isLimit_simplicialOvercategoryDiscrete p₀
  let l := Fan.IsLimit.lift h (A := Y) (fun i ↦ i.elim)
  refine ⟨⟨⟨l⟩, fun m ↦ Fan.IsLimit.hom_ext h m l (fun i ↦ i.elim)⟩⟩

end

end OvercategoryCoproductExamples
