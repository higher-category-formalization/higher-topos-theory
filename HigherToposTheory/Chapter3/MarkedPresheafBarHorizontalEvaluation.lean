module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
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

/-- The evaluated bar in a fixed horizontal degree, with the original
enriched simplex operators acting vertically. -/
def markedBarHorizontalEvaluation (q : SimplexCategoryᵒᵖ) : SSet.{u} where
  obj d := (markedBarEvaluationBisimplicial F x).obj d |>.obj q
  map k := ((markedBarEvaluationBisimplicial F x).map k).app q
  map_id d := by
    rw [(markedBarEvaluationBisimplicial F x).map_id, NatTrans.id_app]
  map_comp k l := by
    rw [(markedBarEvaluationBisimplicial F x).map_comp, NatTrans.comp_app]

private def markedBarHorizontalEvaluationMap {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalEvaluation F x q ⟶ markedBarHorizontalEvaluation F x r where
  app d := ((markedBarEvaluationBisimplicial F x).obj d).map k
  naturality _ _ l := ((markedBarEvaluationBisimplicial F x).map l).naturality k

private abbrev hChain (q d : SimplexCategoryᵒᵖ) :=
  ComposableArrows (MarkedBarEvaluationCategory F x d) q.unop.len

private def horizontalFinalFactorization (q : SimplexCategoryᵒᵖ)
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarHorizontalEvaluation F x q) :
    MarkedBarEvaluationCategory F x (op ⦋1⦌) :=
  let a : hChain F x q (op ⦋1⦌) := SSet.yonedaEquiv e
  a.obj (Fin.last q.unop.len)

/-- The original marking on the evaluated horizontal bar degree is
tested at the final value of the chain. -/
def markedBarHorizontalEvaluationMarked (q : SimplexCategoryᵒᵖ) : MarkedSSet.{u} where
  obj := markedBarHorizontalEvaluation F x q
  marked := {e |
    let a := horizontalFinalFactorization F x q e
    SSet.yonedaEquiv.symm a.2.value ∈ F.marked a.2.label }
  const_mem v := by
    let a : hChain F x q (op ⦋0⦌) := v
    let s := (SimplexCategory.σ (0 : Fin 1)).op
    have h : SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ _) =
        (markedBarHorizontalEvaluation F x q).map s v := by
      rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    change SSet.yonedaEquiv.symm (horizontalFinalFactorization F x q (SSet.const v)).2.value ∈
      F.marked (horizontalFinalFactorization F x q (SSet.const v)).2.label
    unfold horizontalFinalFactorization
    rw [h]
    let y := (a.obj (Fin.last q.unop.len)).2.label
    let w := (a.obj (Fin.last q.unop.len)).2.value
    change SSet.yonedaEquiv.symm ((F.diagram.presheaf.value y).map s w) ∈ F.marked y
    have hw : SSet.yonedaEquiv (SSet.const w : Δ[1] ⟶ F.diagram.presheaf.value y) =
        (F.diagram.presheaf.value y).map s w := by
      rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    rw [← hw, Equiv.symm_apply_apply]
    exact F.const_mem y w

private theorem horizontalValue_naturality {d : SimplexCategoryᵒᵖ}
    {a b : MarkedBarEvaluationCategory F x d} (p : a ⟶ b) :
    ∃ g : (a.2.label ⟶[SSet.{u}] b.2.label).obj d,
      barValueAct F g b.2.value = a.2.value := by
  change Sigma.SigmaHom a b at p
  cases p with
  | mk p => exact ⟨p.val, p.property.2⟩

/-- A horizontal simplex operator preserves marked edges through the
original action of the composite leading to the last chosen vertex. -/
def markedBarHorizontalEvaluationMapMarked {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalEvaluationMarked F x q ⟶ markedBarHorizontalEvaluationMarked F x r where
  hom := markedBarHorizontalEvaluationMap F x k
  map_mem {e} he := by
    let a : hChain F x q (op ⦋1⦌) := SSet.yonedaEquiv e
    let j : Fin (q.unop.len + 1) := k.unop.toOrderHom (Fin.last r.unop.len)
    let u := a.obj j
    let v := a.obj (Fin.last q.unop.len)
    obtain ⟨g, hg⟩ := horizontalValue_naturality F x (a.map (homOfLE (Fin.le_last j)))
    let g' : (Δ[1] : SSet.{u}) ⟶ (u.2.label ⟶[SSet.{u}] v.2.label) := SSet.yonedaEquiv.symm g
    let v' : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value v.2.label := SSet.yonedaEquiv.symm v.2.value
    have hv : v' ∈ F.marked v.2.label := he
    have h := F.action_mem g' hv
    change SSet.yonedaEquiv.symm
      (horizontalFinalFactorization F x r (e ≫ markedBarHorizontalEvaluationMap F x k)).2.value ∈
        F.marked (horizontalFinalFactorization F x r (e ≫ markedBarHorizontalEvaluationMap F x k)).2.label
    unfold horizontalFinalFactorization
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm u.2.value ∈ F.marked u.2.label
    have hw : SSet.yonedaEquiv (F.diagram.presheaf.translateSimplex g' v') = u.2.value := by
      rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
      change (F.diagram.presheaf.action u.2.label v.2.label).app (op ⦋1⦌)
        (SSet.yonedaEquiv g', SSet.yonedaEquiv v') = u.2.value
      rw [show SSet.yonedaEquiv g' = g from Equiv.apply_symm_apply _ g,
        show SSet.yonedaEquiv v' = v.2.value from Equiv.apply_symm_apply _ v.2.value]
      exact hg
    rwa [← hw, Equiv.symm_apply_apply]

/-- The simplicial bar evaluated at an original label, with its original
marked values and all horizontal simplex operators. -/
def markedBarHorizontalEvaluationSimplicialObject :
    SimplexCategoryᵒᵖ ⥤ MarkedSSet.{u} where
  obj := markedBarHorizontalEvaluationMarked F x
  map := markedBarHorizontalEvaluationMapMarked F x
  map_id q := by
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    exact ((markedBarEvaluationBisimplicial F x).obj d).map_id q
  map_comp k l := by
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    exact ((markedBarEvaluationBisimplicial F x).obj d).map_comp k l

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
