module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

private abbrev diagonalChain (d : SimplexCategoryᵒᵖ) :=
  ComposableArrows (MarkedBarEvaluationCategory F x d) d.unop.len

/-- The final factorization of a diagonal bar edge. Its original final
value determines the edge marking. -/
def markedBarFinalFactorization (e : (Δ[1] : SSet.{u}) ⟶ markedBarEvaluationDiagonal F x) :
    MarkedBarEvaluationCategory F x (op ⦋1⦌) :=
  let c : diagonalChain F x (op ⦋1⦌) := SSet.yonedaEquiv e
  c.obj 1

/-- The diagonal bar has the marking of the final value of a chain. -/
def markedBarEvaluationDiagonalMarked : MarkedSSet.{u} where
  obj := markedBarEvaluationDiagonal F x
  marked := {e |
    let a := markedBarFinalFactorization F x e
    SSet.yonedaEquiv.symm a.2.value ∈ F.marked a.2.label }
  const_mem v := by
    let a : diagonalChain F x (op ⦋0⦌) := v
    let s := (SimplexCategory.σ (0 : Fin 1)).op
    have h : SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ _) =
        (markedBarEvaluationDiagonal F x).map s v := by
      rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    change SSet.yonedaEquiv.symm (markedBarFinalFactorization F x (SSet.const v)).2.value ∈
      F.marked (markedBarFinalFactorization F x (SSet.const v)).2.label
    unfold markedBarFinalFactorization
    rw [h]
    let y := (a.obj 0).2.label
    let w := (a.obj 0).2.value
    change SSet.yonedaEquiv.symm ((F.diagram.presheaf.value y).map s w) ∈ F.marked y
    have hw : SSet.yonedaEquiv (SSet.const w : Δ[1] ⟶ F.diagram.presheaf.value y) =
        (F.diagram.presheaf.value y).map s w := by
      rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    rw [← hw, Equiv.symm_apply_apply]
    exact F.const_mem y w

private theorem evaluationIndex_eq {d : SimplexCategoryᵒᵖ} {a b : MarkedBarEvaluationCategory F x d}
    (f : a ⟶ b) : a.1 = b.1 := by
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private theorem markedBarEvaluationDiagonalAugmentation_app (d : SimplexCategoryᵒᵖ)
    (a : diagonalChain F x d) :
    (markedBarEvaluationDiagonalAugmentation F x).app d a = (a.obj 0).1 := rfl

/-- The diagonal augmentation preserves the original marking, because
the original marked action carries the marked final value to its image. -/
def markedBarEvaluationDiagonalAugmentationMarked :
    markedBarEvaluationDiagonalMarked F x ⟶ F.value x where
  hom := markedBarEvaluationDiagonalAugmentation F x
  map_mem {e} he := by
    let a : diagonalChain F x (op ⦋1⦌) := SSet.yonedaEquiv e
    let z := a.obj 1
    let f : (x ⟶[SSet.{u}] z.2.label).obj (op ⦋1⦌) := z.2.arrow
    let w : (F.diagram.presheaf.value z.2.label).obj (op ⦋1⦌) := z.2.value
    let g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z.2.label) := SSet.yonedaEquiv.symm f
    let u : (Δ[1] : SSet.{u}) ⟶ (F.diagram.presheaf.value z.2.label) := SSet.yonedaEquiv.symm w
    have hu : u ∈ F.marked z.2.label := he
    have h := F.action_mem g hu
    have hidx : (a.obj 0).1 = z.1 := evaluationIndex_eq F x (a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have hap : SSet.yonedaEquiv (e ≫ markedBarEvaluationDiagonalAugmentation F x) = z.1 := by
      rw [SSet.yonedaEquiv_comp]
      exact (markedBarEvaluationDiagonalAugmentation_app F x (op ⦋1⦌) a).trans hidx
    have hr : SSet.yonedaEquiv (F.diagram.presheaf.translateSimplex g u) = z.1 := by
      rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
      change (F.diagram.presheaf.action x z.2.label).app (op ⦋1⦌)
        (SSet.yonedaEquiv g, SSet.yonedaEquiv u) = z.1
      rw [show SSet.yonedaEquiv g = f from Equiv.apply_symm_apply _ f,
        show SSet.yonedaEquiv u = w from Equiv.apply_symm_apply _ w]
      exact z.2.augmentation
    exact (SSet.yonedaEquiv.injective (hap.trans hr.symm)).symm ▸ h


/-- The section inserts identities without changing the markings of the
original evaluated values. -/
def markedBarEvaluationDiagonalIdentityMarked :
    F.value x ⟶ markedBarEvaluationDiagonalMarked F x where
  hom := markedBarEvaluationDiagonalIdentity F x
  map_mem {e} he := by
    let v : (F.diagram.presheaf.value x).obj (op ⦋1⦌) := SSet.yonedaEquiv e
    let a := markedBarFinalFactorization F x (e ≫ markedBarEvaluationDiagonalIdentity F x)
    have ha : a = ⟨v, MarkedBarEvaluationFiber.identityFactorization F x (op ⦋1⦌) v⟩ := by
      unfold a markedBarFinalFactorization
      rw [SSet.yonedaEquiv_comp]
      exact markedBarEvaluationDiagonalIdentity_obj F x (op ⦋1⦌) v 1
    change SSet.yonedaEquiv.symm a.2.value ∈ F.marked a.2.label
    rw [ha]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ∈ F.marked x
    rwa [Equiv.symm_apply_apply]

/-- Augmentation after identity insertion is strictly the identity of the
original marked value. -/
theorem markedBarEvaluationDiagonalIdentityMarked_comp :
    markedBarEvaluationDiagonalIdentityMarked F x ≫ markedBarEvaluationDiagonalAugmentationMarked F x =
      𝟙 (F.value x) :=
  MarkedSSet.hom_ext (markedBarEvaluationDiagonalIdentity_comp F x)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
