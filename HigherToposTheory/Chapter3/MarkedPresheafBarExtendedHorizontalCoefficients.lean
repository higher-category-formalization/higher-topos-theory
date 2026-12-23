module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafExtendFreeLift
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndEqualizer
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) {n m : ℕ}
  (k : ⦋m⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → B)

/-- The old coefficient and prefix at the original first label. -/
def restrictedOldCoefficient (d : SimplexCategoryᵒᵖ)
    (a : (markedBarChain ((restrict i).obj F) n b).obj.obj d) :
    ((b 0 ⟶[SSet.{u}] (b ∘ k.toOrderHom) 0).obj d) ×
      (markedBarChain ((restrict i).obj F) m (b ∘ k.toOrderHom)).obj.obj d :=
  (markedBarHorizontalCoefficientMap ((restrict i).obj F) (b 0) k b).hom.app d
    ⟨(eId SSet.{u} (b 0)).app d PUnit.unit, a⟩

/-- A coefficient simplex with its independent connector in the full label. -/
def markedExtendedCoefficientOfPair {n : ℕ} (b : Fin (n + 1) → B) (d : SimplexCategoryᵒᵖ)
    (g : (x ⟶[SSet.{u}] i.obj (b 0)).obj d)
    (a : (markedBarChain ((restrict i).obj F) n b).obj.obj d) :
    (markedExtendedBarCoefficient i F x n b).obj.obj d := by
  exact (g, a)

/-- On original extended coefficients the smaller label prefix is first
mapped into the full label and then composed with the original connector. -/
theorem extendedHorizontalCoefficientMap_app (d : SimplexCategoryᵒᵖ)
    (g : (x ⟶[SSet.{u}] i.obj (b 0)).obj d)
    (a : (markedBarChain ((restrict i).obj F) n b).obj.obj d) :
    (extendedHorizontalCoefficientMap i F x k b).hom.app d (markedExtendedCoefficientOfPair i F x b d g a) =
      markedExtendedCoefficientOfPair i F x (b ∘ k.toOrderHom) d
        (barLabelComp g
          ((i.map (b 0) ((b ∘ k.toOrderHom) 0)).app d (restrictedOldCoefficient i F k b d a).1))
        (restrictedOldCoefficient i F k b d a).2 := by
  let G := (restrict i).obj F
  let j := b 0
  let l := (b ∘ k.toOrderHom) 0
  let M := markedBarChain G n b
  let N := markedBarChain G m (b ∘ k.toOrderHom)
  let q := horizontalSummandCoefficient G k b
  let E := evaluate x
  let e₀ := freeMarkedEvaluationFunctorValueIso j l N
  let e := freeMarkedEvaluationFunctorValueIso x (i.obj j) M
  let r := freeMarkedEvaluationFunctorValueIso x (i.obj l) N
  let q₀ := lift (toUnit M ≫ sharpId j) (𝟙 M) ≫ markedBarHorizontalCoefficientMap G j k b
  let f := (extendFreeMarkedEvaluationIso i j).inv.app M ≫
    (extend i).map (horizontalFreeSummandMap G k b) ≫ (extendFreeMarkedEvaluationIso i l).hom.app N
  have hf : extendedHorizontalCoefficientMap i F x k b = e.inv ≫ E.map f ≫ r.hom := by
    change (e.inv ≫ E.map ((extendFreeMarkedEvaluationIso i j).inv.app M)) ≫
        E.map ((extend i).map (horizontalFreeSummandMap G k b)) ≫
          E.map ((extendFreeMarkedEvaluationIso i l).hom.app N) ≫ r.hom =
      e.inv ≫ E.map f ≫ r.hom
    rw [show E.map f = E.map ((extendFreeMarkedEvaluationIso i j).inv.app M) ≫
        E.map ((extend i).map (horizontalFreeSummandMap G k b)) ≫
          E.map ((extendFreeMarkedEvaluationIso i l).hom.app N) from by
            dsimp only [f]
            rw [E.map_comp, E.map_comp]]
    simp only [Category.assoc]
  have hq : q ≫ e₀.hom = q₀ := by
    change (lift (toUnit M ≫ sharpId j) (𝟙 M) ≫ markedBarHorizontalCoefficientMap G j k b ≫ e₀.inv) ≫
      e₀.hom = q₀
    simp only [Category.assoc, e₀.inv_hom_id]
    rfl
  let X := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] i.obj j)
  let p := MarkedSSet.sharp.map (i.map j l) ▷ N
  let c := (α_ _ _ _).inv ≫ markedSharpComposition x (i.obj j) (i.obj l) ▷ N
  have h := extend_freeToFree_evaluate i x q
  change e.inv ≫ E.map f ≫ r.hom = X ◁ (q ≫ e₀.hom ≫ p) ≫ c at h
  have H : extendedHorizontalCoefficientMap i F x k b = X ◁ (q₀ ≫ p) ≫ c := by
    have hh := (Category.assoc q e₀.hom p).symm.trans (congrArg (· ≫ p) hq)
    exact hf.trans (h.trans (congrArg (fun w ↦ X ◁ w ≫ c) hh))
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom H) d)
    (markedExtendedCoefficientOfPair i F x b d g a)
  refine hp.trans ?_
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
