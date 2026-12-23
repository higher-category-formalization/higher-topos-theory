module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelabelCoefficient
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelabelCoefficient
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarFunctorial
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Opposite SSet MonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
  {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H)

/-- The original free generator comparison is exact after relabeling
the fixed native word. -/
private theorem horizontalBarFreeCoefficient_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    horizontalBarFreeCoefficient G n b ≫ markedBarHorizontalTransportValue f (b 0) (op ⦋n⦌) ≫
      markedBarHorizontalRelabelValue j H (b 0) (op ⦋n⦌) =
    markedBarChainRelabel j f n b ≫ horizontalBarFreeCoefficient H n (j.obj ∘ b) := by
  let M := markedBarChain G n b
  let N := markedBarChain H n (j.obj ∘ b)
  let t := markedBarChainRelabel j f n b
  let k := sharp.map (j.map (b 0) (b 0))
  let a := lift (toUnit M ≫ sharpId (b 0)) (𝟙 M)
  let b' := lift (toUnit N ≫ sharpId (j.obj (b 0))) (𝟙 N)
  have h : a ≫ (k ⊗ₘ t) = t ≫ b' := by
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    have hz : (j.map (b 0) (b 0)).app d ((eId SSet.{u} (b 0)).app d PUnit.unit) =
        (eId SSet.{u} (j.obj (b 0))).app d PUnit.unit :=
      (degreeFunctor j d).map_id (b 0)
    exact Prod.ext hz rfl
  change (a ≫ markedBarCoefficientInclusion G (b 0) n b) ≫ _ = t ≫ b' ≫ _
  rw [Category.assoc, markedBarCoefficientInclusion_relabel, ← Category.assoc, h, Category.assoc]
  rfl

/-- Before left extension, the actual relabeled horizontal comparison
on a free summand is determined by the exact relabeled free
coefficient. -/
private theorem horizontalBarFreeComparisonSummand_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    (freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _
      (horizontalBarFreeComparisonSummand G n b ≫ (markedBarSimplicialTransport f).app (op ⦋n⦌) ≫
        (markedBarSimplicialRelabel j H).app (op ⦋n⦌)) ≫
      (restrictionValueNatIso j (b 0)).hom.app ((markedBarSimplicialDiagram H).obj (op ⦋n⦌)) =
    markedBarChainRelabel j f n b ≫ horizontalBarFreeCoefficient H n (j.obj ∘ b) := by
  let E := evaluate (b 0)
  let q := op ⦋n⦌
  let a := freeMarkedEvaluationAdjunction (b 0)
  rw [a.homEquiv_naturality_right, Category.assoc]
  change a.homEquiv _ _ ((a.homEquiv _ _).symm (horizontalBarFreeCoefficient G n b)) ≫
      E.map ((markedBarSimplicialTransport f).app q ≫ (markedBarSimplicialRelabel j H).app q) ≫ _ = _
  rw [Equiv.apply_symm_apply, E.map_comp, Category.assoc (E.map _)]
  change horizontalBarFreeCoefficient G n b ≫
      component (markedBarHorizontalTransport f q) (b 0) ≫
      component (markedBarHorizontalRelabel j H q) (b 0) ≫ 𝟙 _ = _
  rw [Category.comp_id, markedBarHorizontalTransport_component, markedBarHorizontalRelabel_component,
    horizontalBarFreeCoefficient_relabel]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
