module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelabelFreeCoefficient
public import HigherToposTheory.Chapter3.MarkedPresheafExtensionComposition
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelabelFreeCoefficient
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedEvaluationFree

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)

/-- The transpose of the actual free-extension comparison uses the
original comparison between restriction and evaluation. -/
theorem extendFreeMarkedEvaluationIso_homEquiv (b : A) {M : MarkedSSet.{u}}
    {Y : MarkedSimplicialPresheafDiagram B} (g : (freeMarkedEvaluation (j.obj b)).obj M ⟶ Y) :
    ((freeMarkedEvaluationAdjunction b).comp (extendAdjunction j)).homEquiv M Y
        ((extendFreeMarkedEvaluationIso j b).hom.app M ≫ g) =
      (freeMarkedEvaluationAdjunction (j.obj b)).homEquiv M Y g ≫
        (restrictionValueNatIso j b).inv.app Y := by
  let a := freeMarkedEvaluationAdjunction (j.obj b)
  let c := (freeMarkedEvaluationAdjunction b).comp (extendAdjunction j)
  let e := restrictionValueNatIso j b
  let R := restrict j ⋙ evaluate b
  let k := (extendFreeMarkedEvaluationIso j b).hom.app M
  have h : a.unit.app M ≫ e.inv.app ((freeMarkedEvaluation (j.obj b)).obj M) =
      c.unit.app M ≫ R.map k :=
    unit_conjugateEquiv_symm a c e.inv M
  rw [c.homEquiv_naturality_right, Adjunction.homEquiv_unit c, ← h, Category.assoc]
  rw [← e.inv.naturality g, ← Category.assoc, ← Adjunction.homEquiv_unit a]

variable {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H)

/-- The original marked relabel of a horizontal degree is the mate of
the coefficient map and the exact original restriction comparison. -/
def markedBarFreeExtensionRelabel (q : SimplexCategoryᵒᵖ) :
    (extend j).obj ((markedBarSimplicialDiagram G).obj q) ⟶ (markedBarSimplicialDiagram H).obj q :=
  ((extendAdjunction j).homEquiv _ _).symm
    ((markedBarSimplicialTransport f).app q ≫ (markedBarSimplicialRelabel j H).app q)

/-- The original extended relabeling carries each free chart to the
corresponding free chart with its exact relabeled coefficient. -/
theorem markedBarFreeExtensionRelabel_chart (n : ℕ) (b : Fin (n + 1) → A) :
    (extend j).map (markedBarHorizontalFreeChart G n b) ≫ markedBarFreeExtensionRelabel j f (op ⦋n⦌) =
      (extendFreeMarkedEvaluationIso j (b 0)).hom.app (markedBarChain G n b) ≫
        (freeMarkedEvaluation (j.obj (b 0))).map (markedBarChainRelabel j f n b) ≫
        markedBarHorizontalFreeChart H n (j.obj ∘ b) := by
  let L := extend j
  let d := extendAdjunction j
  let a := freeMarkedEvaluationAdjunction (b 0)
  let a' := freeMarkedEvaluationAdjunction (j.obj (b 0))
  let c := a.comp d
  let M := markedBarChain G n b
  let N := markedBarChain H n (j.obj ∘ b)
  let P := (markedBarSimplicialDiagram G).obj (op ⦋n⦌)
  let Y := (markedBarSimplicialDiagram H).obj (op ⦋n⦌)
  let t := (markedBarSimplicialTransport f).app (op ⦋n⦌) ≫ (markedBarSimplicialRelabel j H).app (op ⦋n⦌)
  let s := markedBarChainRelabel j f n b
  let k := (extendFreeMarkedEvaluationIso j (b 0)).hom.app M
  let e := restrictionValueNatIso j (b 0)
  let u := horizontalBarFreeComparisonSummand G n b
  let v := horizontalBarFreeComparisonSummand H n (j.obj ∘ b)
  change L.map u ≫ (d.homEquiv P Y).symm t =
    k ≫ (freeMarkedEvaluation (j.obj (b 0))).map s ≫ v
  apply (c.homEquiv M Y).injective
  apply (cancel_mono (e.hom.app Y)).1
  rw [show c.homEquiv M Y (_ ≫ _) = a'.homEquiv M Y
    ((freeMarkedEvaluation (j.obj (b 0))).map s ≫ v) ≫ e.inv.app Y
      from extendFreeMarkedEvaluationIso_homEquiv j (b 0) _]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, a'.homEquiv_naturality_left]
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (d.homEquiv _ _ (L.map u ≫ (d.homEquiv P Y).symm t)) ≫
    e.hom.app Y = s ≫ a'.homEquiv _ _ v
  rw [d.homEquiv_naturality_left]
  change a.homEquiv M ((restrict j).obj Y) (u ≫ (d.homEquiv P Y) ((d.homEquiv P Y).symm t)) ≫
    e.hom.app Y = _
  rw [Equiv.apply_symm_apply]
  have hv : a'.homEquiv N Y v = horizontalBarFreeCoefficient H n (j.obj ∘ b) :=
    Equiv.apply_symm_apply _ _
  exact (horizontalBarFreeComparisonSummand_relabel j f n b).trans (congrArg (s ≫ ·) hv.symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
