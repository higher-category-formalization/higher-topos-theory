module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientCoproduct
public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafBarPointwiseChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndEqualizer
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChainMaps
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (n : ℕ)

local instance :
    HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

private def horizontalBarFreeCoefficient (b : Fin (n + 1) → B) :
    markedBarChain F n b ⟶ (markedBarHorizontalDiagram F (op ⦋n⦌)).value (b 0) :=
  lift (toUnit _ ≫ sharpId (b 0)) (𝟙 _) ≫ markedBarCoefficientInclusion F (b 0) n b

private def horizontalBarFreeComparisonSummand (b : Fin (n + 1) → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b) ⟶ markedBarHorizontalDiagram F (op ⦋n⦌) :=
  ((freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _).symm (horizontalBarFreeCoefficient F n b)

/-- The comparison from the actual degreewise free marked bar to the
original horizontal bar on the actual label actions. -/
def markedBarHorizontalFreeComparison :
    markedBarDegree F n ⟶ markedBarHorizontalDiagram F (op ⦋n⦌) :=
  Sigma.desc (horizontalBarFreeComparisonSummand F n)

private theorem horizontalBarFreeComparisonSummand_component (b : Fin (n + 1) → B) (x : B) :
    (freeMarkedEvaluationValueIso (b 0) x (markedBarChain F n b)).inv ≫
        component (horizontalBarFreeComparisonSummand F n b) x =
      markedBarCoefficientInclusion F x n b := by
  let q := horizontalBarFreeCoefficient F n b
  let G := markedBarHorizontalDiagram F (op ⦋n⦌)
  have h := freeMarkedEvaluation_homEquiv_symm_component (G := G) (b 0) x q
  change _ ≫ component (horizontalBarFreeComparisonSummand F n b) x =
      _ at h
  refine h.trans ?_
  rw [markedBarHorizontalDiagram_action]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, a⟩
  let M := markedBarChain F n b
  let f := (eId SSet.{u} (b 0)).app d PUnit.unit
  let c := markedBarNativeChainOfCoefficient d n F (b 0) b ((f, a) : (markedEvaluatedBarChain F (b 0) n b).obj.obj d)
  let c' := markedBarNativeChainOfCoefficient d n F x b ((g, a) : (markedEvaluatedBarChain F x n b).obj.obj d)
  change c.toEvaluation ⋙ markedBarEvaluationPrecompose F g = c'.toEvaluation
  rw [← markedBarNativeChain_toEvaluation_precompose F]
  apply congrArg MarkedBarNativeChain.toEvaluation
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Prod.ext (@Category.comp_id B (homCategoryAtDegree B d) x (b 0) g) rfl

private theorem markedBarDegreeValueIso_inv_ι (x : B) (b : Fin (n + 1) → B) :
    Sigma.ι (markedEvaluatedBarChain F x n) b ≫ (markedBarDegreeValueIso F x n).inv =
      (freeMarkedEvaluationValueIso (b 0) x (markedBarChain F n b)).inv ≫
        (evaluate x).map (Sigma.ι (fun c ↦ (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)) b) := by
  let E := evaluate x
  let : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction x).isLeftAdjoint
  let D (c : Fin (n + 1) → B) := (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)
  let A := markedEvaluatedBarChain F x n
  let e (c : Fin (n + 1) → B) : E.obj (D c) ≅ A c :=
    freeMarkedEvaluationValueIso (c 0) x (markedBarChain F n c)
  change Sigma.ι A b ≫ (Sigma.mapIso e).inv ≫ (PreservesCoproduct.iso E D).inv =
    (e b).inv ≫ E.map (Sigma.ι D b)
  have h₁ : Sigma.ι A b ≫ (Sigma.mapIso e).inv = (e b).inv ≫ Sigma.ι (fun c ↦ E.obj (D c)) b :=
    Sigma.ι_mapIso_inv e b
  have h₂ : Sigma.ι (fun c ↦ E.obj (D c)) b ≫ (PreservesCoproduct.iso E D).inv = E.map (Sigma.ι D b) :=
    ι_comp_sigmaComparison E D b
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (PreservesCoproduct.iso E D).inv) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg ((e b).inv ≫ ·) h₂)))

private theorem markedBarHorizontalFreeComparison_component (x : B) :
    (markedBarDegreeValueIso F x n).inv ≫ component (markedBarHorizontalFreeComparison F n) x =
      markedBarCoefficientComparison F x n := by
  apply Sigma.hom_ext
  intro b
  let E := evaluate x
  let D (c : Fin (n + 1) → B) := (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)
  let j := Sigma.ι D b
  let q := markedBarHorizontalFreeComparison F n
  let w := horizontalBarFreeComparisonSummand F n b
  let h := (freeMarkedEvaluationValueIso (b 0) x (markedBarChain F n b)).inv
  change Sigma.ι _ b ≫ (markedBarDegreeValueIso F x n).inv ≫ E.map q =
    Sigma.ι _ b ≫ markedBarCoefficientComparison F x n
  have hj : j ≫ q = w := Sigma.ι_comp_desc (horizontalBarFreeComparisonSummand F n) b
  have hc : Sigma.ι _ b ≫ markedBarCoefficientComparison F x n =
      markedBarCoefficientInclusion F x n b :=
    Sigma.ι_comp_desc (markedBarCoefficientInclusion F x n) b
  rw [← Category.assoc, markedBarDegreeValueIso_inv_ι, Category.assoc, ← E.map_comp, hj]
  exact (horizontalBarFreeComparisonSummand_component F n b x).trans hc.symm

private theorem isIso_markedBarHorizontalFreeComparison :
    IsIso (markedBarHorizontalFreeComparison F n) := by
  apply isIso_of_markedComponents
  intro x
  let e := markedBarDegreeValueIso F x n
  have h : IsIso (e.inv ≫ component (markedBarHorizontalFreeComparison F n) x) := by
    have hw : IsIso (markedBarCoefficientComparison F x n) :=
      (markedBarCoefficientComparisonIso F x n).isIso_hom
    exact (markedBarHorizontalFreeComparison_component F n x).symm ▸ hw
  exact IsIso.of_isIso_comp_left e.inv _

/-- The actual horizontal bar degree is the coproduct of original free
marked presheaves on the chain coefficients. -/
def markedBarHorizontalFreeIso :
    markedBarDegree F n ≅ markedBarHorizontalDiagram F (op ⦋n⦌) := by
  let := isIso_markedBarHorizontalFreeComparison F n
  exact asIso (markedBarHorizontalFreeComparison F n)

/-- Every actual horizontal degree is projectively cofibrant for the
original pointwise marked trivial fibrations. -/
theorem projectiveCofibrations_markedBarHorizontalDiagram
    (Z : MarkedSimplicialPresheafDiagram B) (hZ : IsInitial Z) :
    projectiveCofibrations B (hZ.to (markedBarHorizontalDiagram F (op ⦋n⦌))) := by
  let e := markedBarHorizontalFreeIso F n
  let j : Arrow.mk (hZ.to (markedBarDegree F n)) ≅
      Arrow.mk (hZ.to (markedBarHorizontalDiagram F (op ⦋n⦌))) :=
    Arrow.isoMk (Iso.refl Z) e (hZ.hom_ext _ _)
  exact ((projectiveCofibrations B).arrow_mk_iso_iff j).1
    (projectiveCofibrations_markedBarDegree F n Z hZ)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
