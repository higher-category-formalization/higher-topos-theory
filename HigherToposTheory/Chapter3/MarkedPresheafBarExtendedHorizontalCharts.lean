module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (n : ℕ)

private theorem extendedFreeIncl (b : Fin (n + 1) → B) :
    markedExtendedBarDegreeCoefficientInclusion i F x n b =
      (markedExtendedBarCoefficientIso i F x n b).inv ≫
        (extend i ⋙ evaluate x).map (markedBarHorizontalFreeChart ((restrict i).obj F) n b) := by
  let E := extend i ⋙ evaluate x
  let : E.IsLeftAdjoint := ((extendAdjunction i).comp (cofreeMarkedEvaluationAdjunction x)).isLeftAdjoint
  let G := (restrict i).obj F
  let A := markedExtendedBarCoefficient i F x n
  let C := extendedFreeDiagram i F n
  let : HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
    hasColimitsOfShape_of_markedValues
  let e := markedExtendedBarCoefficientIso i F x n
  let s := PreservesCoproduct.iso E C
  let f := markedBarHorizontalFreeIso G n
  change Sigma.ι A b ≫ ((E.mapIso f.symm).trans (s.trans (Sigma.mapIso e))).inv =
    (e b).inv ≫ E.map (markedBarHorizontalFreeChart G n b)
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
  have h₁ : Sigma.ι A b ≫ (Sigma.mapIso e).inv = (e b).inv ≫ Sigma.ι (fun c ↦ E.obj (C c)) b :=
    Sigma.ι_mapIso_inv e b
  have h₂ : Sigma.ι (fun c ↦ E.obj (C c)) b ≫ s.inv = E.map (Sigma.ι C b) :=
    ι_comp_sigmaComparison E C b
  have h₃ : Sigma.ι C b ≫ f.hom = markedBarHorizontalFreeChart G n b :=
    Sigma.ι_comp_desc (horizontalBarFreeComparisonSummand G n) b
  calc
    _ = (Sigma.ι A b ≫ (Sigma.mapIso e).inv) ≫ s.inv ≫ E.map f.hom :=
      (Category.assoc _ _ _).symm
    _ = (e b).inv ≫ (Sigma.ι (fun c ↦ E.obj (C c)) b ≫ s.inv) ≫ E.map f.hom := by
      rw [h₁, Category.assoc, Category.assoc]
    _ = (e b).inv ≫ E.map (Sigma.ι C b ≫ f.hom) := by
      rw [h₂, E.map_comp]
    _ = _ := congrArg (fun q ↦ (e b).inv ≫ E.map q) h₃

variable {n} {m : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → B)

/-- The original extended map on coefficient charts, obtained by
conjugating extension of the exact old free-summand operator. -/
def extendedHorizontalCoefficientMap :
    markedExtendedBarCoefficient i F x n b ⟶
      markedExtendedBarCoefficient i F x m (b ∘ k.toOrderHom) := by
  let G := (restrict i).obj F
  exact (markedExtendedBarCoefficientIso i F x n b).inv ≫
    (extend i ⋙ evaluate x).map (horizontalFreeSummandMap G k b) ≫
      (markedExtendedBarCoefficientIso i F x m (b ∘ k.toOrderHom)).hom

/-- On charts the original left extension carries each old coefficient
exactly to the coefficient on the restricted word. -/
theorem extendedHorizontalCoefficientMap_comp :
    extendedHorizontalCoefficientMap i F x k b ≫
        markedExtendedBarDegreeCoefficientInclusion i F x m (b ∘ k.toOrderHom) =
      markedExtendedBarDegreeCoefficientInclusion i F x n b ≫
        (extend i ⋙ evaluate x).map ((markedBarSimplicialDiagram ((restrict i).obj F)).map k.op) := by
  let E := extend i ⋙ evaluate x
  let G := (restrict i).obj F
  let e := markedExtendedBarCoefficientIso i F x n b
  let a := markedExtendedBarCoefficientIso i F x m (b ∘ k.toOrderHom)
  let j := markedBarHorizontalFreeChart G n b
  let j' := markedBarHorizontalFreeChart G m (b ∘ k.toOrderHom)
  let q := horizontalFreeSummandMap G k b
  let h := (markedBarSimplicialDiagram G).map k.op
  rw [extendedFreeIncl, extendedFreeIncl]
  change (e.inv ≫ E.map q ≫ a.hom) ≫ (a.inv ≫ E.map j') = (e.inv ≫ E.map j) ≫ E.map h
  have w : j ≫ h = q ≫ j' := markedBarHorizontalFreeComparison_summand_operator G k b
  have ha : a.hom ≫ a.inv ≫ E.map j' = E.map j' := a.hom_inv_id_assoc _
  calc
    _ = e.inv ≫ E.map q ≫ a.hom ≫ a.inv ≫ E.map j' := by
      simp only [Category.assoc]
    _ = e.inv ≫ E.map (q ≫ j') := by rw [ha, E.map_comp]
    _ = (e.inv ≫ E.map j) ≫ E.map h := by rw [← w, E.map_comp, Category.assoc]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
