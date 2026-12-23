module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
public import HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape (Discrete WalkingPair) D :=
  hasLimitsOfShape_of_markedValues

private abbrev cellWeight (p : SemiSimplexCategory) : MarkedSSet.{u} :=
  MarkedSSet.sharp.obj (stdSimplex.obj (SemiSimplexCategory.toSimplexCategory.obj p))

private abbrev cellDegree (q : SemiSimplexCategory) : MarkedSSet.{u} :=
  markedBarHorizontalEvaluationMarked F x (op (SemiSimplexCategory.toSimplexCategory.obj q))

private def evaluatedFatBarCellIsLimit (p q : SemiSimplexCategory) :
    IsLimit (BinaryFan.mk (component (fatBarCellFst F p q) x) (component (fatBarCellSnd F p q) x)) := by
  letI : (evaluate x).IsRightAdjoint := (freeMarkedEvaluationAdjunction x).isRightAdjoint
  exact mapIsLimitOfPreservesOfIsLimit (evaluate x) _ _ (prodIsProd (fatWeightCell p) (fatBarDegree F q))

private def markedFatBarEvaluatedCellIso (p q : SemiSimplexCategory) :
    (evaluate x).obj (fatBarCell F p q) ≅ cellWeight p ⊗ cellDegree F x q :=
  (evaluatedFatBarCellIsLimit F x p q).conePointUniqueUpToIso
    (tensorProductIsBinaryProduct (cellWeight p) (cellDegree F x q))

private theorem markedFatBarEvaluatedCellIso_hom (p q : SemiSimplexCategory) :
    (markedFatBarEvaluatedCellIso F x p q).hom =
      lift (component (fatBarCellFst F p q) x) (component (fatBarCellSnd F p q) x) := by
  let h := evaluatedFatBarCellIsLimit F x p q
  let K := tensorProductIsBinaryProduct (cellWeight p) (cellDegree F x q)
  apply CartesianMonoidalCategory.hom_ext
  · exact (h.conePointUniqueUpToIso_hom_comp K ⟨WalkingPair.left⟩).trans (lift_fst _ _).symm
  · exact (h.conePointUniqueUpToIso_hom_comp K ⟨WalkingPair.right⟩).trans (lift_snd _ _).symm

private theorem markedFatBarEvaluatedCellIso_inv_fst (p q : SemiSimplexCategory) :
    (markedFatBarEvaluatedCellIso F x p q).inv ≫ component (fatBarCellFst F p q) x =
      fst (cellWeight p) (cellDegree F x q) :=
  (tensorProductIsBinaryProduct (cellWeight p) (cellDegree F x q)).conePointUniqueUpToIso_hom_comp
    (evaluatedFatBarCellIsLimit F x p q) ⟨WalkingPair.left⟩

private theorem markedFatBarEvaluatedCellIso_inv_snd (p q : SemiSimplexCategory) :
    (markedFatBarEvaluatedCellIso F x p q).inv ≫ component (fatBarCellSnd F p q) x =
      snd (cellWeight p) (cellDegree F x q) :=
  (tensorProductIsBinaryProduct (cellWeight p) (cellDegree F x q)).conePointUniqueUpToIso_hom_comp
    (evaluatedFatBarCellIsLimit F x p q) ⟨WalkingPair.right⟩

private abbrev cellWeightMap {p q : SemiSimplexCategory} (k : p ⟶ q) :
    cellWeight p ⟶ cellWeight q :=
  MarkedSSet.sharp.map (stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map k))

private abbrev cellDegreeMap {p q : SemiSimplexCategory} (k : p ⟶ q) :
    cellDegree F x q ⟶ cellDegree F x p :=
  markedBarHorizontalEvaluationMapMarked F x (SemiSimplexCategory.toSimplexCategory.map k).op

private theorem markedFatBarEvaluatedCellIso_hom_horizontal {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) :
    (evaluate x).map (((markedFatBarBifunctor F).map k.op).app r) ≫
        (markedFatBarEvaluatedCellIso F x r p).hom =
      (markedFatBarEvaluatedCellIso F x r q).hom ≫ cellWeight r ◁ cellDegreeMap F x k := by
  let E := evaluate x
  let a := ((markedFatBarBifunctor F).map k.op).app r
  let j := SemiSimplexCategory.toSimplexCategory.map k
  have h₁ : a ≫ fatBarCellFst F r p = fatBarCellFst F r q := by
    change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
    rw [Limits.prod.map_fst, Category.comp_id]
  have h₂ : a ≫ fatBarCellSnd F r p = fatBarCellSnd F r q ≫ markedBarHorizontalDiagramMap F j.op :=
    Limits.prod.map_snd _ _
  rw [markedFatBarEvaluatedCellIso_hom, markedFatBarEvaluatedCellIso_hom, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc]
    change E.map a ≫ E.map (fatBarCellFst F r p) =
      lift (component (fatBarCellFst F r q) x) (component (fatBarCellSnd F r q) x) ≫
        (cellWeight r ◁ cellDegreeMap F x k) ≫ fst (cellWeight r) (cellDegree F x p)
    rw [whiskerLeft_fst, lift_fst]
    change E.map a ≫ E.map (fatBarCellFst F r p) = E.map (fatBarCellFst F r q)
    rw [← E.map_comp, h₁]
  · rw [lift_snd, Category.assoc]
    change E.map a ≫ E.map (fatBarCellSnd F r p) =
      lift (component (fatBarCellFst F r q) x) (component (fatBarCellSnd F r q) x) ≫
        (cellWeight r ◁ cellDegreeMap F x k) ≫ snd (cellWeight r) (cellDegree F x p)
    rw [whiskerLeft_snd]
    erw [lift_snd_assoc]
    change E.map a ≫ E.map (fatBarCellSnd F r p) =
      E.map (fatBarCellSnd F r q) ≫ cellDegreeMap F x k
    rw [← E.map_comp, h₂, E.map_comp]
    exact congrArg (E.map (fatBarCellSnd F r q) ≫ ·)
      (markedBarHorizontalDiagramMap_component F j.op x)

private theorem markedFatBarEvaluatedCellIso_hom_weight {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) :
    (evaluate x).map (((markedFatBarBifunctor F).obj (op r)).map k) ≫
        (markedFatBarEvaluatedCellIso F x q r).hom =
      (markedFatBarEvaluatedCellIso F x p r).hom ≫ cellWeightMap k ▷ cellDegree F x r := by
  let E := evaluate x
  let a := ((markedFatBarBifunctor F).obj (op r)).map k
  have h₁ : a ≫ fatBarCellFst F q r = fatBarCellFst F p r ≫ fatMarkedBarWeight.map k :=
    Limits.prod.map_fst _ _
  have h₂ : a ≫ fatBarCellSnd F q r = fatBarCellSnd F p r := by
    change Limits.prod.map _ (𝟙 _) ≫ Limits.prod.snd = Limits.prod.snd
    rw [Limits.prod.map_snd, Category.comp_id]
  rw [markedFatBarEvaluatedCellIso_hom, markedFatBarEvaluatedCellIso_hom, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc]
    change E.map a ≫ E.map (fatBarCellFst F q r) =
      lift (component (fatBarCellFst F p r) x) (component (fatBarCellSnd F p r) x) ≫
        (cellWeightMap k ▷ cellDegree F x r) ≫ fst (cellWeight q) (cellDegree F x r)
    rw [whiskerRight_fst]
    erw [lift_fst_assoc]
    change E.map a ≫ E.map (fatBarCellFst F q r) =
      E.map (fatBarCellFst F p r) ≫ cellWeightMap k
    rw [← E.map_comp, h₁, E.map_comp]
    exact congrArg (E.map (fatBarCellFst F p r) ≫ ·)
      (component_constantMarkedDiagramMap (cellWeightMap k) x)
  · rw [lift_snd, Category.assoc]
    change E.map a ≫ E.map (fatBarCellSnd F q r) =
      lift (component (fatBarCellFst F p r) x) (component (fatBarCellSnd F p r) x) ≫
        (cellWeightMap k ▷ cellDegree F x r) ≫ snd (cellWeight q) (cellDegree F x r)
    rw [whiskerRight_snd]
    erw [lift_snd]
    change E.map a ≫ E.map (fatBarCellSnd F q r) = E.map (fatBarCellSnd F p r)
    rw [← E.map_comp, h₂]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
