module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderWeight
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarPrependChain
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

private abbrev fatBarInterval : MarkedSSet.{u} := MarkedSSet.sharp.obj (Δ[1] : SSet.{u})

local notation "I" => fatBarInterval

private abbrev succObj (p : SemiSimplexCategory) := ⦋p.len + 1⦌ₛ

private def fatBarCylinderParameterAndValue (p q : SemiSimplexCategory) :
    I ⊗ (cellWeight p ⊗ cellDegree F x q) ⟶ cellWeight (succObj p) ⊗ cellDegree F x (succObj q) :=
  (α_ I (cellWeight p) (cellDegree F x q)).inv ≫
    (fatBarCylinderWeight p ⊗ₘ fatBarPrependValue F x q)

private theorem fatBarCylinderParameterAndValue_horizontal {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) :
    (I ◁ (cellWeight r ◁ cellDegreeMap F x k)) ≫ fatBarCylinderParameterAndValue F x r p =
      fatBarCylinderParameterAndValue F x r q ≫ cellWeight (succObj r) ◁
        cellDegreeMap F x (fatBarPrependOperator k) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, s, a⟩
  let f := cellDegreeMap F x k ≫ fatBarPrependValue F x p
  let g := fatBarPrependValue F x q ≫ cellDegreeMap F x (fatBarPrependOperator k)
  change (fatBarCylinderParameter t s, f.hom.app d a) = (fatBarCylinderParameter t s, g.hom.app d a)
  exact congrArg (fun b ↦ (fatBarCylinderParameter t s, b.hom.app d a)) (fatBarPrependValue_naturality F x k)

private theorem fatBarCylinderParameterAndValue_weight {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) :
    (I ◁ (cellWeightMap k ▷ cellDegree F x r)) ≫ fatBarCylinderParameterAndValue F x q r =
      fatBarCylinderParameterAndValue F x p r ≫ cellWeightMap (fatBarPrependOperator k) ▷
        cellDegree F x (succObj r) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, s, a⟩
  exact congrArg (fun b ↦ (b, (fatBarPrependValue F x r).hom.app d a))
    (fatBarCylinderParameter_prepend k t s)

private def fatBarCylinderCell (p q : SemiSimplexCategory) :
    I ⊗ (evaluate x).obj (fatBarCell F p q) ⟶
      (evaluate x).obj (fatBarCell F (succObj p) (succObj q)) :=
  I ◁ (markedFatBarEvaluatedCellIso F x p q).hom ≫ fatBarCylinderParameterAndValue F x p q ≫
    (markedFatBarEvaluatedCellIso F x (succObj p) (succObj q)).inv

private theorem fatBarCylinderCell_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    I ◁ (evaluate x).map (((markedFatBarBifunctor F).map k.op).app r) ≫ fatBarCylinderCell F x r p =
      fatBarCylinderCell F x r q ≫
        (evaluate x).map (((markedFatBarBifunctor F).map (fatBarPrependOperator k).op).app (succObj r)) := by
  let E := evaluate x
  let xₚ := (markedFatBarEvaluatedCellIso F x r p).hom
  let xq := (markedFatBarEvaluatedCellIso F x r q).hom
  let yₚ := markedFatBarEvaluatedCellIso F x (succObj r) (succObj p)
  let yq := markedFatBarEvaluatedCellIso F x (succObj r) (succObj q)
  let a := ((markedFatBarBifunctor F).map k.op).app r
  let a' := ((markedFatBarBifunctor F).map (fatBarPrependOperator k).op).app (succObj r)
  apply (cancel_mono yₚ.hom).1
  change ((I ◁ E.map a) ≫ (I ◁ xₚ) ≫ fatBarCylinderParameterAndValue F x r p ≫ yₚ.inv) ≫ yₚ.hom =
    ((I ◁ xq) ≫ fatBarCylinderParameterAndValue F x r q ≫ yq.inv ≫ E.map a') ≫ yₚ.hom
  have h := markedFatBarEvaluatedCellIso_hom_horizontal F x (fatBarPrependOperator k) (succObj r)
  change E.map a' ≫ yₚ.hom = yq.hom ≫ _ at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (I ◁ E.map a), ← MonoidalCategory.whiskerLeft_comp,
    markedFatBarEvaluatedCellIso_hom_horizontal, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    fatBarCylinderParameterAndValue_horizontal]

private theorem fatBarCylinderCell_weight {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    I ◁ (evaluate x).map (((markedFatBarBifunctor F).obj (op r)).map k) ≫ fatBarCylinderCell F x q r =
      fatBarCylinderCell F x p r ≫
        (evaluate x).map (((markedFatBarBifunctor F).obj (op (succObj r))).map (fatBarPrependOperator k)) := by
  let E := evaluate x
  let xₚ := (markedFatBarEvaluatedCellIso F x p r).hom
  let xq := (markedFatBarEvaluatedCellIso F x q r).hom
  let yₚ := markedFatBarEvaluatedCellIso F x (succObj p) (succObj r)
  let yq := markedFatBarEvaluatedCellIso F x (succObj q) (succObj r)
  let a := ((markedFatBarBifunctor F).obj (op r)).map k
  let a' := ((markedFatBarBifunctor F).obj (op (succObj r))).map (fatBarPrependOperator k)
  apply (cancel_mono yq.hom).1
  change ((I ◁ E.map a) ≫ (I ◁ xq) ≫ fatBarCylinderParameterAndValue F x q r ≫ yq.inv) ≫ yq.hom =
    ((I ◁ xₚ) ≫ fatBarCylinderParameterAndValue F x p r ≫ yₚ.inv ≫ E.map a') ≫ yq.hom
  have h := markedFatBarEvaluatedCellIso_hom_weight F x (fatBarPrependOperator k) (succObj r)
  change E.map a' ≫ yq.hom = yₚ.hom ≫ _ at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (I ◁ E.map a), ← MonoidalCategory.whiskerLeft_comp,
    markedFatBarEvaluatedCellIso_hom_weight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    fatBarCylinderParameterAndValue_weight]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
