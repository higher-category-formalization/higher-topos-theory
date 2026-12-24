module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonalValue
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonalValue
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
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

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape (Discrete WalkingPair) D :=
  hasLimitsOfShape_of_markedValues

local instance : HasColimitsOfSize.{0, 0} D :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private abbrev weightIndex := SemiSimplexCategory.toSimplexCategory

private abbrev fatWeightCell (p : SemiSimplexCategory) : D :=
  (fatMarkedBarWeight (B := B)).obj p

private abbrev fatBarDegree (q : SemiSimplexCategory) : D :=
  (fatMarkedBarDiagram F).obj (op q)

private abbrev fatBarCell (p q : SemiSimplexCategory) : D :=
  ((markedFatBarBifunctor F).obj (op q)).obj p

private def fatBarCellFst (p q : SemiSimplexCategory) :
    fatBarCell F p q ⟶ fatWeightCell p := Limits.prod.fst

private def fatBarCellSnd (p q : SemiSimplexCategory) :
    fatBarCell F p q ⟶ fatBarDegree F q := Limits.prod.snd

private def fatBarDiagonalCell (q : SemiSimplexCategory) :
    fatBarCell F q q ⟶ markedBarDiagonalDiagram F :=
  ofMarkedComponents (fun x ↦
      lift (component (fatBarCellFst F q q) x) (component (fatBarCellSnd F q q) x) ≫
        markedBarDiagonalValueCell F x (weightIndex.obj q)) (fun x y ↦ by
    let n := weightIndex.obj q
    let X := fatBarCell F q q
    let fst := fatBarCellFst F q q
    let snd := fatBarCellSnd F q q
    have h₁ := marked_component_action fst x y
    change X.action x y ≫ component fst x =
      sharpHom x y ◁ component fst y ≫ (constant (sharp.obj (stdSimplex.obj n)) : D).action x y at h₁
    rw [constantMarkedAction] at h₁
    have h₂ := marked_component_action snd x y
    change X.action x y ≫ component snd x =
      sharpHom x y ◁ component snd y ≫ (markedBarHorizontalDiagram F (op n)).action x y at h₂
    rw [markedBarHorizontalDiagram_action] at h₂
    rw [markedBarDiagonalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    let a' := (X.action x y).hom.app d (g, a)
    let t := (component fst y).hom.app d a
    let c : hChain F y (op n) d := (component snd y).hom.app d a
    have ht : (component fst x).hom.app d a' = t :=
      congrArg (fun k ↦ k.hom.app d (g, a)) h₁
    have hc : (component snd x).hom.app d a' = c ⋙ markedBarEvaluationPrecompose F g :=
      congrArg (fun k ↦ k.hom.app d (g, a)) h₂
    change (markedBarHorizontalEvaluationMap F x
          (SSet.stdSimplex.objEquiv ((component fst x).hom.app d a')).op).app d
          ((component snd x).hom.app d a') =
      (markedBarHorizontalEvaluationMap F y (SSet.stdSimplex.objEquiv t).op).app d c ⋙
        markedBarEvaluationPrecompose F g
    rw [ht, hc]
    rfl)

private theorem fatBarDiagonalCell_component (q : SemiSimplexCategory) (x : B) :
    component (fatBarDiagonalCell F q) x =
      lift (component (fatBarCellFst F q q) x) (component (fatBarCellSnd F q q) x) ≫
        markedBarDiagonalValueCell F x (weightIndex.obj q) :=
  component_ofMarkedComponents _ _ x

private theorem fatBarDiagonalCell_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    ((markedFatBarBifunctor F).map k.op).app p ≫ fatBarDiagonalCell F p =
      ((markedFatBarBifunctor F).obj (op q)).map k ≫ fatBarDiagonalCell F q := by
  let j := weightIndex.map k
  let a : fatBarCell F p q ⟶ fatBarCell F p p := ((markedFatBarBifunctor F).map k.op).app p
  let b : fatBarCell F p q ⟶ fatBarCell F q q := ((markedFatBarBifunctor F).obj (op q)).map k
  have ha₁ : a ≫ fatBarCellFst F p p = fatBarCellFst F p q := by
    change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
    rw [Limits.prod.map_fst, Category.comp_id]
  have ha₂ : a ≫ fatBarCellSnd F p p =
      fatBarCellSnd F p q ≫ markedBarHorizontalDiagramMap F j.op := by
    exact Limits.prod.map_snd _ _
  have hb₁ : b ≫ fatBarCellFst F q q =
      fatBarCellFst F p q ≫ fatMarkedBarWeight.map k := by
    exact Limits.prod.map_fst _ _
  have hb₂ : b ≫ fatBarCellSnd F q q = fatBarCellSnd F p q := by
    change Limits.prod.map _ (𝟙 _) ≫ Limits.prod.snd = Limits.prod.snd
    rw [Limits.prod.map_snd, Category.comp_id]
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (a ≫ fatBarDiagonalCell F p) = E.map (b ≫ fatBarDiagonalCell F q)
  rw [E.map_comp, E.map_comp]
  change component a x ≫ component (fatBarDiagonalCell F p) x =
    component b x ≫ component (fatBarDiagonalCell F q) x
  rw [fatBarDiagonalCell_component, fatBarDiagonalCell_component, ← Category.assoc, ← Category.assoc,
    comp_lift, comp_lift]
  change lift (E.map a ≫ E.map (fatBarCellFst F p p)) (E.map a ≫ E.map (fatBarCellSnd F p p)) ≫
      markedBarDiagonalValueCell F x (weightIndex.obj p) =
    lift (E.map b ≫ E.map (fatBarCellFst F q q)) (E.map b ≫ E.map (fatBarCellSnd F q q)) ≫
      markedBarDiagonalValueCell F x (weightIndex.obj q)
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ha₁, ha₂, hb₁, hb₂, E.map_comp,
    E.map_comp]
  have hweight : E.map (fatMarkedBarWeight.map k) = MarkedSSet.sharp.map (stdSimplex.map j) :=
    component_constantMarkedDiagramMap _ x
  change lift (component (fatBarCellFst F p q) x) (component (fatBarCellSnd F p q) x ≫
        component (markedBarHorizontalDiagramMap F j.op) x) ≫
      markedBarDiagonalValueCell F x (weightIndex.obj p) =
    lift (component (fatBarCellFst F p q) x ≫ E.map (fatMarkedBarWeight.map k))
        (component (fatBarCellSnd F p q) x) ≫
      markedBarDiagonalValueCell F x (weightIndex.obj q)
  rw [hweight, markedBarHorizontalDiagramMap_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro w
  let t := (component (fatBarCellFst F p q) x).hom.app d w
  let c : hChain F x (op (weightIndex.obj q)) d :=
    (component (fatBarCellSnd F p q) x).hom.app d w
  let θ : d.unop ⟶ weightIndex.obj p := SSet.stdSimplex.objEquiv t
  change (markedBarHorizontalEvaluationMap F x θ.op).app d
      ((markedBarHorizontalEvaluationMap F x j.op).app d c) =
    (markedBarHorizontalEvaluationMap F x (θ ≫ j).op).app d c
  change (SimplexCategory.toCat.map θ).toFunctor ⋙ ((SimplexCategory.toCat.map j).toFunctor ⋙ c) =
    (SimplexCategory.toCat.map (θ ≫ j)).toFunctor ⋙ c
  rw [SimplexCategory.toCat.map_comp]
  rfl

/-- The actual comparison from the fat coend to the original marked
diagonal, respecting the original enriched action. -/
def markedFatBarToDiagonal : markedFatBar F ⟶ markedBarDiagonalDiagram F :=
  coend.desc (fatBarDiagonalCell F) (fun {_ _} k ↦ fatBarDiagonalCell_dinatural F k)

private theorem fatBarDiagonalCell_augmentation (q : SemiSimplexCategory) :
    fatBarDiagonalCell F q ≫ markedBarDiagonalDiagramAugmentation F = markedFatBarAugmentationCell F q := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let n := weightIndex.obj q
  change E.map (fatBarDiagonalCell F q ≫ markedBarDiagonalDiagramAugmentation F) =
    E.map (fatBarCellSnd F q q ≫ markedBarHorizontalAugmentation F (op n))
  rw [E.map_comp, E.map_comp]
  have h : component (markedBarDiagonalDiagramAugmentation F) x =
      markedBarEvaluationDiagonalAugmentationMarked F x := component_ofMarkedComponents _ _ x
  change component (fatBarDiagonalCell F q) x ≫ component (markedBarDiagonalDiagramAugmentation F) x =
    component (fatBarCellSnd F q q) x ≫ component (markedBarHorizontalAugmentation F (op n)) x
  rw [fatBarDiagonalCell_component, h, markedBarHorizontalAugmentation_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let t := (component (fatBarCellFst F q q) x).hom.app d z
  let a : hChain F x (op n) d := (component (fatBarCellSnd F q q) x).hom.app d z
  let j : Fin (n.len + 1) := (SSet.stdSimplex.objEquiv t).toOrderHom 0
  change (a.obj j).1 = (a.obj 0).1
  exact (horizontalEvaluationIndex_eq F x (a.map (homOfLE (Fin.zero_le j)))).symm

/-- The fat-to-diagonal comparison is strictly over the original marked diagram. -/
theorem markedFatBarToDiagonal_augmentation :
    markedFatBarToDiagonal F ≫ markedBarDiagonalDiagramAugmentation F = markedFatBarAugmentation F := by
  apply coend.hom_ext (F := markedFatBarBifunctor F)
  intro q
  change coend.ι (markedFatBarBifunctor F) q ≫
      coend.desc (fatBarDiagonalCell F) _ ≫ markedBarDiagonalDiagramAugmentation F =
    coend.ι (markedFatBarBifunctor F) q ≫ coend.desc (markedFatBarAugmentationCell F) _
  rw [coend.ι_desc_assoc, coend.ι_desc]
  exact fatBarDiagonalCell_augmentation F q

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
