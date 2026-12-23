module

public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)

local notation "DB" => MarkedSimplicialPresheafDiagram B
local notation "DD" => MarkedSimplicialPresheafDiagram D

local instance (C : SmallSimplicialCategory.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram C) :=
  hasLimitsOfShape_of_markedValues

private abbrev R := (restrict i).obj F

private def markedConstantRestriction (A : MarkedSSet.{u}) :
    (constant A : DB) ⟶ (restrict i).obj (constant A : DD) :=
  ofMarkedComponents (F := constant A) (G := (restrict i).obj (constant A)) (fun _ ↦ 𝟙 A)
    (fun x y ↦ by
      let K := sharpHom x y
      let H := sharpHom (i.obj x) (i.obj y)
      let m : K ⟶ H := MarkedSSet.sharp.map (i.map x y)
      let P : DB := constant A
      let Q : DD := constant A
      have h : ((restrict i).obj Q).action x y = m ▷ A ≫ snd H A :=
        (markedAction_restrict i Q x y).trans (congrArg ((m ▷ A) ≫ ·)
          (constantMarkedAction A (i.obj x) (i.obj y)))
      calc
        P.action x y ≫ 𝟙 A = snd K A := (Category.comp_id _).trans (constantMarkedAction A x y)
        _ = ((restrict i).obj Q).action x y := ((whiskerRight_snd m A).symm.trans h.symm)
        _ = K ◁ 𝟙 A ≫ ((restrict i).obj Q).action x y :=
          ((congrArg (· ≫ ((restrict i).obj Q).action x y) (MonoidalCategory.whiskerLeft_id K A)).trans
            (Category.id_comp _)).symm)

private theorem markedConstantRestriction_component (A : MarkedSSet.{u}) (x : B) :
    component (markedConstantRestriction i A) x = 𝟙 A :=
  component_ofMarkedComponents _ _ x

private theorem markedConstantRestriction_natural {A A' : MarkedSSet.{u}} (f : A ⟶ A') :
    constantMarkedDiagramMap f ≫ markedConstantRestriction i A' =
      markedConstantRestriction i A ≫ (restrict i).map (constantMarkedDiagramMap f) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (constantMarkedDiagramMap f) x ≫ component (markedConstantRestriction i A') x =
    component (markedConstantRestriction i A) x ≫ component ((restrict i).map (constantMarkedDiagramMap f)) x
  rw [markedConstantRestriction_component, markedConstantRestriction_component,
    markedRestrict_component, component_constantMarkedDiagramMap, component_constantMarkedDiagramMap]
  exact (Category.comp_id f).trans (Category.id_comp f).symm

private def fatBarRestrictedCellIsLimit (p q : SemiSimplexCategory) :
    IsLimit (BinaryFan.mk ((restrict i).map (fatBarCellFst F p q)) ((restrict i).map (fatBarCellSnd F p q))) := by
  letI : (restrict i).IsRightAdjoint := (extendAdjunction i).isRightAdjoint
  exact mapIsLimitOfPreservesOfIsLimit (restrict i) _ _ (prodIsProd (fatWeightCell p) (fatBarDegree F q))

private def fatBarRelabelCell (p q : SemiSimplexCategory) :
    fatBarCell (R i F) p q ⟶ (restrict i).obj (fatBarCell F p q) :=
  BinaryFan.IsLimit.lift (fatBarRestrictedCellIsLimit i F p q)
    (fatBarCellFst (R i F) p q ≫ markedConstantRestriction i _)
    (fatBarCellSnd (R i F) p q ≫ markedBarHorizontalRelabel i F _)

private theorem fatBarRelabelCell_fst (p q : SemiSimplexCategory) :
    fatBarRelabelCell i F p q ≫ (restrict i).map (fatBarCellFst F p q) =
      fatBarCellFst (R i F) p q ≫ markedConstantRestriction i _ :=
  BinaryFan.IsLimit.lift_fst (fatBarRestrictedCellIsLimit i F p q) _ _

private theorem fatBarRelabelCell_snd (p q : SemiSimplexCategory) :
    fatBarRelabelCell i F p q ≫ (restrict i).map (fatBarCellSnd F p q) =
      fatBarCellSnd (R i F) p q ≫ markedBarHorizontalRelabel i F _ :=
  BinaryFan.IsLimit.lift_snd (fatBarRestrictedCellIsLimit i F p q) _ _

private theorem fatBarRelabelCell_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    ((markedFatBarBifunctor (R i F)).map k.op).app r ≫ fatBarRelabelCell i F r p =
      fatBarRelabelCell i F r q ≫ (restrict i).map (((markedFatBarBifunctor F).map k.op).app r) := by
  let S := restrict i
  let G := R i F
  let a := ((markedFatBarBifunctor G).map k.op).app r
  let b := ((markedFatBarBifunctor F).map k.op).app r
  let j := (SemiSimplexCategory.toSimplexCategory.map k).op
  let m := markedBarHorizontalDiagramMap G j
  let t := markedBarHorizontalDiagramMap F j
  have ha₁ : a ≫ fatBarCellFst G r p = fatBarCellFst G r q := by
    change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
    rw [Limits.prod.map_fst, Category.comp_id]
  have hb₁ : b ≫ fatBarCellFst F r p = fatBarCellFst F r q := by
    change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
    rw [Limits.prod.map_fst, Category.comp_id]
  have ha₂ : a ≫ fatBarCellSnd G r p = fatBarCellSnd G r q ≫ m := Limits.prod.map_snd _ _
  have hb₂ : b ≫ fatBarCellSnd F r p = fatBarCellSnd F r q ≫ t := Limits.prod.map_snd _ _
  change a ≫ fatBarRelabelCell i F r p = fatBarRelabelCell i F r q ≫ S.map b
  apply BinaryFan.IsLimit.hom_ext (fatBarRestrictedCellIsLimit i F r p)
  · change (_ ≫ _) ≫ S.map (fatBarCellFst F r p) = (_ ≫ _) ≫ S.map (fatBarCellFst F r p)
    rw [Category.assoc, Category.assoc, fatBarRelabelCell_fst, ← S.map_comp, hb₁, fatBarRelabelCell_fst,
      ← Category.assoc, ha₁]
  · change (_ ≫ _) ≫ S.map (fatBarCellSnd F r p) = (_ ≫ _) ≫ S.map (fatBarCellSnd F r p)
    rw [Category.assoc, Category.assoc, fatBarRelabelCell_snd, ← S.map_comp, hb₂, S.map_comp,
      ← Category.assoc (fatBarRelabelCell i F r q), fatBarRelabelCell_snd, ← Category.assoc a, ha₂,
      Category.assoc, Category.assoc]
    exact congrArg (fatBarCellSnd G r q ≫ ·) ((markedBarSimplicialRelabel i F).naturality j)

private theorem fatBarRelabelCell_weight {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    ((markedFatBarBifunctor (R i F)).obj (op r)).map k ≫ fatBarRelabelCell i F q r =
      fatBarRelabelCell i F p r ≫ (restrict i).map (((markedFatBarBifunctor F).obj (op r)).map k) := by
  let S := restrict i
  let G := R i F
  let a := ((markedFatBarBifunctor G).obj (op r)).map k
  let b := ((markedFatBarBifunctor F).obj (op r)).map k
  let j := MarkedSSet.sharp.map (stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map k))
  have ha₁ : a ≫ fatBarCellFst G q r = fatBarCellFst G p r ≫ constantMarkedDiagramMap j := Limits.prod.map_fst _ _
  have hb₁ : b ≫ fatBarCellFst F q r = fatBarCellFst F p r ≫ constantMarkedDiagramMap j := Limits.prod.map_fst _ _
  have ha₂ : a ≫ fatBarCellSnd G q r = fatBarCellSnd G p r := by
    change Limits.prod.map _ (𝟙 _) ≫ Limits.prod.snd = Limits.prod.snd
    rw [Limits.prod.map_snd, Category.comp_id]
  have hb₂ : b ≫ fatBarCellSnd F q r = fatBarCellSnd F p r := by
    change Limits.prod.map _ (𝟙 _) ≫ Limits.prod.snd = Limits.prod.snd
    rw [Limits.prod.map_snd, Category.comp_id]
  change a ≫ fatBarRelabelCell i F q r = fatBarRelabelCell i F p r ≫ S.map b
  apply BinaryFan.IsLimit.hom_ext (fatBarRestrictedCellIsLimit i F q r)
  · change (_ ≫ _) ≫ S.map (fatBarCellFst F q r) = (_ ≫ _) ≫ S.map (fatBarCellFst F q r)
    rw [Category.assoc, Category.assoc, fatBarRelabelCell_fst, ← S.map_comp, hb₁, S.map_comp,
      ← Category.assoc (fatBarRelabelCell i F p r), fatBarRelabelCell_fst, ← Category.assoc a, ha₁,
      Category.assoc, Category.assoc]
    exact congrArg (fatBarCellFst G p r ≫ ·) (markedConstantRestriction_natural i j)
  · change (_ ≫ _) ≫ S.map (fatBarCellSnd F q r) = (_ ≫ _) ≫ S.map (fatBarCellSnd F q r)
    rw [Category.assoc, Category.assoc, fatBarRelabelCell_snd, ← S.map_comp, hb₂, fatBarRelabelCell_snd,
      ← Category.assoc, ha₂]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
