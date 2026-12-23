module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionMates
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarFunctorial
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFunctorial
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {A B : SmallSimplicialCategory.{u}}

local instance (C : SmallSimplicialCategory.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram C) :=
  hasLimitsOfShape_of_markedValues

private theorem markedScalarMap_fst {G H : MarkedSimplicialPresheafDiagram A}
    (W : MarkedSSet.{u}) (f : G ⟶ H) :
    markedScalarMap W f ≫ markedScalarDiagramFst H W = markedScalarDiagramFst G W := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedScalarMap W f) x ≫ component (markedScalarDiagramFst H W) x =
    component (markedScalarDiagramFst G W) x
  rw [markedScalarMap_component, markedScalarDiagramFst_component, markedScalarDiagramFst_component]
  exact whiskerLeft_fst _ _

private theorem markedScalarMap_snd {G H : MarkedSimplicialPresheafDiagram A}
    (W : MarkedSSet.{u}) (f : G ⟶ H) :
    markedScalarMap W f ≫ markedScalarDiagramProjection W H = markedScalarDiagramProjection W G ≫ f := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap W f) x ≫ component (markedScalarDiagramProjection W H) x =
    component (markedScalarDiagramProjection W G) x ≫ component f x
  rw [markedScalarMap_component, markedScalarDiagramProjection_component, markedScalarDiagramProjection_component]
  exact whiskerLeft_snd _ _

private theorem markedScalarRestrictIso_fst (j : A ⟶ B) (W : MarkedSSet.{u}) (H : MarkedSimplicialPresheafDiagram B) :
    (markedScalarRestrictIso j W H).hom ≫ (restrict j).map (markedScalarDiagramFst H W) =
      markedScalarDiagramFst ((restrict j).obj H) W ≫ markedConstantRestriction j W :=
  BinaryFan.IsLimit.lift_fst (restrictedScalarLimit j W H) _ _

private theorem markedScalarRestrictIso_snd (j : A ⟶ B) (W : MarkedSSet.{u}) (H : MarkedSimplicialPresheafDiagram B) :
    (markedScalarRestrictIso j W H).hom ≫ (restrict j).map (markedScalarDiagramProjection W H) =
      markedScalarDiagramProjection W ((restrict j).obj H) :=
  BinaryFan.IsLimit.lift_snd (restrictedScalarLimit j W H) _ _

private theorem fatBarScalarCellIso_fst (G : MarkedSimplicialPresheafDiagram A)
    (p q : SemiSimplexCategory) :
    (fatBarScalarCellIso G p q).hom ≫ markedScalarDiagramFst (fatBarDegree G q) (cellWeight p) =
      fatBarCellFst G p q :=
  IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd (fatWeightCell p) (fatBarDegree G q))
    (markedScalarDiagramBinaryFanIsLimit (fatBarDegree G q) (cellWeight p)) ⟨WalkingPair.left⟩

private theorem fatBarScalarCellIso_snd (G : MarkedSimplicialPresheafDiagram A)
    (p q : SemiSimplexCategory) :
    (fatBarScalarCellIso G p q).hom ≫ markedScalarDiagramProjection (cellWeight p) (fatBarDegree G q) =
      fatBarCellSnd G p q :=
  IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd (fatWeightCell p) (fatBarDegree G q))
    (markedScalarDiagramBinaryFanIsLimit (fatBarDegree G q) (cellWeight p)) ⟨WalkingPair.right⟩

variable (j : A ⟶ B) {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H)

private theorem markedFatBarCellMap_fst (p q : SemiSimplexCategory) :
    (markedFatBarCellMap f (op q)).app p ≫ fatBarCellFst ((restrict j).obj H) p q = fatBarCellFst G p q := by
  change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
  rw [Limits.prod.map_fst, Category.comp_id]

private theorem markedFatBarCellMap_snd (p q : SemiSimplexCategory) :
    (markedFatBarCellMap f (op q)).app p ≫ fatBarCellSnd ((restrict j).obj H) p q =
      fatBarCellSnd G p q ≫ (markedBarSimplicialTransport f).app (op ⦋q.len⦌) :=
  Limits.prod.map_snd _ _

/-- Before marked left extension, the exact fat cell transports its
sharp parameter by identity and its coefficient by the original
bar relabeling. -/
private theorem fatBarScalarCell_relabel (p q : SemiSimplexCategory) :
    (markedFatBarCellMap f (op q)).app p ≫ fatBarRelabelCell j H p q ≫
      (restrict j).map (fatBarScalarCellIso H p q).hom =
    (fatBarScalarCellIso G p q).hom ≫ markedScalarMap (cellWeight p)
      ((markedBarSimplicialTransport f).app (op ⦋q.len⦌) ≫ (markedBarSimplicialRelabel j H).app (op ⦋q.len⦌)) ≫
      (markedScalarRestrictIso j (cellWeight p) (fatBarDegree H q)).hom := by
  let R := restrict j
  let W := cellWeight.{u} p
  let X := fatBarDegree G q
  let Y := fatBarDegree H q
  let a := (markedFatBarCellMap f (op q)).app p
  let b := fatBarRelabelCell j H p q
  let k := (markedBarSimplicialTransport f).app (op ⦋q.len⦌)
  let l := (markedBarSimplicialRelabel j H).app (op ⦋q.len⦌)
  let u := (fatBarScalarCellIso G p q).hom
  let v := (fatBarScalarCellIso H p q).hom
  let r := (markedScalarRestrictIso j W Y).hom
  have h₀ : b ≫ R.map (fatBarCellFst H p q) =
      fatBarCellFst ((restrict j).obj H) p q ≫ markedConstantRestriction j W :=
    fatBarRelabelCell_fst j H p q
  have h₁ : b ≫ R.map (fatBarCellSnd H p q) =
      fatBarCellSnd ((restrict j).obj H) p q ≫ l :=
    fatBarRelabelCell_snd j H p q
  apply BinaryFan.IsLimit.hom_ext (restrictedScalarLimit j W Y)
  · change (a ≫ b ≫ R.map v) ≫ R.map (markedScalarDiagramFst Y W) =
      (u ≫ markedScalarMap W (k ≫ l) ≫ r) ≫ R.map (markedScalarDiagramFst Y W)
    simp only [Category.assoc]
    rw [← R.map_comp, fatBarScalarCellIso_fst, h₀, ← Category.assoc a,
      markedFatBarCellMap_fst, markedScalarRestrictIso_fst, ← Category.assoc (markedScalarMap W (k ≫ l))]
    have h : markedScalarMap W (k ≫ l) ≫ markedScalarDiagramFst (R.obj Y) W =
        markedScalarDiagramFst X W :=
      markedScalarMap_fst W (k ≫ l)
    exact (congrArg (· ≫ markedConstantRestriction j W) (fatBarScalarCellIso_fst G p q).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (fun a ↦ u ≫ a ≫ markedConstantRestriction j W) h.symm))
  · change (a ≫ b ≫ R.map v) ≫ R.map (markedScalarDiagramProjection W Y) =
      (u ≫ markedScalarMap W (k ≫ l) ≫ r) ≫ R.map (markedScalarDiagramProjection W Y)
    simp only [Category.assoc]
    rw [← R.map_comp, fatBarScalarCellIso_snd, h₁, ← Category.assoc a,
      markedFatBarCellMap_snd, markedScalarRestrictIso_snd, markedScalarMap_snd,
      ← Category.assoc u, fatBarScalarCellIso_snd]
    exact Category.assoc _ _ _

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
