module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderCell
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarIdentityCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarIdentityCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

local notation "I" => fatBarInterval

local instance : HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram B) :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private abbrev evaluatedCylinderFunctor := evaluate x ⋙ tensorLeft (fatBarInterval : MarkedSSet.{u})

private def fatBarCylinderCellMap (q : SemiSimplexCategory) :
    (evaluatedCylinderFunctor x).obj (((markedFatBarBifunctor F).obj (op q)).obj q) ⟶
      (evaluate x).obj (markedFatBar F) :=
  fatBarCylinderCell F x q q ≫ (evaluate x).map (markedFatBarCellInclusion F (succObj q))

private theorem fatBarCylinderCellMap_dinatural
    {p q : SemiSimplexCategory} (k : p ⟶ q) :
    (evaluatedCylinderFunctor x).map (((markedFatBarBifunctor F).map k.op).app p) ≫
      fatBarCylinderCellMap F x p =
    (evaluatedCylinderFunctor x).map (((markedFatBarBifunctor F).obj (op q)).map k) ≫
      fatBarCylinderCellMap F x q := by
  let E := evaluate x
  let T := markedFatBarBifunctor F
  let j := fatBarPrependOperator k
  let a := (T.map j.op).app (succObj p)
  let b := (T.obj (op (succObj q))).map j
  let ιₚ := markedFatBarCellInclusion F (succObj p)
  let ιq := markedFatBarCellInclusion F (succObj q)
  change (I ◁ E.map ((T.map k.op).app p)) ≫ fatBarCylinderCell F x p p ≫ E.map ιₚ =
    (I ◁ E.map ((T.obj (op q)).map k)) ≫ fatBarCylinderCell F x q q ≫ E.map ιq
  rw [← Category.assoc, ← Category.assoc, fatBarCylinderCell_horizontal, fatBarCylinderCell_weight]
  change (fatBarCylinderCell F x p q ≫ E.map a) ≫ E.map ιₚ =
    (fatBarCylinderCell F x p q ≫ E.map b) ≫ E.map ιq
  rw [Category.assoc, Category.assoc, ← E.map_comp, ← E.map_comp]
  exact congrArg (fun m ↦ fatBarCylinderCell F x p q ≫ E.map m) (coend.condition T j)

/-- The actual sharp interval cylinder of the evaluated fat bar. -/
def markedFatBarCylinder :
    MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ (evaluate x).obj (markedFatBar F) ⟶ (evaluate x).obj (markedFatBar F) :=
  markedFatBarMappedDesc F ((cofreeMarkedEvaluationAdjunction x).comp (ihom.adjunction I))
    (fatBarCylinderCellMap F x) (fun {_ _} k ↦ fatBarCylinderCellMap_dinatural F x k)

private theorem markedFatBarCylinder_cell (q : SemiSimplexCategory) :
    I ◁ (evaluate x).map (markedFatBarCellInclusion F q) ≫ markedFatBarCylinder F x =
      fatBarCylinderCellMap F x q :=
  markedFatBarMappedDesc_ι F ((cofreeMarkedEvaluationAdjunction x).comp (ihom.adjunction I))
    (fatBarCylinderCellMap F x) _ q

private theorem markedFatBarAugmentation_cell (q : SemiSimplexCategory) :
    (evaluate x).map (markedFatBarCellInclusion F q) ≫ (evaluate x).map (markedFatBarAugmentation F) =
      (evaluate x).map (markedFatBarAugmentationCell F q) := by
  rw [← (evaluate x).map_comp]
  exact congrArg (evaluate x).map (coend.ι_desc (F := markedFatBarBifunctor F) _ _ q)

private def fatBarSectionCell :
    F.value x ⟶ (evaluate x).obj (fatBarCell F ⦋0⦌ₛ ⦋0⦌ₛ) :=
  lift (fatBarZeroWeight F x) (fatBarIdentityValue F x) ≫
    (markedFatBarEvaluatedCellIso F x ⦋0⦌ₛ ⦋0⦌ₛ).inv

/-- The strict section at each actual marked evaluation, using the
identity factorization in the zero cell of the fat coend. -/
def markedFatBarIdentity : (evaluate x).obj F ⟶ (evaluate x).obj (markedFatBar F) :=
  fatBarSectionCell F x ≫ (evaluate x).map (markedFatBarCellInclusion F ⦋0⦌ₛ)

/-- The marked fat augmentation is strictly split on evaluations. -/
theorem markedFatBarIdentity_augmentation :
    markedFatBarIdentity F x ≫ (evaluate x).map (markedFatBarAugmentation F) = 𝟙 ((evaluate x).obj F) := by
  let E := evaluate x
  rw [markedFatBarIdentity, Category.assoc, markedFatBarAugmentation_cell]
  change fatBarSectionCell F x ≫ E.map (fatBarCellSnd F ⦋0⦌ₛ ⦋0⦌ₛ ≫
    markedBarHorizontalAugmentation F (op ⦋0⦌)) = 𝟙 (F.value x)
  rw [E.map_comp]
  change (lift (fatBarZeroWeight F x) (fatBarIdentityValue F x) ≫
    (markedFatBarEvaluatedCellIso F x ⦋0⦌ₛ ⦋0⦌ₛ).inv) ≫
      component (fatBarCellSnd F ⦋0⦌ₛ ⦋0⦌ₛ) x ≫
      component (markedBarHorizontalAugmentation F (op ⦋0⦌)) x = 𝟙 (F.value x)
  rw [Category.assoc, ← Category.assoc (markedFatBarEvaluatedCellIso F x ⦋0⦌ₛ ⦋0⦌ₛ).inv, markedFatBarEvaluatedCellIso_inv_snd]
  erw [lift_snd_assoc,
    markedBarHorizontalAugmentation_component]
  exact fatBarIdentityValue_augmentation F x

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
