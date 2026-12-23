module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderEndpointCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderEndpointCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarIdentityCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSharpContraction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

set_option quotPrecheck false in
local notation "Z" => (evaluate x).obj (markedFatBar F)
local notation "I" => fatBarInterval

local instance : HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram B) :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private def fatBarRawCellInclusion (q : SemiSimplexCategory) :
    cellWeight q ⊗ cellDegree F x q ⟶ Z :=
  (markedFatBarEvaluatedCellIso F x q q).inv ≫ (evaluate x).map (markedFatBarCellInclusion F q)

private theorem fatBarRawCellInclusion_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    cellWeight p ◁ cellDegreeMap F x k ≫ fatBarRawCellInclusion F x p =
      cellWeightMap k ▷ cellDegree F x q ≫ fatBarRawCellInclusion F x q := by
  let E := evaluate x
  let T := markedFatBarBifunctor F
  let a := (T.map k.op).app p
  let b := (T.obj (op q)).map k
  let z := (markedFatBarEvaluatedCellIso F x p q).hom
  let zₚ := markedFatBarEvaluatedCellIso F x p p
  let zq := markedFatBarEvaluatedCellIso F x q q
  let ιₚ := markedFatBarCellInclusion F p
  let ιq := markedFatBarCellInclusion F q
  have ha : E.map a ≫ zₚ.hom = z ≫ cellWeight p ◁ cellDegreeMap F x k :=
    markedFatBarEvaluatedCellIso_hom_horizontal F x k p
  have hb : E.map b ≫ zq.hom = z ≫ cellWeightMap k ▷ cellDegree F x q :=
    markedFatBarEvaluatedCellIso_hom_weight F x k q
  apply (cancel_epi z).1
  change z ≫ (cellWeight p ◁ cellDegreeMap F x k) ≫ zₚ.inv ≫ E.map ιₚ =
    z ≫ (cellWeightMap k ▷ cellDegree F x q) ≫ zq.inv ≫ E.map ιq
  rw [← Category.assoc z, ← Category.assoc z, ← ha, ← hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← E.map_comp, ← E.map_comp]
  exact congrArg E.map (coend.condition T k)

private theorem fatBarCylinder_ι (q : SemiSimplexCategory) (i : Fin 2) :
    (evaluate x).map (markedFatBarCellInclusion F q) ≫ sharpIntervalVertex Z i ≫ markedFatBarCylinder F x =
      (markedFatBarEvaluatedCellIso F x q q).hom ≫ sharpIntervalVertex _ i ≫
        fatBarCylinderParameterAndValue F x q q ≫ fatBarRawCellInclusion F x (succObj q) := by
  rw [← Category.assoc, sharpIntervalVertex_naturality, Category.assoc, markedFatBarCylinder_cell]
  change sharpIntervalVertex _ i ≫
      ((I ◁ (markedFatBarEvaluatedCellIso F x q q).hom) ≫ fatBarCylinderParameterAndValue F x q q ≫
        (markedFatBarEvaluatedCellIso F x (succObj q) (succObj q)).inv) ≫
        (evaluate x).map (markedFatBarCellInclusion F (succObj q)) = _
  rw [Category.assoc, ← Category.assoc (sharpIntervalVertex _ i), ← sharpIntervalVertex_naturality]
  simp only [Category.assoc]
  rfl

/-- The final endpoint of the sharp fat cylinder is the original identity. -/
theorem markedFatBarCylinder_endpoint_one :
    sharpIntervalVertex Z 1 ≫ markedFatBarCylinder F x = 𝟙 Z := by
  apply markedFatBarMapped_hom_ext F (cofreeMarkedEvaluationAdjunction x)
  intro q
  rw [fatBarCylinder_ι, ← Category.assoc (sharpIntervalVertex _ 1),
    fatBarCylinderParameterAndValue_endpoint_one]
  simp only [Category.assoc]
  rw [← fatBarRawCellInclusion_dinatural F x (fatBarTail q),
    ← Category.assoc (cellWeight q ◁ fatBarPrependValue F x q), ← MonoidalCategory.whiskerLeft_comp,
    fatBarPrependValue_tail]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  change (markedFatBarEvaluatedCellIso F x q q).hom ≫
    (markedFatBarEvaluatedCellIso F x q q).inv ≫ (evaluate x).map (markedFatBarCellInclusion F q) = _
  exact Iso.hom_inv_id_assoc _ _

private theorem fatBarCellZeroWeight_pair (q : SemiSimplexCategory) :
    lift (fatBarCellZeroWeight F x q) (snd _ _ ≫ fatBarPrependValue F x q) ≫
      cellWeight ⦋0⦌ₛ ◁ cellDegreeMap F x (fatBarHead q) =
    (snd _ _ ≫ markedBarHorizontalAugmentationValueMarked F x (op ⦋q.len⦌)) ≫
      lift (fatBarZeroWeight F x) (fatBarIdentityValue F x) := by
  rw [comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    erw [lift_fst]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    erw [lift_snd, Category.assoc, fatBarPrependValue_head]

/-- The initial endpoint of the sharp fat cylinder is the marked augmentation
followed by the actual identity section in the zero cell. -/
theorem markedFatBarCylinder_endpoint_zero :
    sharpIntervalVertex Z 0 ≫ markedFatBarCylinder F x =
      (evaluate x).map (markedFatBarAugmentation F) ≫ markedFatBarIdentity F x := by
  let E := evaluate x
  apply markedFatBarMapped_hom_ext F (cofreeMarkedEvaluationAdjunction x)
  intro q
  rw [fatBarCylinder_ι, ← Category.assoc (sharpIntervalVertex _ 0),
    fatBarCylinderParameterAndValue_endpoint_zero]
  simp only [Category.assoc]
  rw [← fatBarRawCellInclusion_dinatural F x (fatBarHead q), ← Category.assoc (lift _ _),
    fatBarCellZeroWeight_pair, ← Category.assoc (E.map (markedFatBarCellInclusion F q)),
    markedFatBarAugmentation_cell]
  change (markedFatBarEvaluatedCellIso F x q q).hom ≫
      (snd _ _ ≫ markedBarHorizontalAugmentationValueMarked F x (op ⦋q.len⦌)) ≫
        lift (fatBarZeroWeight F x) (fatBarIdentityValue F x) ≫
        fatBarRawCellInclusion F x ⦋0⦌ₛ =
    E.map (fatBarCellSnd F q q ≫ markedBarHorizontalAugmentation F (op ⦋q.len⦌)) ≫ markedFatBarIdentity F x
  rw [E.map_comp, markedFatBarEvaluatedCellIso_hom]
  let Q : MarkedSSet.{u} := cellWeight q
  let H : MarkedSSet.{u} := cellDegree F x q
  let A : MarkedSSet.{u} := (evaluate x).obj (fatBarCell F q q)
  let a : A ⟶ Q := component (fatBarCellFst F q q) x
  let b : A ⟶ H := component (fatBarCellSnd F q q) x
  let r : H ⟶ F.value x := markedBarHorizontalAugmentationValueMarked F x (op ⦋q.len⦌)
  let s : F.value x ⟶ Z := lift (fatBarZeroWeight F x) (fatBarIdentityValue F x) ≫ fatBarRawCellInclusion F x ⦋0⦌ₛ
  change lift a b ≫ (snd Q H ≫ r) ≫ s =
    (E.map (fatBarCellSnd F q q) ≫ E.map (markedBarHorizontalAugmentation F (op ⦋q.len⦌))) ≫
      markedFatBarIdentity F x
  have hr : E.map (markedBarHorizontalAugmentation F (op ⦋q.len⦌)) = r :=
    markedBarHorizontalAugmentation_component F (op ⦋q.len⦌) x
  have hs : markedFatBarIdentity F x = s :=
    Category.assoc _ _ _
  calc
    lift a b ≫ (snd Q H ≫ r) ≫ s = (lift a b ≫ snd Q H) ≫ r ≫ s := by
      simp only [Category.assoc]
    _ = b ≫ r ≫ s := congrArg (fun z ↦ z ≫ r ≫ s) (lift_snd a b)
    _ = (E.map (fatBarCellSnd F q q) ≫ E.map (markedBarHorizontalAugmentation F (op ⦋q.len⦌))) ≫
        markedFatBarIdentity F x := by
      exact (Category.assoc b r s).symm.trans (congrArg₂ (· ≫ ·) (congrArg (b ≫ ·) hr.symm) hs.symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
