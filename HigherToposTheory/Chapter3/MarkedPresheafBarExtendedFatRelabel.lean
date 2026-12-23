module

public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarFunctorial

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

/-- The actual fat resolution restricted to a label, then left
extended back to the full indexing category. -/
def relativeExtendedFatBar : MarkedSimplicialPresheafDiagram D :=
  (extend i).obj (markedFatBar ((restrict i).obj F))

/-- The augmentation of the actual relative fat bar with the original
extension–restriction counit. -/
def relativeExtendedFatBarAugmentation : relativeExtendedFatBar i F ⟶ F :=
  (extend i).map (markedFatBarAugmentation ((restrict i).obj F)) ≫ (extendAdjunction i).counit.app F

private def relativeExtendedFatBarRelabelMate :
    markedFatBar ((restrict (j ≫ i)).obj F) ⟶ (restrict (j ≫ i)).obj (relativeExtendedFatBar i F) :=
  markedFatBarMap ((markedRestrictionCompositionIso i j).hom.app F) ≫
    markedFatBarRestrictionComparison j ((restrict i).obj F) ≫
    (restrict j).map ((extendAdjunction i).unit.app (markedFatBar ((restrict i).obj F))) ≫
    (markedRestrictionCompositionIso i j).inv.app (relativeExtendedFatBar i F)

/-- Relabel the actual relative fat bar by the transposed original
restriction comparison. -/
def relativeExtendedFatBarRelabel :
    relativeExtendedFatBar (j ≫ i) F ⟶ relativeExtendedFatBar i F :=
  ((extendAdjunction (j ≫ i)).homEquiv _ _).symm (relativeExtendedFatBarRelabelMate i j F)

/-- Relabeling the original cofibrant resolution preserves its
augmentation to the original marked diagram. -/
theorem relativeExtendedFatBarRelabel_augmentation :
    relativeExtendedFatBarRelabel i j F ≫ relativeExtendedFatBarAugmentation i F =
      relativeExtendedFatBarAugmentation (j ≫ i) F := by
  let R := restrict i
  let S := restrict j
  let L := extend i
  let T := restrict (j ≫ i)
  let e := extendAdjunction i
  let d := extendAdjunction (j ≫ i)
  let Q := markedRestrictionCompositionIso i j
  let G := R.obj F
  let b := markedFatBar G
  let p := relativeExtendedFatBarAugmentation i F
  let q := markedFatBarAugmentation G
  have h : e.unit.app b ≫ R.map p = q := by
    change e.homEquiv _ _ p = q
    change e.homEquiv _ _ (L.map q ≫ e.counit.app F) = q
    exact (congrArg (e.homEquiv b F) (e.homEquiv_counit b F q).symm).trans (Equiv.apply_symm_apply _ _)
  have hh : d.homEquiv _ _ (relativeExtendedFatBarAugmentation (j ≫ i) F) =
      markedFatBarAugmentation (T.obj F) := by
    change d.homEquiv _ _ ((extend (j ≫ i)).map (markedFatBarAugmentation (T.obj F)) ≫ d.counit.app F) = _
    let v := markedFatBarAugmentation (T.obj F)
    exact (congrArg (d.homEquiv _ F) (d.homEquiv_counit _ F v).symm).trans (Equiv.apply_symm_apply _ _)
  apply (d.homEquiv _ _).injective
  rw [d.homEquiv_naturality_right, hh]
  change d.homEquiv _ _ ((d.homEquiv _ _).symm (relativeExtendedFatBarRelabelMate i j F)) ≫ T.map p = _
  rw [Equiv.apply_symm_apply]
  unfold relativeExtendedFatBarRelabelMate
  have hp : Q.inv.app (L.obj b) ≫ T.map p = S.map (R.map p) ≫ Q.inv.app F :=
    (Q.inv.naturality p).symm
  simp only [Category.assoc]
  change markedFatBarMap (Q.hom.app F) ≫ markedFatBarRestrictionComparison j G ≫
    S.map (e.unit.app b) ≫ Q.inv.app (L.obj b) ≫ T.map p = _
  rw [hp, ← Category.assoc (S.map (e.unit.app b)), ← S.map_comp, h,
    ← Category.assoc (markedFatBarRestrictionComparison j G), markedFatBarRestrictionComparison_augmentation,
    ← Category.assoc]
  rw [markedFatBarMap_augmentation]
  have hQ : Q.hom.app F ≫ Q.inv.app F = 𝟙 _ := (Q.app F).hom_inv_id
  rw [Category.assoc, hQ, Category.comp_id]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
