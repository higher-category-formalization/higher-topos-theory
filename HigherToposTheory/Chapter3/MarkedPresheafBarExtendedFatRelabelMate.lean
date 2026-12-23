module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionMates
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

private def relativeExtendedFatRestrictionComparison :
    markedFatBar ((restrict (j ≫ i)).obj F) ⟶ (restrict j).obj (markedFatBar ((restrict i).obj F)) :=
  markedFatBarMap ((markedRestrictionCompositionIso i j).hom.app F) ≫
    markedFatBarRestrictionComparison j ((restrict i).obj F)

private theorem relativeExtendedFatBarRelabel_homEquiv {G : MarkedSimplicialPresheafDiagram D}
    (t : relativeExtendedFatBar i F ⟶ G) :
    (extendAdjunction (j ≫ i)).homEquiv _ _ (relativeExtendedFatBarRelabel i j F ≫ t) =
      relativeExtendedFatRestrictionComparison i j F ≫
        (restrict j).map ((extendAdjunction i).homEquiv _ _ t) ≫
        (markedRestrictionCompositionIso i j).inv.app G := by
  let e := extendAdjunction i
  let d := extendAdjunction (j ≫ i)
  let R := restrict i
  let S := restrict j
  let T := restrict (j ≫ i)
  let Q := markedRestrictionCompositionIso i j
  let U := markedFatBar ((restrict i).obj F)
  let β := relativeExtendedFatRestrictionComparison i j F
  let z := relativeExtendedFatBarRelabelMate i j F
  have hz : z = β ≫ S.map (e.unit.app U) ≫ Q.inv.app (relativeExtendedFatBar i F) :=
    (Category.assoc _ _ _).symm
  change d.homEquiv _ _ ((d.homEquiv _ _).symm z ≫ t) = _
  rw [d.homEquiv_naturality_right, Equiv.apply_symm_apply, hz]
  have h := (Q.inv.naturality t).symm
  change Q.inv.app (relativeExtendedFatBar i F) ≫ T.map t = S.map (R.map t) ≫ Q.inv.app G at h
  rw [Category.assoc β, Category.assoc (S.map (e.unit.app U)), h, ← Category.assoc (S.map (e.unit.app U)),
    ← S.map_comp]
  rfl

private theorem relativeExtendedFatBarRelabel_scalarHomEquiv (W : MarkedSSet.{u})
    {G : MarkedSimplicialPresheafDiagram D} (t : markedScalarDiagram W (relativeExtendedFatBar i F) ⟶ G) :
    (extendAdjunction (j ≫ i)).homEquiv _ G
        ((markedScalarExtend (j ≫ i) W).app (markedFatBar ((restrict (j ≫ i)).obj F)) ≫
          markedScalarMap W (relativeExtendedFatBarRelabel i j F) ≫ t) =
    markedScalarMap W (relativeExtendedFatRestrictionComparison i j F) ≫
      (markedScalarRestrictIso j W (markedFatBar ((restrict i).obj F))).hom ≫
      (restrict j).map ((extendAdjunction i).homEquiv _ G
        ((markedScalarExtend i W).app (markedFatBar ((restrict i).obj F)) ≫ t)) ≫
      (markedRestrictionCompositionIso i j).inv.app G := by
  let a := extendAdjunction i
  let e := extendAdjunction (j ≫ i)
  let S := restrict j
  let R := restrict i
  let Q := markedRestrictionCompositionIso i j
  let U := markedFatBar ((restrict i).obj F)
  let P := markedFatBar ((restrict (j ≫ i)).obj F)
  let Y := relativeExtendedFatBar i F
  let β := relativeExtendedFatRestrictionComparison i j F
  let r := relativeExtendedFatBarRelabel i j F
  let k := (markedScalarExtend i W).app U
  let k' := (markedScalarExtend (j ≫ i) W).app P
  let T := restrict (j ≫ i)
  let η := a.unit.app U
  let J := markedScalarDiagram W Y
  let m := markedScalarMap W r
  let u := (markedScalarRestrictIso j W U).hom
  let v := (markedScalarRestrictIso i W Y).hom
  let w := (markedScalarRestrictIso j W (R.obj Y)).hom
  let h := (markedScalarRestrictIso (j ≫ i) W Y).hom
  let z := Q.inv.app J
  let b := Q.inv.app Y
  let σ {C : SmallSimplicialCategory.{u}} {X Y : MarkedSimplicialPresheafDiagram C} (f : X ⟶ Y) :=
    markedScalarMap W f
  have h₀ : a.homEquiv _ G (k ≫ t) =
      (σ η ≫ v) ≫ R.map t :=
    (a.homEquiv_naturality_right k t).trans (congrArg (· ≫ R.map t)
      (Equiv.apply_symm_apply (a.homEquiv _ J) _))
  have h₁ : e.homEquiv P Y r = β ≫ S.map η ≫ b :=
    (Equiv.apply_symm_apply (e.homEquiv P Y) _).trans (Category.assoc _ _ _).symm
  have h₂ : e.homEquiv _ J (k' ≫ m) = σ (e.homEquiv P Y r) ≫ h :=
    markedScalarExtend_homEquiv (j ≫ i) W r
  have h₃ : u ≫ S.map (σ η) = σ (S.map η) ≫ w :=
    (markedScalarRestrictIso_hom_natural j W U η).symm
  have h₄ : w ≫ S.map v ≫ z = σ b ≫ h :=
    markedScalarRestrictIso_composition_inv i j W Y
  have h₅ : z ≫ T.map t = S.map (R.map t) ≫ Q.inv.app G := (Q.inv.naturality t).symm
  have hProduct : σ (β ≫ S.map η ≫ b) = σ β ≫ σ (S.map η) ≫ σ b := by
    exact (markedScalarMap_comp W β _).trans (congrArg (σ β ≫ ·) (markedScalarMap_comp W (S.map η) b))
  have hMiddle : σ (β ≫ S.map η ≫ b) ≫ h =
      σ β ≫ u ≫ S.map ((σ η) ≫ v) ≫ z := by
    rw [hProduct, Category.assoc, Category.assoc, ← h₄, ← Category.assoc (σ (S.map η)),
      ← h₃, S.map_comp]
    simp only [Category.assoc]
  have hTail : (σ β ≫ u ≫ S.map ((σ η) ≫ v) ≫ z) ≫ T.map t =
      σ β ≫ u ≫ S.map ((σ η ≫ v) ≫ R.map t) ≫ Q.inv.app G := by
    simp only [Category.assoc]
    rw [h₅, ← Category.assoc (S.map (σ η ≫ v)), ← S.map_comp, Category.assoc (σ η)]
  change e.homEquiv _ G (k' ≫ m ≫ t) =
    σ β ≫ u ≫ S.map (a.homEquiv _ G (k ≫ t)) ≫ Q.inv.app G
  calc
    e.homEquiv _ G (k' ≫ m ≫ t) = e.homEquiv _ J (k' ≫ m) ≫ T.map t :=
      (congrArg (e.homEquiv _ G) (Category.assoc k' m t).symm).trans
        (e.homEquiv_naturality_right (k' ≫ m) t)
    _ = (σ (β ≫ S.map η ≫ b) ≫ h) ≫ T.map t :=
      congrArg (· ≫ T.map t) (h₂.trans (congrArg (fun p ↦ σ p ≫ h) h₁))
    _ = σ β ≫ u ≫ S.map (a.homEquiv _ G (k ≫ t)) ≫ Q.inv.app G :=
      (congrArg (· ≫ T.map t) hMiddle).trans
        (hTail.trans (congrArg (fun p ↦ σ β ≫ u ≫ S.map p ≫ Q.inv.app G) h₀.symm))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
