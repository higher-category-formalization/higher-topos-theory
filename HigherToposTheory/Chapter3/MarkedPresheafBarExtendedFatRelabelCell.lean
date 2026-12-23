module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFunctorial
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend

public section

open CategoryTheory Limits Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

local instance (C : SmallSimplicialCategory.{u}) :
    HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram C) :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private abbrev FA := (restrict (j ≫ i)).obj F
private abbrev FB := (restrict i).obj F
private abbrev Q := markedRestrictionCompositionIso i j

private def relativeExtendedFatCellRelabelMate (p q : SemiSimplexCategory) :
    fatBarCell (FA i j F) p q ⟶ (restrict (j ≫ i)).obj ((extend i).obj (fatBarCell (FB i F) p q)) :=
  (markedFatBarCellMap ((Q i j).hom.app F) (op q)).app p ≫
    fatBarRelabelCell j (FB i F) p q ≫
    (restrict j).map ((extendAdjunction i).unit.app (fatBarCell (FB i F) p q)) ≫
    (Q i j).inv.app ((extend i).obj (fatBarCell (FB i F) p q))

/-- The original relative fat-cell map retains the original sharp
parameter and transposes the original relabeling of the coefficient. -/
def relativeExtendedFatCellRelabel (p q : SemiSimplexCategory) :
    (extend (j ≫ i)).obj (((markedFatBarBifunctor ((restrict (j ≫ i)).obj F)).obj (op q)).obj p) ⟶
      (extend i).obj (((markedFatBarBifunctor ((restrict i).obj F)).obj (op q)).obj p) :=
  ((extendAdjunction (j ≫ i)).homEquiv _ _).symm (relativeExtendedFatCellRelabelMate i j F p q)

/-- The comparison of the actual fat coends restricts to the actual
relabeled sharp cells. -/
private theorem relativeExtendedFatBarRelabel_cell (q : SemiSimplexCategory) :
    (extend (j ≫ i)).map (markedFatBarCellInclusion ((restrict (j ≫ i)).obj F) q) ≫
        relativeExtendedFatBarRelabel i j F =
      relativeExtendedFatCellRelabel i j F q q ≫
        (extend i).map (markedFatBarCellInclusion ((restrict i).obj F) q) := by
  let e := extendAdjunction (j ≫ i)
  let a := extendAdjunction i
  let L := extend i
  let R := restrict i
  let S := restrict j
  let T := restrict (j ≫ i)
  let G := FB i F
  let Q' := Q i j
  let f := Q'.hom.app F
  let c := markedFatBarCellInclusion G q
  let α := (markedFatBarCellMap f (op q)).app q
  let β := fatBarRelabelCell j G q q
  let D' := fatBarCell G q q
  let P := markedFatBar G
  let z := relativeExtendedFatBarRelabelMate i j F
  let z' := relativeExtendedFatCellRelabelMate i j F q q
  let u := markedFatBarCellInclusion (FA i j F) q
  let u' := markedFatBarCellInclusion (S.obj G) q
  have hc : u ≫ markedFatBarMap f = α ≫ u' := coend.ι_map (markedFatBarBifunctorMap f) q
  have hc' : u' ≫ markedFatBarRestrictionComparison j G = β ≫ S.map c :=
    coend.ι_desc _ _ q
  have ha : c ≫ a.unit.app P = a.unit.app D' ≫ R.map (L.map c) := a.unit.naturality c
  have hQ : Q'.inv.app (L.obj D') ≫ T.map (L.map c) = S.map (R.map (L.map c)) ≫ Q'.inv.app (L.obj P) :=
    (Q'.inv.naturality (L.map c)).symm
  apply (e.homEquiv _ _).injective
  change e.homEquiv _ _ ((extend (j ≫ i)).map u ≫ (e.homEquiv _ _).symm z) =
    e.homEquiv _ _ ((e.homEquiv _ _).symm z' ≫ L.map c)
  rw [e.homEquiv_naturality_left, e.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change u ≫ markedFatBarMap f ≫ markedFatBarRestrictionComparison j G ≫ S.map (a.unit.app P) ≫
    Q'.inv.app (L.obj P) =
    (α ≫ β ≫ S.map (a.unit.app D') ≫ Q'.inv.app (L.obj D')) ≫ T.map (L.map c)
  simp only [Category.assoc]
  rw [← Category.assoc u, hc, Category.assoc α, ← Category.assoc u', hc', Category.assoc β,
    ← Category.assoc (S.map c), ← S.map_comp, ha, S.map_comp, Category.assoc, hQ]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
