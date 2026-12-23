module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
public import HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape (Discrete WalkingPair) D := hasLimitsOfShape_of_markedValues

local instance : HasColimitsOfSize.{0, 0} D := ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private def fatBarScalarCellIso (p q : SemiSimplexCategory) :
    fatBarCell F p q ≅ markedScalarDiagram (cellWeight p) (fatBarDegree F q) :=
  (prodIsProd (fatWeightCell p) (fatBarDegree F q)).conePointUniqueUpToIso
    (markedScalarDiagramBinaryFanIsLimit (fatBarDegree F q) (cellWeight p))

private theorem fatBarScalarCellIso_hom (p q : SemiSimplexCategory) :
    (fatBarScalarCellIso F p q).hom =
      markedScalarDiagramLift (fatBarDegree F q) (cellWeight p) (fatBarCellFst F p q) (fatBarCellSnd F p q) :=
  rfl

private theorem fatBarScalarCellIso_hom_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    ((markedFatBarBifunctor F).map k.op).app r ≫ (fatBarScalarCellIso F r p).hom =
      (fatBarScalarCellIso F r q).hom ≫
        markedScalarMap (cellWeight r) ((markedBarSimplicialDiagram F).map
          (SemiSimplexCategory.toSimplexCategory.map k).op) := by
  let T := markedFatBarBifunctor F
  let j := SemiSimplexCategory.toSimplexCategory.map k
  let a := (T.map k.op).app r
  let m := markedBarHorizontalDiagramMap F j.op
  let e := fatBarScalarCellIso F r p
  let g := fatBarScalarCellIso F r q
  change a ≫ e.hom = g.hom ≫ markedScalarMap (cellWeight r) m
  apply marked_component_ext
  intro x
  let E := evaluate x
  let P := cellWeight r
  have h₁ : a ≫ fatBarCellFst F r p = fatBarCellFst F r q := by
    change Limits.prod.map (𝟙 _) _ ≫ Limits.prod.fst = Limits.prod.fst
    rw [Limits.prod.map_fst, Category.comp_id]
  have h₂ : a ≫ fatBarCellSnd F r p = fatBarCellSnd F r q ≫ m :=
    Limits.prod.map_snd _ _
  change E.map (a ≫ e.hom) = E.map (g.hom ≫ markedScalarMap P m)
  rw [E.map_comp, E.map_comp]
  change E.map a ≫ component (fatBarScalarCellIso F r p).hom x =
    component (fatBarScalarCellIso F r q).hom x ≫ component (markedScalarMap P m) x
  rw [fatBarScalarCellIso_hom, fatBarScalarCellIso_hom, markedScalarDiagramLift_component,
    markedScalarDiagramLift_component, markedScalarMap_component, comp_lift]
  change lift (E.map a ≫ E.map (fatBarCellFst F r p)) (E.map a ≫ E.map (fatBarCellSnd F r p)) =
    lift (E.map (fatBarCellFst F r q)) (E.map (fatBarCellSnd F r q)) ≫ P ◁ E.map m
  rw [← E.map_comp, ← E.map_comp, h₁, h₂, E.map_comp]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  rfl

private theorem fatBarScalarCellIso_hom_weight {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    ((markedFatBarBifunctor F).obj (op r)).map k ≫ (fatBarScalarCellIso F q r).hom =
      (fatBarScalarCellIso F p r).hom ≫ markedScalarDiagramMapParameter (fatBarDegree F r) (cellWeightMap k) := by
  let T := markedFatBarBifunctor F
  let a := (T.obj (op r)).map k
  let e := fatBarScalarCellIso F q r
  let g := fatBarScalarCellIso F p r
  let f := cellWeightMap k
  change a ≫ e.hom = g.hom ≫ markedScalarDiagramMapParameter (fatBarDegree F r) f
  apply marked_component_ext
  intro x
  let E := evaluate x
  have h₁ : a ≫ fatBarCellFst F q r = fatBarCellFst F p r ≫ fatMarkedBarWeight.map k :=
    Limits.prod.map_fst _ _
  have h₂ : a ≫ fatBarCellSnd F q r = fatBarCellSnd F p r := by
    change Limits.prod.map _ (𝟙 _) ≫ Limits.prod.snd = Limits.prod.snd
    rw [Limits.prod.map_snd, Category.comp_id]
  have hm : E.map (fatMarkedBarWeight.map k) = f := component_constantMarkedDiagramMap _ x
  change E.map (a ≫ e.hom) = E.map (g.hom ≫ markedScalarDiagramMapParameter (fatBarDegree F r) f)
  rw [E.map_comp, E.map_comp]
  change E.map a ≫ component (fatBarScalarCellIso F q r).hom x =
    component (fatBarScalarCellIso F p r).hom x ≫
      component (markedScalarDiagramMapParameter (fatBarDegree F r) f) x
  rw [fatBarScalarCellIso_hom, fatBarScalarCellIso_hom, markedScalarDiagramLift_component,
    markedScalarDiagramLift_component, markedScalarDiagramMapParameter_component, comp_lift]
  change lift (E.map a ≫ E.map (fatBarCellFst F q r)) (E.map a ≫ E.map (fatBarCellSnd F q r)) =
    lift (E.map (fatBarCellFst F p r)) (E.map (fatBarCellSnd F p r)) ≫ f ▷ (fatBarDegree F r).value x
  rw [← E.map_comp, ← E.map_comp, h₁, h₂, E.map_comp, hm]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  rfl

private theorem markedScalarMap_comp (A : MarkedSSet.{u}) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    markedScalarMap A (f ≫ g) = markedScalarMap A f ≫ markedScalarMap A g := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component (markedScalarMap A (f ≫ g)) x = E.map (markedScalarMap A f ≫ markedScalarMap A g)
  rw [E.map_comp]
  change component (markedScalarMap A (f ≫ g)) x = component (markedScalarMap A f) x ≫
    component (markedScalarMap A g) x
  rw [markedScalarMap_component, markedScalarMap_component, markedScalarMap_component]
  change A ◁ E.map (f ≫ g) = A ◁ E.map f ≫ A ◁ E.map g
  rw [E.map_comp, MonoidalCategory.whiskerLeft_comp]

private theorem markedScalarMap_id (A : MarkedSSet.{u}) (X : D) :
    markedScalarMap A (𝟙 X) = 𝟙 (markedScalarDiagram A X) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component (markedScalarMap A (𝟙 X)) x = E.map (𝟙 (markedScalarDiagram A X))
  rw [markedScalarMap_component, E.map_id]
  change A ◁ E.map (𝟙 X) = 𝟙 (A ⊗ E.obj X)
  rw [E.map_id, MonoidalCategory.whiskerLeft_id]

private theorem markedScalarDiagramMapParameter_comp (X : D) {A A' A'' : MarkedSSet.{u}}
    (f : A ⟶ A') (g : A' ⟶ A'') :
    markedScalarDiagramMapParameter X (f ≫ g) =
      markedScalarDiagramMapParameter X f ≫ markedScalarDiagramMapParameter X g := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component (markedScalarDiagramMapParameter X (f ≫ g)) x =
    E.map (markedScalarDiagramMapParameter X f ≫ markedScalarDiagramMapParameter X g)
  rw [E.map_comp]
  change component (markedScalarDiagramMapParameter X (f ≫ g)) x =
    component (markedScalarDiagramMapParameter X f) x ≫ component (markedScalarDiagramMapParameter X g) x
  rw [markedScalarDiagramMapParameter_component, markedScalarDiagramMapParameter_component,
    markedScalarDiagramMapParameter_component, MonoidalCategory.comp_whiskerRight]

private theorem markedScalarDiagramMapParameter_id (X : D) (A : MarkedSSet.{u}) :
    markedScalarDiagramMapParameter X (𝟙 A) = 𝟙 (markedScalarDiagram A X) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component (markedScalarDiagramMapParameter X (𝟙 A)) x = E.map (𝟙 (markedScalarDiagram A X))
  rw [markedScalarDiagramMapParameter_component, E.map_id]
  exact MonoidalCategory.id_whiskerRight _ _

private abbrev fatBarParameter (q : SemiSimplexCategory) : SSet.{u} := Δ[q.len]

private abbrev fatBarFaceOperator {p q : SemiSimplexCategory} (k : p ⟶ q) :
    fatBarParameter p ⟶ fatBarParameter q := stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map k)

private abbrev fatBarScalarCell (p q : SemiSimplexCategory) : D :=
  markedScalarDiagram (cellWeight p) (fatBarDegree F q)

private abbrev fatBarHorizontal {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    fatBarScalarCell F r q ⟶ fatBarScalarCell F r p :=
  markedScalarMap (cellWeight r) ((markedBarSimplicialDiagram F).map
    (SemiSimplexCategory.toSimplexCategory.map k).op)

private abbrev fatBarWeightMap {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    fatBarScalarCell F p r ⟶ fatBarScalarCell F q r :=
  markedScalarDiagramMapParameter (fatBarDegree F r) (cellWeightMap k)

private theorem fatBarHorizontal_comp {p q r : SemiSimplexCategory} (k : p ⟶ q) (l : q ⟶ r)
    (s : SemiSimplexCategory) :
    fatBarHorizontal F (k ≫ l) s = fatBarHorizontal F l s ≫ fatBarHorizontal F k s := by
  let Z := markedBarSimplicialDiagram F
  let T := SemiSimplexCategory.toSimplexCategory
  change markedScalarMap _ (Z.map (T.map (k ≫ l)).op) = _
  rw [T.map_comp, op_comp, Z.map_comp, markedScalarMap_comp]

private theorem fatBarWeightMap_comm {p q r s : SemiSimplexCategory} (k : p ⟶ q) (l : r ⟶ s) :
    fatBarHorizontal F l p ≫ fatBarWeightMap F k r =
      fatBarWeightMap F k s ≫ fatBarHorizontal F l q :=
  markedScalarMap_comm _ (cellWeightMap k) _

private theorem fatBarHorizontal_id (q r : SemiSimplexCategory) :
    fatBarHorizontal F (𝟙 q) r = 𝟙 (fatBarScalarCell F r q) := by
  let Z := markedBarSimplicialDiagram F
  let T := SemiSimplexCategory.toSimplexCategory
  change markedScalarMap _ (Z.map (T.map (𝟙 q)).op) = _
  rw [T.map_id, op_id, Z.map_id, markedScalarMap_id]
  rfl

private theorem fatBarWeightMap_id (q r : SemiSimplexCategory) :
    fatBarWeightMap F (𝟙 q) r = 𝟙 (fatBarScalarCell F q r) := by
  let T := SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex
  change markedScalarDiagramMapParameter (fatBarDegree F r) (MarkedSSet.sharp.map (T.map (𝟙 q))) = _
  rw [T.map_id, MarkedSSet.sharp.map_id, markedScalarDiagramMapParameter_id]
  rfl

private def fatBarScalarCellInclusion (q : SemiSimplexCategory) :
    fatBarScalarCell F q q ⟶ markedFatBar F :=
  (fatBarScalarCellIso F q q).inv ≫ markedFatBarCellInclusion F q

private theorem fatBarScalarCellInclusion_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    fatBarHorizontal F k p ≫ fatBarScalarCellInclusion F p =
      fatBarWeightMap F k q ≫ fatBarScalarCellInclusion F q := by
  let T := markedFatBarBifunctor F
  let z := (fatBarScalarCellIso F p q).hom
  let a := (T.map k.op).app p
  let b := (T.obj (op q)).map k
  let eₚ := fatBarScalarCellIso F p p
  let eq := fatBarScalarCellIso F q q
  have ha : a ≫ eₚ.hom = z ≫ fatBarHorizontal F k p := fatBarScalarCellIso_hom_horizontal F k p
  have hb : b ≫ eq.hom = z ≫ fatBarWeightMap F k q := fatBarScalarCellIso_hom_weight F k q
  apply (cancel_epi z).1
  change z ≫ fatBarHorizontal F k p ≫ eₚ.inv ≫ markedFatBarCellInclusion F p =
    z ≫ fatBarWeightMap F k q ≫ eq.inv ≫ markedFatBarCellInclusion F q
  rw [← Category.assoc z, ← Category.assoc z, ← ha, ← hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact coend.condition T k

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
