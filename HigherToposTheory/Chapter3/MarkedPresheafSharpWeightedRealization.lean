module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarRelativeLifting
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafScalarParametrizedAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {D : SmallSimplicialCategory.{u}}
local notation "C" => MarkedSimplicialPresheafDiagram D

/-- Original marked scalar cells for a diagram on the injective
simplex operators. -/
abbrev sharpFatScalarCell (Z : SemiSimplexCategoryᵒᵖ ⥤ C) (p q : SemiSimplexCategory) :=
  (markedScalarFunctor (sharp.obj (Δ[p.len] : SSet.{u}))).obj (Z.obj (op q))

abbrev sharpFatHorizontal (Z : SemiSimplexCategoryᵒᵖ ⥤ C) {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) : sharpFatScalarCell Z r q ⟶ sharpFatScalarCell Z r p :=
  (markedScalarFunctor (sharp.obj (Δ[r.len] : SSet.{u}))).map (Z.map k.op)

abbrev sharpFatWeightMap (Z : SemiSimplexCategoryᵒᵖ ⥤ C) {p q : SemiSimplexCategory}
    (k : p ⟶ q) (r : SemiSimplexCategory) : sharpFatScalarCell Z p r ⟶ sharpFatScalarCell Z q r :=
  markedScalarFunctorMapParameter (sharp.map (stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map k))) (Z.obj (op r))

abbrev sharpFatRelabel {Z W : SemiSimplexCategoryᵒᵖ ⥤ C} (j : Z ⟶ W)
    (p q : SemiSimplexCategory) : sharpFatScalarCell Z p q ⟶ sharpFatScalarCell W p q :=
  (markedScalarFunctor (sharp.obj (Δ[p.len] : SSet.{u}))).map (j.app (op q))

theorem sharpFatHorizontal_comp (Z : SemiSimplexCategoryᵒᵖ ⥤ C)
    {p q r : SemiSimplexCategory} (k : p ⟶ q) (l : q ⟶ r) (s : SemiSimplexCategory) :
    sharpFatHorizontal Z (k ≫ l) s = sharpFatHorizontal Z l s ≫ sharpFatHorizontal Z k s := by
  let S : C ⥤ C := markedScalarFunctor (sharp.obj (Δ[s.len] : SSet.{u}))
  change S.map (Z.map (k ≫ l).op) = _
  rw [op_comp, Z.map_comp, S.map_comp]

theorem sharpFatWeightMap_comm (Z : SemiSimplexCategoryᵒᵖ ⥤ C)
    {p q r s : SemiSimplexCategory} (k : p ⟶ q) (l : r ⟶ s) :
    sharpFatHorizontal Z l p ≫ sharpFatWeightMap Z k r =
      sharpFatWeightMap Z k s ≫ sharpFatHorizontal Z l q :=
  markedScalarMap_comm _ (cellWeightMap k) _

theorem sharpFatHorizontal_id (Z : SemiSimplexCategoryᵒᵖ ⥤ C) (q r : SemiSimplexCategory) :
    sharpFatHorizontal Z (𝟙 q) r = 𝟙 _ := by
  let S : C ⥤ C := markedScalarFunctor (sharp.obj (Δ[r.len] : SSet.{u}))
  change S.map (Z.map (𝟙 q).op) = _
  rw [op_id, Z.map_id, S.map_id]

theorem sharpFatWeightMap_id (Z : SemiSimplexCategoryᵒᵖ ⥤ C) (q r : SemiSimplexCategory) :
    sharpFatWeightMap Z (𝟙 q) r = 𝟙 _ := by
  let T := SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex.{u}
  change markedScalarDiagramMapParameter _ (sharp.map (T.map (𝟙 q))) = _
  rw [T.map_id, sharp.map_id, markedScalarDiagramMapParameter_id]
  rfl

theorem sharpFatHorizontal_relabel {Z W : SemiSimplexCategoryᵒᵖ ⥤ C} (j : Z ⟶ W)
    {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    sharpFatHorizontal Z k r ≫ sharpFatRelabel j r p =
      sharpFatRelabel j r q ≫ sharpFatHorizontal W k r := by
  let S : C ⥤ C := markedScalarFunctor (sharp.obj (Δ[r.len] : SSet.{u}))
  change S.map (Z.map k.op) ≫ S.map (j.app (op p)) = S.map (j.app (op q)) ≫ S.map (W.map k.op)
  rw [← S.map_comp, ← S.map_comp, j.naturality]

theorem sharpFatWeightMap_comp (Z : SemiSimplexCategoryᵒᵖ ⥤ C)
    {p q r : SemiSimplexCategory} (k : p ⟶ q) (l : q ⟶ r) (s : SemiSimplexCategory) :
    sharpFatWeightMap Z (k ≫ l) s = sharpFatWeightMap Z k s ≫ sharpFatWeightMap Z l s := by
  let T := SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex.{u} ⋙ sharp
  change markedScalarDiagramMapParameter (Z.obj (op s)) (T.map (k ≫ l)) = _
  rw [T.map_comp, markedScalarDiagramMapParameter_comp]
  rfl

theorem sharpFatRelabel_weight {Z W : SemiSimplexCategoryᵒᵖ ⥤ C} (j : Z ⟶ W)
    {p q : SemiSimplexCategory} (k : p ⟶ q) (r : SemiSimplexCategory) :
    sharpFatRelabel j p r ≫ sharpFatWeightMap W k r =
      sharpFatWeightMap Z k r ≫ sharpFatRelabel j q r :=
  markedScalarMap_comm _ (cellWeightMap k) _

/-- The fat coend universal property written with the actual sharp
standard simplex charts. -/
structure SharpWeightedRealization (Z : SemiSimplexCategoryᵒᵖ ⥤ C) where
  pt : C
  ι (q : SemiSimplexCategory) : sharpFatScalarCell Z q q ⟶ pt
  wedge {p q : SemiSimplexCategory} (k : p ⟶ q) :
    sharpFatHorizontal Z k p ≫ ι p = sharpFatWeightMap Z k q ≫ ι q
  desc {Y : C} (f : ∀ q, sharpFatScalarCell Z q q ⟶ Y)
    (hf : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
      sharpFatHorizontal Z k p ≫ f p = sharpFatWeightMap Z k q ≫ f q) : pt ⟶ Y
  fac {Y : C} (f : ∀ q, sharpFatScalarCell Z q q ⟶ Y) (hf) (q : SemiSimplexCategory) :
    ι q ≫ desc f hf = f q
  hom_ext {Y : C} {f g : pt ⟶ Y} (h : ∀ q, ι q ≫ f = ι q ≫ g) : f = g

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
