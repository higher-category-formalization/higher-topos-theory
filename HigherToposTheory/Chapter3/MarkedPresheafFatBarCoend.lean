module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
public import HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Limits.Shapes.End
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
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

private def fatMarkedBarWeight : SemiSimplexCategory ⥤ D :=
  SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex ⋙ MarkedSSet.sharp ⋙ markedConstantDiagram B

private def fatMarkedBarDiagram : SemiSimplexCategoryᵒᵖ ⥤ D :=
  SemiSimplexCategory.toSimplexCategory.op ⋙ markedBarSimplicialDiagram F

private def fatMarkedBarWeightAt (X : D) : SemiSimplexCategory ⥤ D where
  obj n := fatMarkedBarWeight.obj n ⨯ X
  map f := Limits.prod.map (fatMarkedBarWeight.map f) (𝟙 X)
  map_id n := by rw [fatMarkedBarWeight.map_id, Limits.prod.map_id_id]
  map_comp f g := by rw [fatMarkedBarWeight.map_comp, Limits.prod.map_comp_id]

/-- The bifunctor for fat realization pairs the original horizontal bar
with the sharply marked standard simplex on injective simplex operators. -/
def markedFatBarBifunctor : SemiSimplexCategoryᵒᵖ ⥤ SemiSimplexCategory ⥤ D where
  obj n := fatMarkedBarWeightAt ((fatMarkedBarDiagram F).obj n)
  map h := {
    app _ := Limits.prod.map (𝟙 _) ((fatMarkedBarDiagram F).map h)
    naturality _ _ k := (Limits.prod.map_swap ((fatMarkedBarDiagram F).map h) (fatMarkedBarWeight.map k)).symm }
  map_id n := by
    apply NatTrans.ext
    funext j
    change Limits.prod.map (𝟙 _) ((fatMarkedBarDiagram F).map (𝟙 n)) = 𝟙 _
    rw [(fatMarkedBarDiagram F).map_id, Limits.prod.map_id_id]
  map_comp f g := by
    apply NatTrans.ext
    funext j
    change Limits.prod.map (𝟙 _) ((fatMarkedBarDiagram F).map (f ≫ g)) =
      Limits.prod.map (𝟙 _) ((fatMarkedBarDiagram F).map f) ≫
        Limits.prod.map (𝟙 _) ((fatMarkedBarDiagram F).map g)
    rw [(fatMarkedBarDiagram F).map_comp, Limits.prod.map_id_comp]

/-- Fat realization of the original augmented marked simplicial bar. -/
def markedFatBar : D := coend (markedFatBarBifunctor F)

private def markedFatBarAugmentationCell (q : SemiSimplexCategory) :
    ((markedFatBarBifunctor F).obj (op q)).obj q ⟶ F :=
  Limits.prod.snd ≫ (markedBarSimplicialAugmentation F).app (op (SemiSimplexCategory.toSimplexCategory.obj q))

/-- The original marked augmentation extends along the fat coend. -/
def markedFatBarAugmentation : markedFatBar F ⟶ F :=
  coend.desc (markedFatBarAugmentationCell F) (fun {p q} k ↦ by
    let Z := markedBarSimplicialDiagram F
    let α := markedBarSimplicialAugmentation F
    let j := SemiSimplexCategory.toSimplexCategory.map k
    change Limits.prod.map (𝟙 _) (Z.map j.op) ≫ Limits.prod.snd ≫ α.app (op _) =
      Limits.prod.map (fatMarkedBarWeight.map k) (𝟙 _) ≫ Limits.prod.snd ≫ α.app (op _)
    rw [Limits.prod.map_snd_assoc, Limits.prod.map_snd_assoc, Category.id_comp]
    let h := α.naturality j.op
    change Z.map j.op ≫ α.app (op _) = α.app (op _) ≫ 𝟙 F at h
    exact congrArg (Limits.prod.snd ≫ ·) (h.trans (Category.comp_id (α.app (op _)))))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
