module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFunctorial
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarFunctorial
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape (Discrete WalkingPair) D := hasLimitsOfShape_of_markedValues

local instance : HasColimitsOfSize.{0, 0} D := ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private def markedFatBarCellMap (q : SemiSimplexCategoryᵒᵖ) :
    (markedFatBarBifunctor F).obj q ⟶ (markedFatBarBifunctor G).obj q where
  app _ := Limits.prod.map (𝟙 _) ((markedBarSimplicialTransport f).app
    (op (SemiSimplexCategory.toSimplexCategory.obj q.unop)))
  naturality p r k := by
    change Limits.prod.map (fatMarkedBarWeight.map k) (𝟙 _) ≫ Limits.prod.map (𝟙 _) _ =
      Limits.prod.map (𝟙 _) _ ≫ Limits.prod.map (fatMarkedBarWeight.map k) (𝟙 _)
    exact (Limits.prod.map_swap ((markedBarSimplicialTransport f).app (op ⦋q.unop.len⦌))
      ((fatMarkedBarWeight (B := B)).map k)).symm

private def markedFatBarBifunctorMap : markedFatBarBifunctor F ⟶ markedFatBarBifunctor G where
  app := markedFatBarCellMap f
  naturality q r k := by
    apply NatTrans.ext
    funext p
    let j := (SemiSimplexCategory.toSimplexCategory.map k.unop).op
    let α := markedBarSimplicialTransport f
    change Limits.prod.map (𝟙 _) ((markedBarSimplicialDiagram F).map j) ≫
        Limits.prod.map (𝟙 _) (α.app (op ⦋r.unop.len⦌)) =
      Limits.prod.map (𝟙 _) (α.app (op ⦋q.unop.len⦌)) ≫
        Limits.prod.map (𝟙 _) ((markedBarSimplicialDiagram G).map j)
    rw [← Limits.prod.map_id_comp, ← Limits.prod.map_id_comp]
    exact congrArg (Limits.prod.map (𝟙 ((fatMarkedBarWeight (B := B)).obj p))) (α.naturality j)

/-- The map of actual marked fat bars induced by an original
marked diagram map. -/
def markedFatBarMap : markedFatBar F ⟶ markedFatBar G :=
  coend.map (markedFatBarBifunctorMap f)

/-- The naturality square for the original marked fat augmentation. -/
theorem markedFatBarMap_augmentation :
    markedFatBarMap f ≫ markedFatBarAugmentation G = markedFatBarAugmentation F ≫ f := by
  apply coend.hom_ext (F := markedFatBarBifunctor F)
  intro q
  let r := op ⦋q.len⦌
  let m := (markedBarSimplicialTransport f).app r
  change coend.ι (markedFatBarBifunctor F) q ≫ coend.map (markedFatBarBifunctorMap f) ≫
      coend.desc (markedFatBarAugmentationCell G) _ =
    coend.ι (markedFatBarBifunctor F) q ≫ coend.desc (markedFatBarAugmentationCell F) _ ≫ f
  rw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
  change Limits.prod.map (𝟙 _) m ≫ Limits.prod.snd ≫ (markedBarSimplicialAugmentation G).app r =
    (Limits.prod.snd ≫ (markedBarSimplicialAugmentation F).app r) ≫ f
  rw [Limits.prod.map_snd_assoc, Category.assoc]
  exact congrArg (Limits.prod.snd ≫ ·) (markedBarSimplicialTransport_augmentation f r)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
