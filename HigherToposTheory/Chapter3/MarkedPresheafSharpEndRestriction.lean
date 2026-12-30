module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEnd
public import HigherToposTheory.Chapter3.MarkedPresheafBarEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFaces
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F G : MarkedSimplicialPresheafDiagram D)

private theorem markedAction_restrict (F : MarkedSimplicialPresheafDiagram D) (x y : B) :
    ((restrict i).obj F).action x y =
      MarkedSSet.sharp.map (i.map x y) ▷ F.value (i.obj y) ≫ F.action (i.obj x) (i.obj y) := by
  apply MarkedSSet.hom_ext
  rw [action_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerRight_hom, action_hom]
  exact SimplicialPresheafDiagram.restrict_action i F.diagram x y

private theorem zeroFamily_restrict {K : SSet.{u}}
    (a : K ⟶ markedBarEndDegree F G 0) (x : B) :
    zeroFamily ((restrict i).obj F) ((restrict i).obj G) K (a ≫ markedBarEndRestriction i F G 0) x =
      zeroFamily F G K a (i.obj x) := by
  have h := markedBarEndRestriction_families i F G 0 a (fun _ ↦ x)
  let A := MarkedSSet.sharp.obj K
  change zeroFamily ((restrict i).obj F) ((restrict i).obj G) K
      (a ≫ markedBarEndRestriction i F G 0) x =
    A ◁ 𝟙 (F.value (i.obj x)) ≫ zeroFamily F G K a (i.obj x) ≫ 𝟙 (G.value (i.obj x)) at h
  exact h.trans (by rw [whiskerLeft_id, Category.id_comp, Category.comp_id])

private theorem oneFamily_restrict {K : SSet.{u}}
    (a : K ⟶ markedBarEndDegree F G 1) (b : Fin 2 → B) :
    markedBarEndDegreeFamilies ((restrict i).obj F) ((restrict i).obj G) 1 K
        (a ≫ markedBarEndRestriction i F G 1) b =
      MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.map (i.map (b 0) (b 1)) ▷ F.value (i.obj (b 1))) ≫
        markedBarEndDegreeFamilies F G 1 K a (i.obj ∘ b) := by
  have h := markedBarEndRestriction_families i F G 1 a b
  let A := MarkedSSet.sharp.obj K
  let X := F.value (i.obj (b 1))
  let Z := G.value (i.obj (b 0))
  let t := MarkedSSet.sharp.map (i.map (b 0) (b 1))
  let c : A ⊗ (MarkedSSet.sharp.obj (i.obj (b 0) ⟶[SSet.{u}] i.obj (b 1)) ⊗ X) ⟶ Z :=
    markedBarEndDegreeFamilies F G 1 K a (i.obj ∘ b)
  change _ = A ◁ (t ⊗ₘ 𝟙 X) ≫ c ≫ 𝟙 Z at h
  refine h.trans ?_
  rw [tensorHom_id]
  exact congrArg (A ◁ (t ▷ X) ≫ ·) (Category.comp_id c)

/-- The actual source action coface commutes with restriction. -/
theorem markedBarEndRestriction_sourceFace :
    markedBarEndRestriction i F G 0 ≫ markedSharpEndSourceFace ((restrict i).obj F) ((restrict i).obj G) =
      markedSharpEndSourceFace F G ≫ markedBarEndRestriction i F G 1 := by
  let X := markedBarEndDegree F G 0
  let RF := (restrict i).obj F
  let RG := (restrict i).obj G
  let a := markedBarEndRestriction i F G 0
  let p := markedSharpEndSourceFace F G
  let A := MarkedSSet.sharp.obj X
  apply (markedBarEndDegreeFamilies RF RG 1 X).injective
  funext b
  rw [markedSharpEndSourceFace_families, oneFamily_restrict i F G p]
  have hp := markedSharpEndSourceFace_families F G (𝟙 X) (i.obj ∘ b)
  have hp' : markedBarEndDegreeFamilies F G 1 X p (i.obj ∘ b) = _ :=
    (congrArg (fun r ↦ markedBarEndDegreeFamilies F G 1 X r (i.obj ∘ b)) (Category.id_comp p)).symm.trans hp
  rw [hp', sharpEndActOnSource, sharpEndActOnSource]
  let x := b 0
  let y := b 1
  let w := MarkedSSet.sharp.map (i.map x y) ▷ F.value (i.obj y)
  let z := F.action (i.obj x) (i.obj y)
  let q := zeroFamily F G X (𝟙 X) (i.obj x)
  have h : zeroFamily RF RG X a x = q :=
    (congrArg (fun r ↦ zeroFamily RF RG X r x) (Category.id_comp a)).symm.trans
      (zeroFamily_restrict i F G (𝟙 X) x)
  change A ◁ RF.action x y ≫ zeroFamily RF RG X a x = A ◁ w ≫ A ◁ z ≫ q
  rw [h, markedAction_restrict i F, whiskerLeft_comp, Category.assoc]

private theorem sharpTargetAction_restrict {K : SSet.{u}} (x y : B)
    (q : MarkedSSet.sharp.obj K ⊗ F.value (i.obj y) ⟶ G.value (i.obj y)) :
    sharpEndActOnTarget ((restrict i).obj F) ((restrict i).obj G) x y q =
      MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.map (i.map x y) ▷ F.value (i.obj y)) ≫
        sharpEndActOnTarget F G (i.obj x) (i.obj y) q := by
  let A := MarkedSSet.sharp.obj K
  let H := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)
  let H' := MarkedSSet.sharp.obj (i.obj x ⟶[SSet.{u}] i.obj y)
  let X := F.value (i.obj y)
  let Y := G.value (i.obj y)
  let Z := G.value (i.obj x)
  let j := MarkedSSet.sharp.map (i.map x y)
  let f : H ⊗ Y ⟶ Z := ((restrict i).obj G).action x y
  let g : H' ⊗ Y ⟶ Z := G.action (i.obj x) (i.obj y)
  have h : f = j ▷ Y ≫ g := markedAction_restrict i G x y
  change swapParameter A H X ≫ H ◁ q ≫ f =
    A ◁ (j ▷ X) ≫ swapParameter A H' X ≫ H' ◁ q ≫ g
  refine congrArg (fun p : H ⊗ Y ⟶ Z ↦ swapParameter A H X ≫ H ◁ q ≫ p) h |>.trans ?_
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l, v⟩
  rfl

/-- The actual target action coface commutes with restriction. -/
theorem markedBarEndRestriction_targetFace :
    markedBarEndRestriction i F G 0 ≫ markedSharpEndTargetFace ((restrict i).obj F) ((restrict i).obj G) =
      markedSharpEndTargetFace F G ≫ markedBarEndRestriction i F G 1 := by
  let X := markedBarEndDegree F G 0
  let RF := (restrict i).obj F
  let RG := (restrict i).obj G
  let a := markedBarEndRestriction i F G 0
  let p := markedSharpEndTargetFace F G
  apply (markedBarEndDegreeFamilies RF RG 1 X).injective
  funext b
  let x := b 0
  let y := b 1
  let q := zeroFamily F G X (𝟙 X) (i.obj y)
  let t := MarkedSSet.sharp.obj X ◁ (MarkedSSet.sharp.map (i.map x y) ▷ F.value (i.obj y))
  let c := zeroFamily RF RG X a y
  have h : c = q :=
    (congrArg (fun r ↦ zeroFamily RF RG X r y) (Category.id_comp a)).symm.trans
      (zeroFamily_restrict i F G (𝟙 X) y)
  have hp : markedBarEndDegreeFamilies F G 1 X p (i.obj ∘ b) =
      sharpEndActOnTarget F G (i.obj x) (i.obj y) q :=
    (congrArg (fun r ↦ markedBarEndDegreeFamilies F G 1 X r (i.obj ∘ b)) (Category.id_comp p)).symm.trans
      (markedSharpEndTargetFace_families F G (𝟙 X) (i.obj ∘ b))
  calc
    _ = sharpEndActOnTarget RF RG x y c :=
      markedSharpEndTargetFace_families RF RG a b
    _ = sharpEndActOnTarget RF RG x y q := congrArg (sharpEndActOnTarget RF RG x y) h
    _ = t ≫ sharpEndActOnTarget F G (i.obj x) (i.obj y) q :=
      sharpTargetAction_restrict i F G x y q
    _ = t ≫ markedBarEndDegreeFamilies F G 1 X p (i.obj ∘ b) := congrArg (t ≫ ·) hp.symm
    _ = _ := (oneFamily_restrict i F G p b).symm

/-- The original restriction induces a simplicial map on the sharp end. -/
def markedSharpDiagramEndRestriction :
    markedSharpDiagramEnd F G ⟶ markedSharpDiagramEnd ((restrict i).obj F) ((restrict i).obj G) :=
  equalizer.lift (equalizer.ι _ _ ≫ markedBarEndRestriction i F G 0) (by
    rw [Category.assoc, Category.assoc, markedBarEndRestriction_sourceFace,
      markedBarEndRestriction_targetFace, ← Category.assoc, ← Category.assoc, equalizer.condition])

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
