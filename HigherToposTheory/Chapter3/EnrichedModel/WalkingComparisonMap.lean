module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingStageComparison

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X Y : Type w} {E : EnrichedCategory V X} {D : EnrichedCategory V Y} {k : X → Y}
  (F : Over E D k) {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]

set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

variable {F i h}
  (G : Over (enrichment i h) (enrichment i (h ≫ F.map a b)) k)
  (old : ∀ x y, oldHom i h x y ≫ G.map x y =
    F.map x y ≫ oldHom i (h ≫ F.map a b) (k x) (k y))
  (new : generator i h ≫ G.map a b = generator i (h ≫ F.map a b))

include old new in
/-- Any map preserving the two attachment legs gives the stage comparison on each hom. -/
theorem map_eq_rowComparison (x y : X) : G.map x y = (rowComparison F i h x).app y := by
  let N := (restrict F).obj (row i (h ≫ F.map a b) (k x))
  let d := bareAction (E := D) (rowAction i (h ≫ F.map a b) (k x))
  have hd : N.obj a ◁ i ≫ d = (N.obj a ◁ h) ≫ N.act a b := by
    change N.obj a ◁ i ≫ d =
      (N.obj a ◁ h) ≫ (N.obj a ◁ F.map a b) ≫ (row i (h ≫ F.map a b) (k x)).act (k a) (k b)
    erw [← whiskerLeft_comp_assoc]
    exact bareAction_restrict (rowAction i (h ≫ F.map a b) (k x))
  let m := actionOfBare (M := N) (i := i) (h := h) d hd
  let f := oldMap F x ≫ (restrict F).map (rowOld i (h ≫ F.map a b) (k x))
  let g : row i h x ⟶ N :=
    { app := G.map x
      comm := fun v z => by
        change (G.map x v ▷ E.Hom v z) ≫ (N.obj v ◁ F.map v z) ≫
            (row i (h ≫ F.map a b) (k x)).act (k v) (k z) =
          (row i h x).act v z ≫ G.map x z
        erw [← comp_old_right i (h ≫ F.map a b), ← whiskerLeft_comp_assoc, ← old v z,
          ← comp_old_right i h, Category.assoc, G.comp, tensorHom_def', Category.assoc,
          ← whiskerLeft_comp_assoc, whisker_exchange_assoc]
        rfl }
  have gOld : rowOld i h x ≫ g = f := by
    apply Hom.ext
    funext z
    exact old x z
  have gAct : (rowAction i h x).act ≫ g = (letters i h).full.map g ≫ m.act := by
    apply (actionHom_iff _ _ _).mpr
    change bareAction (rowAction i h x) ≫ G.map x b =
      (G.map x a ▷ T) ≫ bareAction (E := E) m
    have md : bareAction (E := E) m = d := bareAction_ofBare _ _
    erw [← generator_comp, Category.assoc, G.comp, tensorHom_def', Category.assoc,
      ← whiskerLeft_comp_assoc, new, whisker_exchange_assoc, generator_comp, md]
  have compAct : (rowAction i h x).act ≫ rowComparison F i h x =
      (letters i h).full.map (rowComparison F i h x) ≫ m.act := by
    apply (actionHom_iff _ _ _).mpr
    rw [show bareAction (E := E) m = d from bareAction_ofBare _ _]
    exact bare_rowComparison F i h x
  have eq := (lift_unique m f g gOld gAct).trans
    (lift_unique m f (rowComparison F i h x) (rowOld_rowComparison F i h x) compAct).symm
  exact congrArg (fun f' : row i h x ⟶ N => f'.app y) eq

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
