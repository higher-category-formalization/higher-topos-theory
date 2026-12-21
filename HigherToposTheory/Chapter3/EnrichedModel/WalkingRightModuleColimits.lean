module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingRightModules
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w v u j k

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {J : Type j} [Category.{k} J]
  (F : J ⥤ WalkingRightModule E)
  [∀ A : V, PreservesColimitsOfShape J (tensorRight A)]

set_option backward.isDefEq.respectTransparency false

noncomputable section

section

variable (c : ∀ y, Cocone (F ⋙ ev y)) (hc : ∀ y, IsColimit (c y))

/-- Old composition descends from the actual pointwise tensor colimit. -/
def colimitAct (y z : X) : (c y).pt ⊗ E.Hom y z ⟶ (c z).pt :=
  (isColimitOfPreserves (tensorRight (E.Hom y z)) (hc y)).desc
    (Cocone.mk (c z).pt
      { app := fun j => (F.obj j).act y z ≫ (c z).ι.app j
        naturality := fun j k f => by
          simp only [Functor.const_obj_map]
          erw [Category.comp_id]
          change ((F.map f).app y ▷ E.Hom y z) ≫ (F.obj k).act y z ≫ (c z).ι.app k =
            (F.obj j).act y z ≫ (c z).ι.app j
          rw [(F.map f).comm_assoc]
          exact congrArg (fun m => (F.obj j).act y z ≫ m) ((c z).w f) })

@[reassoc] theorem ι_colimitAct (j : J) (y z : X) :
    ((c y).ι.app j ▷ E.Hom y z) ≫ colimitAct F c hc y z =
      (F.obj j).act y z ≫ (c z).ι.app j :=
  (isColimitOfPreserves (tensorRight (E.Hom y z)) (hc y)).fac _ j

def colimitObj : WalkingRightModule E where
  obj y := (c y).pt
  act := colimitAct F c hc
  unit y := by
    apply (isColimitOfPreserves (tensorRight (𝟙_ V)) (hc y)).hom_ext
    intro j
    change ((c y).ι.app j ▷ (𝟙_ V)) ≫ (c y).pt ◁ E.id y ≫ colimitAct F c hc y y =
      ((c y).ι.app j ▷ (𝟙_ V)) ≫ (ρ_ (c y).pt).hom
    erw [← whisker_exchange_assoc, ι_colimitAct, (F.obj j).unit_assoc, rightUnitor_naturality]
    rfl
  assoc y z t := by
    apply (isColimitOfPreserves (tensorRight (E.Hom z t))
      (isColimitOfPreserves (tensorRight (E.Hom y z)) (hc y))).hom_ext
    intro j
    change (((c y).ι.app j ▷ E.Hom y z) ▷ E.Hom z t) ≫
      (α_ (c y).pt (E.Hom y z) (E.Hom z t)).hom ≫ (c y).pt ◁ E.comp y z t ≫
        colimitAct F c hc y t =
      (((c y).ι.app j ▷ E.Hom y z) ▷ E.Hom z t) ≫
        colimitAct F c hc y z ▷ E.Hom z t ≫ colimitAct F c hc z t
    erw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ι_colimitAct,
      (F.obj j).assoc_assoc, ← comp_whiskerRight_assoc, ι_colimitAct, comp_whiskerRight_assoc,
      ι_colimitAct]

/-- This cocone uses the given base colimit legs at every object. -/
def colimitCocone : Cocone F where
  pt := colimitObj F c hc
  ι :=
    { app := fun j => ⟨fun y => (c y).ι.app j, ι_colimitAct F c hc j⟩
      naturality := fun j k f => by
        apply Hom.ext
        funext y
        simp only [Functor.const_obj_map, comp_app, id_app]
        erw [Category.comp_id]
        exact (c y).w f }

end

/-- Evaluation at all objects jointly detects the colimit universal property. -/
def isColimitOfEval (c : Cocone F)
    (hc : ∀ y, IsColimit ((ev y).mapCocone c)) : IsColimit c where
  desc s :=
    { app := fun y => (hc y).desc ((ev y).mapCocone s)
      comm := fun y z => by
        apply (isColimitOfPreserves (tensorRight (E.Hom y z)) (hc y)).hom_ext
        intro j
        change ((c.ι.app j).app y ▷ E.Hom y z) ≫
            ((hc y).desc ((ev y).mapCocone s) ▷ E.Hom y z) ≫ s.pt.act y z =
          ((c.ι.app j).app y ▷ E.Hom y z) ≫ c.pt.act y z ≫
            (hc z).desc ((ev z).mapCocone s)
        have fac (x : X) : (c.ι.app j).app x ≫ (hc x).desc ((ev x).mapCocone s) =
            (s.ι.app j).app x := (hc x).fac _ j
        erw [← comp_whiskerRight_assoc, fac, (c.ι.app j).comm_assoc, fac,
          (s.ι.app j).comm] }
  fac s j := by
    apply Hom.ext
    funext y
    exact (hc y).fac ((ev y).mapCocone s) j
  uniq s m h := by
    apply Hom.ext
    funext y
    exact (hc y).uniq ((ev y).mapCocone s) (m.app y)
      (fun j => congrArg (fun f : F.obj j ⟶ s.pt => f.app y) (h j))

def pointwiseIsColimit (c : ∀ y, Cocone (F ⋙ ev y)) (hc : ∀ y, IsColimit (c y)) :
    IsColimit (colimitCocone F c hc) :=
  isColimitOfEval F _ hc

variable [HasColimitsOfShape J V]

noncomputable instance : HasColimitsOfShape J (WalkingRightModule E) where
  has_colimit F := ⟨⟨_, pointwiseIsColimit F (fun _ => colimit.cocone _)
    (fun _ => colimit.isColimit _)⟩⟩

noncomputable instance (y : X) : PreservesColimitsOfShape J (ev (E := E) y) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone
      (pointwiseIsColimit F (fun _ => colimit.cocone _) (fun _ => colimit.isColimit _))
      (colimit.isColimit (F ⋙ ev y))

noncomputable instance (b : X) : PreservesColimitsOfShape J (free E b) where
  preservesColimit {F} := ⟨fun {c} hc =>
    ⟨isColimitOfEval (F ⋙ free E b) ((free E b).mapCocone c)
      (fun y => isColimitOfPreserves (tensorRight (E.Hom b y)) hc)⟩⟩

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
