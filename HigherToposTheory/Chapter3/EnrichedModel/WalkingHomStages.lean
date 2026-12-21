module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordStages
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingRightModuleColimits
public import HigherToposTheory.Chapter3.EnrichedModel.TensorWordBoundary

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u j k

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)

set_option backward.isDefEq.respectTransparency false

/-- Append a letter from `a` to `b`, followed by an old hom out of `b`. -/
def letter (E : EnrichedCategory V X) (a b : X) (K : V) :
    WalkingRightModule E ⥤ WalkingRightModule E :=
  ev a ⋙ tensorRight K ⋙ free E b

/-- The restricted slot is evaluated by the attaching map and old composition. -/
def letters : Letters (C := WalkingRightModule E) where
  restricted := letter E a b S
  full := letter E a b T
  inclusion :=
    { app := fun M => (free E b).map (M.obj a ◁ i)
      naturality := fun M N f => by
        change (free E b).map (f.app a ▷ S) ≫ (free E b).map (N.obj a ◁ i) =
          (free E b).map (M.obj a ◁ i) ≫ (free E b).map (f.app a ▷ T)
        rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange] }
  interpret :=
    { app := fun M => extend ((M.obj a ◁ h) ≫ M.act a b)
      naturality := fun M N f => by
        apply Hom.ext
        funext y
        simp only [comp_app, Functor.id_map]
        dsimp [letter, ev, free, extend, tensorRight]
        simp only [Category.assoc]
        change ((f.app a ▷ S) ▷ E.Hom b y) ≫
            (((N.obj a ◁ h) ≫ N.act a b) ▷ E.Hom b y) ≫ N.act b y =
          (((M.obj a ◁ h) ≫ M.act a b) ▷ E.Hom b y) ≫ M.act b y ≫ f.app y
        rw [← f.comm, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
          ← Category.assoc (f.app a ▷ S), ← whisker_exchange, Category.assoc,
          f.comm, Category.assoc] }

noncomputable instance {J : Type j} [Category.{k} J] [HasColimitsOfShape J V]
    [∀ K : V, PreservesColimitsOfShape J (tensorRight K)] (K : V) :
    PreservesColimitsOfShape J (letter E a b K) :=
  inferInstanceAs (PreservesColimitsOfShape J (ev a ⋙ tensorRight K ⋙ free E b))

noncomputable instance {J : Type j} [Category.{k} J] [HasColimitsOfShape J V]
    [∀ K : V, PreservesColimitsOfShape J (tensorRight K)] :
    PreservesColimitsOfShape J (letters i h).full :=
  inferInstanceAs (PreservesColimitsOfShape J (letter E a b T))

noncomputable instance {J : Type j} [Category.{k} J] [HasColimitsOfShape J V]
    [∀ K : V, PreservesColimitsOfShape J (tensorRight K)] :
    PreservesColimitsOfShape J (letters i h).restricted :=
  inferInstanceAs (PreservesColimitsOfShape J (letter E a b S))

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

noncomputable def homStage (x : X) (n : ℕ) : Stage (letters i h) :=
  stages _ (representable E x) n

/-- The evaluated successor square is a pushout with the actual stage and word legs. -/
theorem homStage_square (x y : X) (n : ℕ) :
    let s := homStage i h x (n + 1)
    IsPushout ((ev y).map s.boundary) ((ev y).map s.reduce)
      ((ev y).map s.word) ((ev y).map s.old) := by
  exact (ev y).map_isPushout (homStage i h x (n + 1)).square

@[simp] theorem zero_homStage (x : X) :
    (homStage i h x 0).P = representable E x := rfl

@[simp] theorem next_homStage_Q (x : X) (n : ℕ) :
    (homStage i h x (n + 1)).Q = (homStage i h x n).P := rfl

end HigherToposTheory.EnrichedModel.WalkingRightModule
