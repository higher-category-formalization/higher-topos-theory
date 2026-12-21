module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordEvaluation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedReflexiveCoequalizers

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u o

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {Y : Type o} {E : EnrichedCategory V X} {D : EnrichedCategory V Y}
  {k : X → Y} (F : Over E D k)

set_option backward.isDefEq.respectTransparency false

/-- Restrict the old composition of a right module along specified enriched hom maps. -/
def restrictObj (M : WalkingRightModule D) : WalkingRightModule E where
  obj x := M.obj (k x)
  act y z := M.obj (k y) ◁ F.map y z ≫ M.act (k y) (k z)
  unit y := by rw [← whiskerLeft_comp_assoc, F.id, M.unit]
  assoc y z t := by
    rw [← whiskerLeft_comp_assoc, F.comp, tensorHom_def, whiskerLeft_comp,
      whiskerLeft_comp, Category.assoc, Category.assoc, ← associator_naturality_middle_assoc,
      ← associator_naturality_right_assoc, M.assoc,
      comp_whiskerRight_assoc, whisker_exchange_assoc]

def restrict : WalkingRightModule D ⥤ WalkingRightModule E where
  obj := restrictObj F
  map f :=
    { app x := f.app (k x)
      comm := fun y z => by
        dsimp [restrictObj]
        rw [← whisker_exchange_assoc, f.comm, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original maps on a hom row respect old composition. -/
def oldMap (x : X) : representable E x ⟶ restrictObj F (representable D (k x)) where
  app := F.map x
  comm y z := by
    dsimp [representable, restrictObj]
    rw [← tensorHom_def_assoc, F.comp]

end HigherToposTheory.EnrichedModel.WalkingRightModule
