module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel

universe w v u j k

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X : Type w} (E : EnrichedCategory V X)

/-- A family of hom objects with postcomposition by the old enriched homs. -/
structure WalkingRightModule where
  obj : X → V
  act (y z : X) : obj y ⊗ E.Hom y z ⟶ obj z
  unit (y : X) : (obj y ◁ E.id y) ≫ act y y = (ρ_ (obj y)).hom
  assoc (y z t : X) :
    (α_ (obj y) (E.Hom y z) (E.Hom z t)).hom ≫ obj y ◁ E.comp y z t ≫ act y t =
      act y z ▷ E.Hom z t ≫ act z t

namespace WalkingRightModule

variable {E}

set_option backward.isDefEq.respectTransparency false

@[ext] structure Hom (M N : WalkingRightModule E) where
  app (y : X) : M.obj y ⟶ N.obj y
  comm (y z : X) : (app y ▷ E.Hom y z) ≫ N.act y z = M.act y z ≫ app z

attribute [reassoc] Hom.comm WalkingRightModule.unit WalkingRightModule.assoc

instance : Category (WalkingRightModule E) where
  Hom := Hom
  id M := ⟨fun _ => 𝟙 _, fun _ _ => by simp⟩
  comp f g := ⟨fun y => f.app y ≫ g.app y, fun y z => by
    rw [comp_whiskerRight, Category.assoc, g.comm, f.comm_assoc]⟩

@[simp] theorem id_app (M : WalkingRightModule E) (y : X) : (𝟙 M : Hom M M).app y = 𝟙 _ :=
  rfl

@[simp] theorem comp_app {M N P : WalkingRightModule E}
    (f : M ⟶ N) (g : N ⟶ P) (y : X) : Hom.app (f ≫ g) y = Hom.app f y ≫ Hom.app g y :=
  rfl

def ev (y : X) : WalkingRightModule E ⥤ V where
  obj M := M.obj y
  map f := f.app y

variable (E)

attribute [reassoc] EnrichedCategory.assoc

/-- The old hom row, starting from the object `x`. -/
def representable (x : X) : WalkingRightModule E where
  obj := E.Hom x
  act := E.comp x
  unit y := by
    have h := E.comp_id x y
    rw [Iso.inv_comp_eq] at h
    simpa using h
  assoc y z t := by
    rw [← E.assoc, Iso.hom_inv_id_assoc]

/-- A freely specified object of arrows ending at `b`, with an arbitrary old suffix. -/
def freeObj (b : X) (K : V) : WalkingRightModule E where
  obj y := K ⊗ E.Hom b y
  act y z := (α_ K (E.Hom b y) (E.Hom y z)).hom ≫ K ◁ E.comp b y z
  unit y := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
      show (E.Hom b y ◁ E.id y) ≫ E.comp b y y = _ from (representable E b).unit y,
      rightUnitor_tensor_hom]
    rfl
  assoc y z t := by
    rw [associator_naturality_right_assoc, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← pentagon_assoc]
    congr 1
    rw [← whiskerLeft_comp]
    exact congrArg (fun m => (α_ _ _ _).hom ≫ K ◁ m) ((representable E b).assoc y z t)

/-- Tensor by the representable row at `b`. -/
def free (b : X) : V ⥤ WalkingRightModule E where
  obj := freeObj E b
  map f := ⟨fun y => f ▷ E.Hom b y, fun y z => by
    dsimp [freeObj]
    rw [associator_naturality_left_assoc, Category.assoc, ← whisker_exchange]⟩
  map_id _ := by apply Hom.ext; funext y; simp [freeObj]
  map_comp _ _ := by apply Hom.ext; funext y; simp [comp_whiskerRight]

variable {E}

/-- Extend a specified map into the value at `b` by the module action. -/
def extend {M : WalkingRightModule E} {K : V} {b : X} (f : K ⟶ M.obj b) :
    freeObj E b K ⟶ M where
  app y := (f ▷ E.Hom b y) ≫ M.act b y
  comm y z := by
    dsimp [freeObj]
    rw [comp_whiskerRight, Category.assoc, ← M.assoc,
      associator_naturality_left_assoc, Category.assoc, ← whisker_exchange_assoc]

end WalkingRightModule
end HigherToposTheory.EnrichedModel
