module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingHomStages

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u j k

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}

set_option backward.isDefEq.respectTransparency false

def tensorObj (K : V) (M : WalkingRightModule E) : WalkingRightModule E where
  obj y := K ⊗ M.obj y
  act y z := (α_ K (M.obj y) (E.Hom y z)).hom ≫ K ◁ M.act y z
  unit y := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, M.unit, rightUnitor_tensor_hom]
  assoc y z t := by
    rw [associator_naturality_right_assoc, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← pentagon_assoc]
    congr 1
    rw [← whiskerLeft_comp, M.assoc]

def tensorModule (K : V) : WalkingRightModule E ⥤ WalkingRightModule E where
  obj := tensorObj K
  map f := ⟨fun y => K ◁ f.app y, fun y z => by
    dsimp [tensorObj]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, f.comm,
      Category.assoc, ← whiskerLeft_comp]⟩
  map_id _ := by apply Hom.ext; funext y; simp [tensorObj]
  map_comp _ _ := by apply Hom.ext; funext y; simp [whiskerLeft_comp]

noncomputable instance {J : Type j} [Category.{k} J] [HasColimitsOfShape J V]
    [∀ B : V, PreservesColimitsOfShape J (tensorRight B)] (K : V)
    [PreservesColimitsOfShape J (tensorLeft K)] :
    PreservesColimitsOfShape J (tensorModule (E := E) K) where
  preservesColimit {F} := ⟨fun {c} hc =>
    ⟨isColimitOfEval (F ⋙ tensorModule K) ((tensorModule K).mapCocone c) (fun y =>
      isColimitOfPreserves (tensorLeft K) (isColimitOfPreserves (ev y) hc))⟩⟩

/-- Parameterized composition with the old hom row is determined by its unit. -/
def freeIn (b : X) (K : V) : K ⟶ (freeObj E b K).obj b :=
  (ρ_ K).inv ≫ K ◁ E.id b

@[reassoc (attr := simp)] theorem freeIn_extend {M : WalkingRightModule E}
    {K : V} {b : X} (f : K ⟶ M.obj b) : freeIn b K ≫ (extend f).app b = f := by
  dsimp [freeIn, extend]
  erw [Category.assoc, whisker_exchange_assoc, M.unit, rightUnitor_naturality, Iso.inv_hom_id_assoc]

theorem extend_freeIn {M : WalkingRightModule E} {K : V} {b : X}
    (f : freeObj E b K ⟶ M) : extend (freeIn b K ≫ f.app b) = f := by
  apply Hom.ext
  funext y
  have h : (freeIn (E := E) b K ▷ E.Hom b y) ≫ (freeObj E b K).act b y = 𝟙 _ := by
    dsimp [freeIn, freeObj]
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
      (show (E.id b ▷ E.Hom b y) ≫ E.comp b b y = (λ_ _).hom from by
        have hh := E.id_comp b y
        rw [Iso.inv_comp_eq] at hh
        simpa using hh),
      triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  change ((freeIn b K ≫ f.app b) ▷ E.Hom b y) ≫ M.act b y = f.app y
  rw [comp_whiskerRight_assoc, f.comm, ← Category.assoc, h, Category.id_comp]

/-- Reassociate a free row with a parameter on its left. -/
def tensorFree (K L : V) (b : X) :
    tensorObj K (freeObj E b L) ⟶ freeObj E b (K ⊗ L) where
  app y := (α_ K L (E.Hom b y)).inv
  comm y z := by
    dsimp [tensorObj, freeObj]
    rw [Category.assoc, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right,
      ← pentagon_inv_hom_hom_hom_hom_assoc, Iso.hom_inv_id_assoc]

end HigherToposTheory.EnrichedModel.WalkingRightModule
