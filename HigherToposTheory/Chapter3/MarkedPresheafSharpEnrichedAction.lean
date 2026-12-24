module

public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import Mathlib.CategoryTheory.Enriched.Opposite

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory MonoidalCategory
  MonoidalClosed Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {B : SmallSimplicialCategory.{u}}

private def sharpAction {K : SSet.{u}} {X Y : MarkedSSet.{u}} (a : MarkedSSet.sharp.obj K ⊗ X ⟶ Y) :
    K ⟶ (show SharpEnrichment from X) ⟶[SSet.{u}] (show SharpEnrichment from Y) :=
  sharpHomEquivMarkedCore _ _ (curryHom ((β_ X (MarkedSSet.sharp.obj K)).hom ≫ a))

private theorem sharpAction_inclusion {K : SSet.{u}} {X Y : MarkedSSet.{u}}
    (a : MarkedSSet.sharp.obj K ⊗ X ⟶ Y) :
    sharpAction a ≫ MarkedSSet.sharpHomInclusion X Y = curry ((β_ X.obj K).hom ≫ a.hom) := by
  let f := curryHom ((β_ X (MarkedSSet.sharp.obj K)).hom ≫ a)
  change (sharpHomEquivMarkedCore _ _ f ≫ (markedCore ((ihom X).obj Y)).ι) ≫ (ihomSubcomplex X Y).ι = _
  change (f.hom ≫ (ihomSubcomplex X Y).ι) = _
  exact curryHom_hom_ι _

private theorem sharpAction_presheafMap (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    sharpAction (F.action x y) ≫ MarkedSSet.sharpHomInclusion (F.value y) (F.value x) =
      F.diagram.presheaf.map (op y) (op x) := by
  rw [sharpAction_inclusion, action_hom]
  change curry ((β_ _ _).hom ≫ (β_ _ _).hom ≫ uncurry _) = _
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

/-- The literal sharp Hom action of the marked diagram. -/
def toSharpEnrichedAction (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (x ⟶[SSet.{u}] y) ⟶ (MarkedSSet.sharpMap (F.value y) (F.value x) : SSet.{u}) :=
  sharpAction (F.action x y)

/-- The original marked presheaf as a functor enriched in the actual sharp
mapping objects of marked simplicial sets. Its value and full Hom action
are those of the given diagram. -/
def toSharpEnrichedFunctor (F : MarkedSimplicialPresheafDiagram B) :
    EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u} where
  obj x := F.value x.unop
  map x y := toSharpEnrichedAction F y.unop x.unop
  map_id x := by
    apply (cancel_mono (MarkedSSet.sharpHomInclusion (F.value x.unop) (F.value x.unop))).1
    rw [Category.assoc, toSharpEnrichedAction, sharpAction_presheafMap, MarkedSSet.sharpEnrichment_id]
    exact F.diagram.presheaf.map_id x
  map_comp x y z := by
    let X := F.value x.unop
    let Y := F.value y.unop
    let Z := F.value z.unop
    let a := sharpAction (F.action y.unop x.unop)
    let b := sharpAction (F.action z.unop y.unop)
    let c := sharpAction (F.action z.unop x.unop)
    let j₁ := MarkedSSet.sharpHomInclusion X Y
    let j₂ := MarkedSSet.sharpHomInclusion Y Z
    let j₃ := MarkedSSet.sharpHomInclusion X Z
    let m := MonoidalClosed.comp X.obj Y.obj Z.obj
    have h₁ : a ≫ j₁ = F.diagram.presheaf.map x y := sharpAction_presheafMap F y.unop x.unop
    have h₂ : b ≫ j₂ = F.diagram.presheaf.map y z := sharpAction_presheafMap F z.unop y.unop
    have h₃ : c ≫ j₃ = F.diagram.presheaf.map x z := sharpAction_presheafMap F z.unop x.unop
    apply (cancel_mono j₃).1
    change (eComp SSet.{u} x y z ≫ c) ≫ j₃ = ((a ⊗ₘ b) ≫
      eComp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
        (show SharpEnrichment from Z)) ≫ j₃
    have h₄ : eComp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
        (show SharpEnrichment from Z) ≫ j₃ = (j₁ ⊗ₘ j₂) ≫ m :=
      MarkedSSet.sharpEnrichment_comp X Y Z
    calc
      (eComp SSet.{u} x y z ≫ c) ≫ j₃ = eComp SSet.{u} x y z ≫ F.diagram.presheaf.map x z :=
        (Category.assoc _ _ _).trans (congrArg (eComp SSet.{u} x y z ≫ ·) h₃)
      _ = (F.diagram.presheaf.map x y ⊗ₘ F.diagram.presheaf.map y z) ≫ m := F.diagram.presheaf.map_comp x y z
      _ = (a ⊗ₘ b) ≫ (j₁ ⊗ₘ j₂) ≫ m := by
        rw [← h₁, ← h₂]
        exact (congrArg (· ≫ m) (tensorHom_comp_tensorHom a b j₁ j₂).symm).trans (Category.assoc _ _ _)
      _ = ((a ⊗ₘ b) ≫ eComp SSet.{u} (show SharpEnrichment from X)
          (show SharpEnrichment from Y) (show SharpEnrichment from Z)) ≫ j₃ :=
        (congrArg ((a ⊗ₘ b) ≫ ·) h₄.symm).trans (Category.assoc _ _ _).symm

/-- The underlying simplicial set action is the original one under the
inclusion of actual sharp Homs. -/
theorem toSharpEnrichedFunctor_map_inclusion (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    toSharpEnrichedAction F x y ≫
      ((MarkedSSet.sharpMap (F.value y) (F.value x)).ι ≫ (ihomSubcomplex (F.value y) (F.value x)).ι) =
        F.diagram.presheaf.map (op y) (op x) :=
  sharpAction_presheafMap F x y


/-- Forget the marked structure of values and include the sharp mapping
spaces into the ordinary closed simplicial Hom objects. -/
def sharpEnrichmentForget : EnrichedFunctor SSet.{u} SharpEnrichment.{u} SSet.{u} where
  obj X := X.obj
  map := MarkedSSet.sharpHomInclusion
  map_id := MarkedSSet.sharpEnrichment_id
  map_comp := MarkedSSet.sharpEnrichment_comp

private abbrev sharpActionOfFunctor (H : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u})
    (x y : B) : MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ H.obj (op y) ⟶ H.obj (op x) :=
  MarkedSSet.sharp.map (H.map (op y) (op x)) ▷ (H.obj (op y)) ≫
    MarkedSSet.sharpEvaluation (H.obj (op y)) (H.obj (op x))

private theorem sharpActionOfFunctor_hom (H : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u})
    (x y : B) : (sharpActionOfFunctor H x y).hom =
    SimplicialPresheaf.action (EnrichedFunctor.comp SSet.{u} H sharpEnrichmentForget) x y := by
  let X : MarkedSSet.{u} := H.obj (op y)
  let Y : MarkedSSet.{u} := H.obj (op x)
  let f := H.map (op y) (op x)
  let i := MarkedSSet.sharpHomInclusion X Y
  change (MarkedSSet.sharp.map f ▷ X ≫ MarkedSSet.sharpEvaluation X Y).hom =
    (β_ (x ⟶[SSet.{u}] y) X.obj).hom ≫ uncurry (f ≫ i)
  rw [MarkedSSet.comp_hom, MarkedSSet.whiskerRight_hom, MarkedSSet.sharpEvaluation_hom]
  change f ▷ X.obj ≫ (β_ _ _).hom ≫ uncurry i = _
  calc
    f ▷ X.obj ≫ (β_ _ _).hom ≫ uncurry i =
        (β_ (x ⟶[SSet.{u}] y) X.obj).hom ≫ X.obj ◁ f ≫ uncurry i :=
      BraidedCategory.braiding_naturality_left_assoc f X.obj _
    _ = (β_ (x ⟶[SSet.{u}] y) X.obj).hom ≫ uncurry (f ≫ i) :=
      congrArg ((β_ (x ⟶[SSet.{u}] y) X.obj).hom ≫ ·) (uncurry_natural_left f i).symm

/-- Recover the original marked-diagram representation of a functor to the
sharp enrichment, using its actual action on all marked Hom edges. -/
def ofSharpEnrichedFunctor (H : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨EnrichedFunctor.comp SSet.{u} H sharpEnrichmentForget⟩
  marked x := (H.obj (op x)).marked
  const_mem x := (H.obj (op x)).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change lift g e ≫ SimplicialPresheaf.action (EnrichedFunctor.comp SSet.{u} H sharpEnrichmentForget) x y ∈
      (H.obj (op x)).marked
    have hm : lift g e ∈ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ H.obj (op y)).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (H.obj (op y)).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    rw [← sharpActionOfFunctor_hom H x y]
    exact (sharpActionOfFunctor H x y).map_mem hm

/-- Reconstruction from the sharp enriched functor preserves the original
underlying presheaf exactly, including the action on all simplices. -/
theorem of_toSharpEnrichedFunctor_diagram (F : MarkedSimplicialPresheafDiagram B) :
    (ofSharpEnrichedFunctor (toSharpEnrichedFunctor F)).diagram = F.diagram := by
  apply congrArg SimplicialPresheafDiagram.mk
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  change (EnrichedFunctor.comp SSet.{u} (toSharpEnrichedFunctor F) sharpEnrichmentForget).map x y = _
  exact sharpAction_presheafMap F y.unop x.unop

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
