module

import HigherToposTheory

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open CategoryTheory.Enriched.FunctorCategory
open scoped MonoidalClosed

namespace HigherToposTheory.EnrichedChunk

noncomputable section

private abbrev T := Type

local instance : CategoryWithCofibrations T := ⟨⊤⟩
local instance : CategoryWithFibrations T := ⟨⊤⟩
local instance : CategoryWithWeakEquivalences T := ⟨MorphismProperty.isomorphisms T⟩

local instance : ModelCategory T where
  cm2 := by
    change (MorphismProperty.isomorphisms T).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (MorphismProperty.isomorphisms T).IsStableUnderRetracts
    infer_instance
  cm3b := by
    change (⊤ : MorphismProperty T).IsStableUnderRetracts
    constructor
    intros
    exact True.intro
  cm3c := by
    change (⊤ : MorphismProperty T).IsStableUnderRetracts
    constructor
    intros
    exact True.intro
  cm4a := by
    intro A B X Y i p _ hi _
    have : IsIso i := (weakEquivalence_iff i).1 hi
    infer_instance
  cm4b := by
    intro A B X Y i p _ _ hp
    have : IsIso p := (weakEquivalence_iff p).1 hp
    infer_instance
  cm5a := ⟨fun {X} {_} f ↦ ⟨{
    Z := X
    i := 𝟙 X
    p := f
    hi := by
      change True ∧ IsIso (𝟙 X)
      exact ⟨trivial, inferInstance⟩
    hp := by change True; trivial }⟩⟩
  cm5b := ⟨fun {_} {Y} f ↦ ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    hi := by change True; trivial
    hp := by
      change True ∧ IsIso (𝟙 Y)
      exact ⟨trivial, inferInstance⟩ }⟩⟩

private abbrev allTypes : ObjectProperty T := fun _ ↦ True

private def fanFactorization (n : ℕ) : FanFactorization T allTypes n where
  middle := evaluation T allTypes WithInitial.star
  middle_mem _ := trivial
  left := evaluationLeg T allTypes (𝟙 WithInitial.star)
  right i := evaluationLeg T allTypes (WithInitial.homTo (Discrete.mk i))
  factors D i := by
    rw [evaluationLeg_component, evaluationLeg_component, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  trivialCofibration D := by
    rw [evaluationLeg_component, CategoryTheory.Functor.map_id]
    change True ∧ IsIso (𝟙 (D.obj.obj WithInitial.star))
    exact ⟨trivial, inferInstance⟩
  fibration _ := by change True; trivial

private def cofanFactorization (n : ℕ) : CofanFactorization T allTypes n where
  middle := evaluation T allTypes WithTerminal.star
  middle_mem _ := trivial
  left i := evaluationLeg T allTypes (WithTerminal.homFrom (Discrete.mk i))
  right := evaluationLeg T allTypes (𝟙 WithTerminal.star)
  factors D i := by
    rw [evaluationLeg_component, evaluationLeg_component, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  cofibration _ := by change True; trivial
  trivialFibration D := by
    rw [evaluationLeg_component, CategoryTheory.Functor.map_id]
    change True ∧ IsIso (𝟙 (D.obj.obj WithTerminal.star))
    exact ⟨trivial, inferInstance⟩

private theorem typeChunk : IsChunk T allTypes where
  fan n := ⟨fanFactorization n⟩
  cofan n := ⟨cofanFactorization n⟩

private def tests : Bool → T
  | false => Bool
  | true => PUnit

private abbrev selected := repletePart allTypes tests

example : IsChunk T selected := typeChunk.repletePart T tests

private def movingFamily (J : Type) [SmallCategory J] (b : Bool) : Families selected J :=
  ⟨(Functor.const J).obj (tests b), fun _ ↦ ⟨trivial, b, ⟨Iso.refl _⟩⟩⟩

private def collapse : tests false ⟶ tests true := ↾fun _ ↦ PUnit.unit

private def familyMap (J : Type) [SmallCategory J] :
    movingFamily J false ⟶ movingFamily J true :=
  ObjectProperty.homMk ((Functor.const J).map collapse)

set_option backward.isDefEq.respectTransparency false in
/-- A moving two-legged fan still evaluates the original nonidentity collapse. -/
example :
    (eHomEquiv T).symm ((eHomEquiv T) (familyMap (FanShape 2)) ≫
      ((fanFactorization 2).restrict T tests).middle.map
        (movingFamily (FanShape 2) false) (movingFamily (FanShape 2) true)) = collapse := by
  rw [FanFactorization.restrict_middle_map]
  change (eHomEquiv T).symm
    (homEquiv T ((Functor.const (FanShape 2)).map collapse) ≫
      enrichedHomπ T _ _ WithInitial.star) = collapse
  rw [homEquiv_apply_π, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same comparison for a moving two-legged cofan preserves its original map. -/
example :
    (eHomEquiv T).symm ((eHomEquiv T) (familyMap (CofanShape 2)) ≫
      ((cofanFactorization 2).restrict T tests).middle.map
        (movingFamily (CofanShape 2) false) (movingFamily (CofanShape 2) true)) = collapse := by
  rw [CofanFactorization.restrict_middle_map]
  change (eHomEquiv T).symm
    (homEquiv T ((Functor.const (CofanShape 2)).map collapse) ≫
      enrichedHomπ T _ _ WithTerminal.star) = collapse
  rw [homEquiv_apply_π, Equiv.symm_apply_apply]
  rfl

example : Nonempty (FanFactorization T selected 0) := (typeChunk.repletePart T tests).fan 0
example : Nonempty (CofanFactorization T selected 0) := (typeChunk.repletePart T tests).cofan 0

end

end HigherToposTheory.EnrichedChunk
