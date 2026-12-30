module

import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations

/-!
# The first condition of a local fibration does not imply the second

The inclusion of one object of the enriched walking isomorphism `[1]^~` is an isomorphism
on mapping objects, so it satisfies condition (i) of HTT Definition A.3.2.9. Its arrow
from the source to the target is an equivalence which does not lift, since the target is
missed. Hence condition (ii) fails, over any monoidal base with a model structure and
for any lax monoidal functor in the role of the localization.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra SSet Simplicial
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace LocalFibrationConditionsExamples

universe w u w' u'

attribute [local instance] enrichedCategory

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {H : Type u'} [Category.{w'} H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]

private noncomputable abbrev atSource : point.{w} V ⟶ walkingIsomorphism.{w} V :=
  selectObject V WalkingIsomorphismObject.source

private abbrev src : walkingIsomorphism.{w} V := WalkingIsomorphismObject.source
private abbrev tgt : walkingIsomorphism.{w} V := WalkingIsomorphismObject.target

private abbrev arrow (x y : walkingIsomorphism.{w} V) : 𝟙_ V ⟶ (x ⟶[V] y) := 𝟙 (𝟙_ V)

/-- Any two objects of the walking isomorphism are joined by an equivalence. -/
private theorem arrow_isEquivalence (x y : walkingIsomorphism.{w} V) :
    IsEnrichedEquivalence L (arrow x y) := by
  have h (x y : walkingIsomorphism.{w} V) :
      (λ_ (𝟙_ V)).inv ≫ (arrow x y ⊗ₘ arrow y x) ≫ eComp V x y x = eId V x := by
    change (λ_ (𝟙_ V)).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (λ_ (𝟙_ V)).hom = 𝟙 (𝟙_ V)
    simp
  exact isEnrichedEquivalence_of_inverse _ (arrow y x) (h x y) (h y x)

variable [ModelCategory V]

example : HasHomFibrations (atSource (V := V)) := fun _ _ ↦
  inferInstanceAs (Fibration (𝟙 (𝟙_ V)))

example : ¬ IsLocalFibration L (atSource (V := V)) := by
  intro h
  have : IsIso (homotopyArrow L (arrow (V := V) src tgt)) := arrow_isEquivalence L src tgt
  let e := asIso (homotopyArrow L (arrow (V := V) src tgt))
  obtain ⟨_, hx, _, _⟩ := h.isIsofibration (homotopyObject L (C := point.{w} V) PUnit.unit) _ e
  change WalkingIsomorphismObject.source = WalkingIsomorphismObject.target at hx
  cases hx

end General

section Kan

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

/-- For simplicial sets the failure is a failure of Bergner's condition (F2). -/
example : ¬ SimplicialFunctor.StrictEquivalenceLifting (atSource (V := SSet.{0})) := by
  intro h
  let a : (src (V := SSet.{0}) ⟶[SSet.{0}] tgt) _⦋0⦌ := PUnit.unit
  have ha : IsIso (LeanFormalizations.Quasicategories.SimplicialComponents.homMk a) :=
    ⟨LeanFormalizations.Quasicategories.SimplicialComponents.homMk
        (x := tgt (V := SSet.{0})) (y := src) PUnit.unit,
      (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp _ _).trans
        (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_id _),
      (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp _ _).trans
        (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_id _)⟩
  obtain ⟨_, hx, _⟩ := h PUnit.unit tgt a ha
  change WalkingIsomorphismObject.source = WalkingIsomorphismObject.target at hx
  cases hx

end Kan

end LocalFibrationConditionsExamples
