module

import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.SheafShape

/-!
# Shapes of an interval, of two points and of the empty space

* The shape of the unit interval is the final pro-space, and the projection of the unit square to
  the interval is a shape equivalence.
* Sheaves of spaces on two points are pairs of spaces. The shape of this ∞-topos is not the final
  pro-space, and the map from two points to one point is not a shape equivalence.
* The shape of the empty space is not the final pro-space.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Limits SSet
open scoped Simplicial unitInterval

namespace Examples.ToposShapes

/-- The final object of the ∞-category of pro-spaces. -/
noncomputable abbrev finalProSpace : proSpaces.{0}.HomotopyCategory :=
  HomotopyCategory.mk (proVertex (𝟙 spaces.{0}) isProSpace_id)

example : Nonempty (HomotopyCategory.mk
    (toposShape (globalSectionsMorphism (ULift.{1} I))) ≅ finalProSpace) :=
  nonempty_toposShape_globalSectionsMorphism_iso_id_iff.2 hasTrivialSheafShape_unitInterval

/-- The projection of the square, on the copies of the spaces in the next universe. -/
abbrev projection : C(ULift.{1} (I × I), ULift.{1} I) :=
  uliftContinuousMap (.fst : C(I × I, I))

theorem isShapeEquivalence_projection : IsShapeEquivalence
    (geometricMorphismOfContinuousMap projection) (globalSectionsMorphism (ULift.{1} I)) := by
  have h₁ := (geometricMorphismOfContinuousMap projection).sourceTopos.quasicategory_carrier
  have h₂ := (geometricMorphismOfContinuousMap projection).targetTopos.quasicategory_carrier
  refine isShapeEquivalence_of_isFullyFaithful _ _ ?_
  exact isFullyFaithful_of_common_rightAdjoint (sheafPullback_isLeftAdjoint projection)
    (geometricMorphismOfContinuousMap projection).adjunction
    (isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
      hasTrivialSheafShape_unitInterval)

/-- The ∞-topos of pairs of spaces, that is, of sheaves of spaces on two points. -/
noncomputable abbrev pairs :
    GeometricMorphism.{0, 1} (∏ᶜ fun _ : ULift.{1} Bool ↦ spaces.{0}) spaces.{0} :=
  powerMorphism (ULift.{1} Bool)

example : ¬ Nonempty (HomotopyCategory.mk (toposShape pairs) ≅ finalProSpace) :=
  not_nonempty_toposShape_powerMorphism_iso_id _

example : ¬ IsShapeEquivalence pairs (identityMorphism pairs.targetTopos) :=
  not_isShapeEquivalence_powerMorphism _

example : ¬ Nonempty (HomotopyCategory.mk
    (toposShape (globalSectionsMorphism PEmpty.{2})) ≅ finalProSpace) := fun h ↦
  (nonempty_toposShape_globalSectionsMorphism_iso_id_iff.1 h).nonempty.elim PEmpty.elim

end Examples.ToposShapes
