module

import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.PointSheaves
import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.TrivialShape

/-!
# Trivial shape of a point, and of other spaces

* The ∞-topos of sheaves of spaces on a point is equivalent to `𝒮`, so it has trivial shape.
* The unit interval has trivial shape. So the inverse image of any geometric morphism from its
  sheaves to `𝒮` is fully faithful.
* Two points and the empty space do not have trivial shape.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.PointSheaves HigherToposTheory.ToposShape
open Limits SSet
open scoped Simplicial unitInterval

universe u

namespace Examples.PointSheaves

/-- Sheaves of spaces on a point are spaces, so a point has trivial shape. -/
theorem hasTrivialShape_point :
    HasTrivialShape (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) :=
  hasTrivialShape_of_isCategoricalEquivalence (globalSectionsMorphism PUnit.{u + 2})
    (isCategoricalEquivalence_sheafGlobalSections_point PUnit.{u + 2})

theorem hasTrivialShape_unitInterval :
    HasTrivialShape (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) :=
  (hasTrivialShape_sheavesOfSpace_iff _).2 hasTrivialSheafShape_unitInterval

/-- Sheaves of spaces on two points are pairs of spaces. The shape of this ∞-topos is `K ↦ K × K`.
It is not equivalent to the identity functor, for any choice of the geometric morphism to `𝒮`. -/
theorem not_hasTrivialShape_pairs :
    ¬ HasTrivialShape (∏ᶜ fun _ : ULift.{1} Bool ↦ spaces.{0} : SSet.{1}) := fun h ↦
  not_nonempty_toposShape_powerMorphism_iso_id (ULift.{1} Bool)
    ((hasTrivialShape_iff_nonempty_toposShape_iso _).1 h)

theorem not_hasTrivialShape_empty :
    ¬ HasTrivialShape (sheavesOfSpace PEmpty.{u + 2} spaces.{u} : SSet.{u + 1}) := fun h ↦
  ((hasTrivialShape_sheavesOfSpace_iff _).1 h).nonempty.elim PEmpty.elim

/-- Every geometric morphism from sheaves on the interval to `𝒮` has a fully faithful inverse image,
not only the one given by global sections. -/
example (q : GeometricMorphism.{0, 1} (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})
    spaces.{0}) : SimplicialMap.IsFullyFaithful q.inverseImage :=
  (hasTrivialShape_iff_isFullyFaithful q).1 hasTrivialShape_unitInterval

end Examples.PointSheaves
