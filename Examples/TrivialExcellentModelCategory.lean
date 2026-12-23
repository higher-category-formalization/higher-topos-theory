module

import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The trivial model structure on sets is excellent

HTT Example A.3.2.19 for the category of sets with the product, which is presentable and
closed symmetric monoidal. Every map is a cofibration, while the weak equivalences are only the
bijections: the map from the empty set to a point is a cofibration and not a weak equivalence.
The resulting model structure on categories enriched in sets has the classes of A.3.2.4, and
the inclusion of a category into the result of freely inverting one of its isomorphisms is a
weak equivalence of enriched categories.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace TrivialExcellentModelCategoryExamples

attribute [local instance] enrichedCategory trivialModelStructure

local instance : (weakEquivalences (Type)).IsMonoidal := weakEquivalences_isMonoidal_trivial _

/-- Sets with the trivial model structure and the product are excellent. -/
example : IsExcellentModelCategory (Type) := isExcellentModelCategory_trivial (Type)

/-- The map from the empty set to a point is a cofibration. -/
example : Cofibration (TypeCat.ofHom (fun e : PEmpty.{1} ↦ e.elim : PEmpty.{1} → PUnit.{1})) :=
  trivialModelStructure_cofibration _ _

/-- It is not a weak equivalence, so the trivial cofibrations are not all maps. -/
example :
    ¬ WeakEquivalence (TypeCat.ofHom (fun e : PEmpty.{1} ↦ e.elim : PEmpty.{1} → PUnit.{1})) := by
  rw [trivialModelStructure_weakEquivalence_iff, isIso_iff_bijective]
  exact fun h ↦ (h.2 PUnit.unit).elim fun e _ ↦ e.elim

/-- The model structure of A.3.2.4 on categories enriched in sets exists and satisfies the
invertibility hypothesis. -/
example : ∃ M : ModelCategory (EnrichedCat.{0, 1, 0} (Type)), letI := M
    cofibrations (EnrichedCat.{0, 1, 0} (Type)) = enrichedCofibrations (Type) ∧
    weakEquivalences (EnrichedCat.{0, 1, 0} (Type)) = enrichedWeakEquivalences (Type) ∧
    IsLeftProper (EnrichedCat.{0, 1, 0} (Type)) ∧
    (∃ (J : MorphismProperty (EnrichedCat.{0, 1, 0} (Type))) (_ : IsSmall.{0} J),
      trivialCofibrations _ = weakSaturation.{0} J) ∧
    EnrichedInvertibility (V := Type) :=
  (isExcellentModelCategory_trivial (Type)).exists_enrichedModel

/-- A functor out of the walking isomorphism into a category enriched in sets is determined by
its forward arrow. -/
example {D : EnrichedCat.{0, 1, 0} (Type)} {G G' : walkingIsomorphism (Type) ⟶ D}
    (h : walkingArrowToIsomorphism (Type) ≫ G = walkingArrowToIsomorphism (Type) ≫ G') :
    G = G' :=
  walkingIsomorphism_hom_ext h

end TrivialExcellentModelCategoryExamples
