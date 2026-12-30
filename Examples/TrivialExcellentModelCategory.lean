module

import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# The trivial model structure on sets is excellent

HTT Example A.3.2.19 for the category of sets with the product, which is presentable and
closed symmetric monoidal. Every map is a cofibration, while the weak equivalences are only the
bijections: the map from the empty set to a point is a cofibration and not a weak equivalence.
The resulting model structure on categories enriched in sets has the classes of A.3.2.4, and
the inclusion of a category into the result of freely inverting one of its isomorphisms is a
weak equivalence of enriched categories.

For axiom (A5), the group `ℤ/3` as a one-object category is enriched in sets. Each of its
elements `g` classifies an equivalence, and the strict inverse produced by the trivial model
structure is the group inverse `g⁻¹`, so it moves with `g`.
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

/-! ### Strict inverses in the group `ℤ/3` -/

private abbrev G := Multiplicative (ZMod 3)

private local instance : EnrichedCategory (Type) (SingleObj G) :=
  enrichedCategoryTypeOfCategory (SingleObj G)

private abbrev elt (g : G) : 𝟙_ (Type) ⟶ (SingleObj.star G ⟶[Type] SingleObj.star G) :=
  TypeCat.ofHom fun _ ↦ (g : SingleObj.star G ⟶ SingleObj.star G)

private theorem elt_comp (g h : G) :
    (λ_ (𝟙_ (Type))).inv ≫ (elt g ⊗ₘ elt h) ≫
        eComp (Type) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) =
      elt (h * g) := rfl

private theorem elt_one : elt 1 = eId (Type) (SingleObj.star G) := rfl

private theorem elt_injective {g h : G} (e : elt g = elt h) : g = h :=
  congrArg (fun u : 𝟙_ (Type) ⟶ _ ↦ u PUnit.unit) e

private theorem isEnrichedEquivalence_elt (g : G) :
    IsEnrichedEquivalence (homotopyBase (Type)) (elt g) :=
  isEnrichedEquivalence_of_inverse _ (elt g⁻¹)
    (by rw [elt_comp, inv_mul_cancel, elt_one]) (by rw [elt_comp, mul_inv_cancel, elt_one])

/-- Every strict inverse supplied by the trivial model structure for the class of `g` is the
group inverse of `g`. -/
example (g : G) : ∃ u : 𝟙_ (Type) ⟶ (SingleObj.star G ⟶[Type] SingleObj.star G),
    u = elt g⁻¹ ∧
      (λ_ (𝟙_ (Type))).inv ≫ (elt g ⊗ₘ u) ≫
        eComp (Type) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) =
          eId (Type) (SingleObj.star G) := by
  obtain ⟨u, hu, -⟩ := exists_strictInverse_of_isEnrichedEquivalence _ (isEnrichedEquivalence_elt g)
  refine ⟨u, ?_, hu⟩
  have hu' : u = elt (u PUnit.unit) := rfl
  rw [hu', elt_comp, ← elt_one] at hu
  rw [hu', eq_inv_of_mul_eq_one_left (elt_injective hu)]

/-- The strict inverse of the generator of `ℤ/3` is not the generator itself. -/
example : elt (Multiplicative.ofAdd (1 : ZMod 3)) ≠ elt (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ :=
  fun e ↦ absurd (elt_injective e) (by decide)

end TrivialExcellentModelCategoryExamples
