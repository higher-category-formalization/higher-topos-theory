module

import HigherToposTheory.Chapter7.PointSheaves
import HigherToposTheory.Chapter7.ToposShape.TrivialShape

/-!
The modules on sheaves on a point and on trivial shape give their public names. The definition of
trivial shape unfolds to the condition on `q_* q^*`, and the isomorphisms for a point compose to the
global sections functor.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.PointSheaves HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``intervalIsoOpens, ``intervalIsoOpens_zero, ``intervalIsoOpens_one, ``isSheaf_iff_isFinal_bot,
    ``mem_finalTargetArrows_vertex, ``pointSheavesIso, ``pointSheavesIso_hom_ι,
    ``pointSheavesIso_hom_target, ``mem_onePointTargetArrows_vertex,
    ``isCategoricalEquivalence_onePointTargetInclusion, ``spacesToPointSheaves_bot,
    ``isCategoricalEquivalence_spacesToPointSheaves,
    ``isCategoricalEquivalence_sheafGlobalSections_point, ``unitShapeMap,
    ``nonempty_unique_hom_proVertex_id, ``hasTrivialShape_tfae,
    ``hasTrivialShape_of_isCategoricalEquivalence, ``hasTrivialShape_sheavesOfSpace_iff]

/-- The definition of trivial shape allows any geometric morphism and any equivalence. -/
example (X : SSet.{u + 1}) : HasTrivialShape X = ∃ q : GeometricMorphism.{u, u + 1} X spaces.{u},
    AreHomotopic (q.inverseImage ≫ q.pushforward) (𝟙 spaces.{u}) := rfl

/-- `onePointTargetArrows` is a full subcategory of `Fun(Δ¹, 𝒮)`, on the nose, and its isomorphism
with `𝒮` is the source functor. -/
example (f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) (h : functionSpaceVertexEquiv _ _ f ∈
    onePointTargetArrows.{u}.obj (op ⦋0⦌)) :
    onePointTargetArrowsIso.{u}.hom.app (op ⦋0⦌) ⟨_, h⟩ =
      (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f) := by
  rw [onePointTargetArrowsIso_hom]
  rfl
