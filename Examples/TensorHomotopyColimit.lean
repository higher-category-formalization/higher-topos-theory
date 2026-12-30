module

import HigherToposTheory.Chapter3.EnrichedModel.TensorHomotopyColimit

/-!
# Tensoring the walking isomorphism with an enriched category

The functor `J ⟶ [0]` from the walking isomorphism to the point is a weak equivalence of
enriched categories (HTT Definition A.3.2.1): it is surjective on objects and the identity on Hom
objects. By `enrichedWeakEquivalences_enrichedTensorRight_map`, a step in the proof of HTT
Theorem A.3.5.15, so is `J ⊗ D ⟶ [0] ⊗ D` for every enriched category `D`. Its Hom objects are
`𝟙 ⊗ Map(d, d') ⟶ 𝟙 ⊗ Map(d, d')`, and the objects of `J ⊗ D` are the two copies `(0, d)` and
`(1, d)` of each object of `D`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace TensorHomotopyColimitExamples

noncomputable section

attribute [local instance] enrichedCategory

universe w u

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

example (D : EnrichedCat.{w,u,w} V) :
    enrichedWeakEquivalences V ((enrichedTensorRight D).map (walkingIsomorphismToPoint.{w} V)) :=
  enrichedWeakEquivalences_enrichedTensorRight_map D
    (enrichedWeakEquivalences_of_surjective V _
      (fun _ ↦ ⟨(WalkingIsomorphismObject.source : WalkingIsomorphismObject.{w} V), rfl⟩)
      fun _ _ ↦ (inferInstance : WeakEquivalence (𝟙 _)))

/-- The two objects `(0, d)` and `(1, d)` of `J ⊗ D` are sent to the same object `(*, d)`. -/
example (D : EnrichedCat.{w,u,w} V) (d : D) :
    ((enrichedTensorRight D).map (walkingIsomorphismToPoint.{w} V)).obj
        (⟨WalkingIsomorphismObject.source, d⟩ :
          EnrichedTensor (WalkingIsomorphismObject.{w} V) D) =
      ((enrichedTensorRight D).map (walkingIsomorphismToPoint.{w} V)).obj
        (⟨WalkingIsomorphismObject.target, d⟩ :
          EnrichedTensor (WalkingIsomorphismObject.{w} V) D) :=
  rfl

end

end TensorHomotopyColimitExamples
