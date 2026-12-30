module

import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter5.ReflexiveCoequalizers

/-!
Examples for HTT Warning 5.5.8.2 and Remark 5.5.8.5.

1. The nerve of the discrete category with two objects is not sifted, because the category is not
   connected.
2. Reflexive coequalizers of sets preserve finite products, although the nerve of the indexing
   category is not sifted.
3. In the nerve of an ordinary category, an object `X` is the colimit of the constant simplicial
   object at `X`, because it is the coequalizer of two identity maps.
-/

open CategoryTheory Limits Opposite HigherToposTheory

universe u

namespace OrdinarySiftedCategoriesExamples

/-- The nerve of the discrete category with two objects is not sifted. -/
theorem not_isSifted_nerve_discrete_bool :
    ¬ HigherToposTheory.IsSifted (nerve (Discrete Bool)) := by
  intro h
  have := isSifted_of_isSifted_nerve h
  exact Bool.false_ne_true (constant_of_preserves_morphisms (fun x : Discrete Bool ↦ x.as)
    (fun _ _ f ↦ Discrete.eq_of_hom f) ⟨false⟩ ⟨true⟩)

/-- Reflexive coequalizers of sets preserve finite products, but the nerve of the category indexing
them is not sifted. -/
theorem reflexiveCoequalizers_preserveFiniteProducts :
    PreservesFiniteProducts (colim : (WalkingReflexivePair ⥤ Type) ⥤ Type) ∧
      ¬ HigherToposTheory.IsSifted (nerve WalkingReflexivePair) :=
  have := isSifted_walkingReflexivePair
  ⟨inferInstance, not_isSifted_nerve_walkingReflexivePair⟩

/-- The identity cocone on the constant simplicial object at `X` is a colimit diagram in `N(C)`. -/
theorem isColimitDiagram_constantSimplicialObject {C : Type u} [SmallCategory C] (X : C) :
    IsColimitDiagram (nerveCoconeDiagram (I := (AsSmall.{u} SimplexCategory)ᵒᵖ)
      (F := (Functor.const _).obj X) ⟨X, 𝟙 _⟩) := by
  refine (isColimitDiagram_nerveCoconeDiagram_iff_faceCofork _).2 ⟨?_⟩
  exact Cofork.IsColimit.mk _ (fun s ↦ s.π) (fun s ↦ Category.id_comp _)
    fun s m hm ↦ (Category.id_comp _).symm.trans hm

end OrdinarySiftedCategoriesExamples
