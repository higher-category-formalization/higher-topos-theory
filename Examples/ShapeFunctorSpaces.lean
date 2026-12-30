module

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ToposShape.ShapeFunctor

/-!
# The shape functor at the ∞-topos of spaces

The ∞-topos `𝒮` of spaces is a vertex of the subcomplex `toposesOverSpaces` of `rTop`, so the
shape functor `shapeFunctorOverSpaces` is defined at it without any hypothesis. Its value is the
final pro-space, whichever geometric morphism to `𝒮` was chosen at this vertex.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms SSet
open scoped Simplicial

namespace Examples.ShapeFunctorSpaces

/-- The identity geometric morphism of the ∞-topos of spaces. -/
noncomputable abbrev spacesMorphism : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} :=
  identityMorphism isInfinityTopos_spaces

/-- The final object of the ∞-category of pro-spaces. -/
noncomputable abbrev finalProSpace : proSpaces.{0}.HomotopyCategory :=
  HomotopyCategory.mk (proVertex (𝟙 spaces.{0}) isProSpace_id)

/-- The shape functor sends `𝒮`, a vertex of `toposesOverSpaces`, to the final pro-space. -/
example : Nonempty (shapeFunctorOverSpaces.obj (HomotopyCategory.mk
    ⟨toposVertex spacesMorphism.sourceTopos, toposVertex_mem_toposesOverSpaces spacesMorphism⟩) ≅
      finalProSpace) := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  have h : SimplicialMap.IsFullyFaithful spacesMorphism.inverseImage := by
    refine spacesMorphism.adjunction.isFullyFaithful_iff_areHomotopic_id.2 ?_
    change AreHomotopic (𝟙 spaces.{0} ≫ 𝟙 spaces.{0}) (𝟙 spaces.{0})
    rw [Category.comp_id]
    exact .refl _
  exact ⟨(nonempty_shapeFunctorOverSpaces_obj_iso spacesMorphism).some ≪≫
    ((nonempty_toposShape_iso_id_iff spacesMorphism).2 h).some⟩

end Examples.ShapeFunctorSpaces
