module

import HigherToposTheory.Chapter6.GeometricMorphismAccessibility
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Points of an ∞-topos

The points of an ∞-topos `X` are the geometric morphisms from the ∞-topos of spaces to `X`, so their
inverse images form the ∞-category `Fun^*(X, spaces)`. For a suitable small regular cardinal `κ`, a
small `κ`-filtered diagram of points has a colimit, and the inverse image of the colimit is the
colimit of the inverse images in `Fun(X, spaces)`. If `X` is the ∞-topos of spaces, the identity
functor is a point, so the statement is not empty.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories hiding IsKappaFiltered
open scoped Simplicial

universe u

/-- Small `κ`-filtered colimits of points of an ∞-topos, for some `κ`. -/
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
        ∀ d : I ⟶ (funInverseImages.{u, u + 1} X spaces.{u} : SSet.{u + 1}),
          ∃ c : simplicialRightCone I ⟶ (funInverseImages.{u, u + 1} X spaces.{u} : SSet.{u + 1}),
            simplicialRightConeDiagram.app I ≫ c = d ∧ IsColimitDiagram c ∧
              IsColimitDiagram (c ≫ (funInverseImages.{u, u + 1} X spaces.{u}).ι) := by
  obtain ⟨-, κ, h⟩ := isInfinityTopos_spaces.isAccessibleFunctor_funInverseImages_ι hX
  refine ⟨κ, h.domain.isRegular, fun hI d ↦ ?_⟩
  obtain ⟨c, hd, hc⟩ := h.domain.exists_colimit hI d
  exact ⟨c, hd, hc, h.preserves_colimit hI c hc⟩

/-- The identity is a point of the ∞-topos of spaces. -/
example : (functorSimplicialSetVertexEquiv spaces.{u} spaces.{u}).symm (𝟙 _) ∈
    (funInverseImages.{u, u + 1} spaces.{u} spaces.{u}).obj (op ⦋0⦌) :=
  (mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact isInfinityTopos_spaces
    isInfinityTopos_spaces _).2 ⟨fun _ hc ↦ hc,
      have := IsInfinityTopos.quasicategory_ambient isInfinityTopos_spaces.{u}
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (IsInfinityTopos.admitsFiniteColimits_op isInfinityTopos_spaces.{u}) _).2
          fun _ _ _ hc ↦ hc⟩
