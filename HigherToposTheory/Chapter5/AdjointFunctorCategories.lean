module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentEndpointProbe
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import HigherToposTheory.Chapter2.CartesianMappingFibers

/-!
# The quasicategories of left and right adjoint functors

For [HTT Proposition 5.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=378),
we use the simplicial set of paired functors and coherent units. A simplex
keeps the left family, the opposite right family, and a unit over the
opposite twisted-arrow parameter. An interval from `a` to `b` in that
parameter uses the composite of the left functor at `b` with the right
functor at `a`. In degree one its two faces give the two mate squares.

The endpoint projections fill against every monomorphism. In higher
dimensions the off-row cells attach by the actual ranked horns. The
remaining row uses the fixed-endpoint comparison for the original
universal unit. The relative comparison can preserve any given paired
family on a simplicial subobject.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

namespace HigherToposTheory.AdjointFunctorCategories

universe u

/-- The space of sections used to choose the comparison has a trivial Kan
fibration to the point. Its maps from a parameter are the families of
sections of the original left endpoint. -/
theorem trivialKanFibrations_adjointComparisonSections (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    trivialKanFibrations
      (pullback.snd ((ihom (FunLeft C D : SSet)).map (leftEndpoint C D))
        (functionSpaceDiagramPoint (𝟙 (FunLeft C D : SSet)))) := by
  apply trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction (FunLeft C D : SSet)) i
    (leftEndpoint C D)).1
      (TwistedAttachment.endpointFibrations.1 ((tensorLeft (FunLeft C D : SSet)).map i)
        (inferInstance : Mono ((tensorLeft (FunLeft C D : SSet)).map i)))

/-- HTT Proposition 5.2.6.2. There is a categorical equivalence from the
full quasicategory of left adjoints to the opposite of the full
quasicategory of right adjoints. The comparison is induced by a section
of the left projection of the coherent simplicial set of paired adjunctions. -/
theorem exists_adjointFunctorEquivalence (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    ∃ F : (FunLeft C D : SSet) ⟶ (FunRight D C : SSet).op,
      SSet.categoricalEquivalences F := by
  let B := (⊥ : (FunLeft C D : SSet).Subcomplex)
  obtain ⟨s, _, _, hs⟩ := TwistedAttachment.relativeComparison B.ι
    (Subcomplex.isInitialBot.to (Paired C D)) (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨s ≫ rightEndpoint C D, hs⟩

end HigherToposTheory.AdjointFunctorCategories
