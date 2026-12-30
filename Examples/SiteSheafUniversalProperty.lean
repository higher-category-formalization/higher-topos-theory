module

import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter6.GrothendieckTopologies
import all Examples.ProductFiniteLimits

/-!
# Examples for HTT Proposition 6.2.3.20 (sheaves on a site)

The small ∞-category is `C = Δ[1]`, which has finite limits, with the trivial Grothendieck
topology. The target is the ∞-topos `X = Shv(Δ[1])`. The sheafified Yoneda embedding
`Δ[1] → Shv(Δ[1])`, a nonconstant functor, satisfies conditions (1) and (2), so it lies in the
essential image of `J`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.PresheafAmbient HigherToposTheory.SiteSheafUniversalProperty
open HigherToposTheory.Examples.ProductFiniteLimits (admitsFiniteColimits_op_deltaOne)

namespace SiteSheafUniversalPropertyExamples

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev J : InfinityGrothendieckTopology C := trivialInfinityGrothendieckTopology C

/-- A chosen sheafification `L : P(Δ[1]) → Shv(Δ[1])`. -/
private def L : PresheafAmbient.presheaves.{0, 1} C ⟶ (sheaves J : SSet.{1}) :=
  (exists_isQuasicategoryLeftAdjoint J).choose

private theorem hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι :=
  (exists_isQuasicategoryLeftAdjoint J).choose_spec

/-- `Shv(Δ[1])` is an ∞-topos. -/
example : IsInfinityTopos.{0, 1} (sheaves J : SSet.{1}) := isInfinityTopos_sheaves J

/-- `J : Fun^*(Shv(Δ[1]), Shv(Δ[1])) → Fun(Δ[1], Shv(Δ[1]))` is fully faithful. -/
example : SimplicialMap.IsFullyFaithful (sheafYonedaRestriction L (sheaves J : SSet.{1})) :=
  isFullyFaithful_sheafYonedaRestriction_sheaves J hL (isInfinityTopos_sheaves J)

/-- The sheafified Yoneda embedding of `Δ[1]` is left exact and satisfies condition (2). -/
example : IsLeftExact (PresheafAmbient.yoneda.{0, 1} C ≫ L) ∧
    CoveringCondition J (PresheafAmbient.yoneda.{0, 1} C ≫ L) :=
  isLeftExact_and_coveringCondition_yoneda_comp J admitsFiniteColimits_op_deltaOne hL

/-- The sheafified Yoneda embedding of `Δ[1]` lies in the essential image of `J`. -/
example : (mapHomotopyCategory (sheafYonedaRestriction L (sheaves J : SSet.{1}))).essImage
    (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{0, 1} C ≫ L))) :=
  (mem_essImage_sheafYonedaRestriction_sheaves_iff J admitsFiniteColimits_op_deltaOne hL
    (isInfinityTopos_sheaves J) _).2
      (isLeftExact_and_coveringCondition_yoneda_comp J admitsFiniteColimits_op_deltaOne hL)

end

end SiteSheafUniversalPropertyExamples
