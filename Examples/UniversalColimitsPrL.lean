module

import HigherToposTheory.Chapter6.UniversalColimitsPrL
import HigherToposTheory.Chapter5.PresheafPresentability
import all Examples.SmallColimitDescentCoproducts

/-!
Condition (3) of HTT Theorem 6.1.3.9 as printed, for the ∞-category of spaces. Assuming the
statement of HTT Proposition 5.5.3.13, the codomain fibration of `spaces` is classified by a functor
`spacesᵒᵖ ⟶ Pr^L` that preserves small limits computed in `Pr^L`. The input is descent in spaces,
condition (4). The inclusion `Pr^L ⊆ Cat_∞` reflects equivalences without any assumption.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

noncomputable section

/-- Given HTT Proposition 5.5.3.13, the codomain fibration of spaces is classified by a functor to
the opposite of `Pr^L` that preserves small colimits, with colimits computed in `(Pr^L)ᵒᵖ`. -/
example (hAdm : AdmitsSmallLimitsOfSize.{0, 2} (prL.{0} : SSet.{2}))
    (hPres : PreservesSmallLimitsOfSize.{0, 2} prL.{0}.ι) :
    ∃ χ : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ largePrLOp.{0},
      ClassifiesCartesianFibration (arrowEndpoint spaces.{0} 1) (χ ≫ largePrLOp.{0}.ι) ∧
        PresheafAmbient.PreservesSmallColimits.{0, 2} χ :=
  ((SmallColimitDescent.universalColimits_tfae_of_prLLimits isPresentableQuasicategory_spaces
    hAdm hPres).out 4 3).1 (by
      intro K _ α h₁ hK
      exact spacesTopos.isColimitDiagram_iff_isCartesianTransformation h₁ hK)

/-- Given HTT Proposition 5.5.3.13, every small cone in `Pr^L` whose image in `Cat_∞` is a limit cone
is a limit cone in `Pr^L`. -/
example (hAdm : AdmitsSmallLimitsOfSize.{0, 2} (prL.{0} : SSet.{2}))
    (hPres : PreservesSmallLimitsOfSize.{0, 2} prL.{0}.ι) {K : SSet.{2}}
    [FunctorToTypes.Small.{0} K] (q : simplicialLeftCone K ⟶ prL.{0})
    (hq : IsLimitDiagram (q ≫ prL.{0}.ι)) : IsLimitDiagram q :=
  (isLimitDiagram_prL_iff hAdm hPres q).2 hq

/-- An edge of `Pr^L` whose underlying functor is an equivalence of ∞-categories is an equivalence
in `Pr^L`. -/
example (e : (Δ[1] : SSet.{2}) ⟶ prL.{0}) (he : IsEquivalenceEdge (e ≫ prL.{0}.ι)) :
    IsEquivalenceEdge e :=
  isEquivalenceEdge_of_comp_prL_ι e he

end
