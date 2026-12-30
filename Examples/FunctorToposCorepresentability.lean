module

import HigherToposTheory.Chapter6.FunctorToposCorepresentability

/-!
# Examples and refutation witnesses for HTT Remark 6.3.4.10

1. **Concrete refutation of the literal printed corepresenter `Fun(C, X)` (`V = {0, 1 < 2}`).**
   On the 3-element cospan poset `CospanPoset.{0}` (`V = {0, 1 < 2}`), `card_orderHom_self` gives
   `11` order-preserving endomorphisms `V → V` while `card_orderHom_op` gives `9` order-preserving
   maps `V → Vᵒᵖ`. For the genuine ∞-topoi `X = spaces.{0}`, `C = cospanNerve.{0}`, and
   `Y = functorTopos spaces.{0} cospanNerve.{0}` (`isInfinityTopos_functorTopos_cospan`), the
   evaluation family `functorToposOpEvalAlg` is a categorical equivalence
   (`categoricalEquivalences_functorToposOpEvalAlg_cospanOp`), yielding `π₀` bijections of
   cardinalities `11` (`natCard_piZero_printedCorep_cospan`) vs `9`
   (`natCard_piZero_thetaEval_cospan`). This witnesses the failure of printed `Fun(C, X)`
   corepresentability in `KanHomotopyCategory` (`not_iso_printedCorep_thetaEval_cospan`), as a
   simplicial homotopy equivalence (`not_hasSimplicialHomotopyInverse_printedCorep_cospan`), as a
   covariant equivalence of left fibrations (`not_leftFibrationCovariantZigzag_printedCorep_cospan`),
   and in its universally quantified form (`not_printed_remark_6_3_4_10_corepresentability`).

2. **Positive witness 1 (corrected `Fun(Cᵒᵖ, X)` corepresentability on the exact counterexample
   shape `C = cospanNerve.{0}` and on `C = Δ[1]`).**
   Replacing `Fun(C, X)` by `Fun(Cᵒᵖ, X)` (`functorToposOp`) repairs the variance on the exact
   non-discrete shape `C = cospanNerve.{0}` where printed `Fun(C, X)` fails:
   `exists_functorToposOpRightMate` and `hasSimplicialHomotopyInverse_thetaCorepComparison` produce
   a simplicial homotopy equivalence on mapping Kan complexes at `Y = cospanFunctorToposObj.{0}`,
   and `leftFibrationCovariantZigzag_functorToposOp_theta` gives the covariant equivalence of left
   fibrations over `rTop.{0}`. The same holds for the non-trivial functor ∞-topos
   `X = functorToposOp spaces.{0} (Δ[1] : SSet.{0})` and `C = Δ[1]`.

3. **Positive witness 2 (small-limit preservation of `θ_X : RTop → Cat̂_∞`).**
   `preservesSmallLimits_theta` holds for `X = spaces.{0}` and for the non-trivial functor ∞-topos
   `X = functorToposOp spaces.{0} cospanNerve.{0}`, and
   `hasSimplicialHomotopyInverse_sectionRestriction_theta_of_isLimitDiagram` verifies the
   section-restriction homotopy equivalence for any limit diagram in `rTop.{0}`.
-/

open CategoryTheory EnrichedCategory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorToposCorepresentability
open HigherToposTheory.ProperGeometricMorphisms (rTop toposVertex)
open HigherToposTheory.RTopPullbacks (rTopSimplicial)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace HigherToposTheoryExamples.FunctorToposCorepresentability

noncomputable section

/-! ### 1. Concrete refutation witness for printed `Fun(C, X)` on `V = {0, 1 < 2}` -/

example :
    Nat.card (FunctorToposCorepresentability.CospanPoset.{0} →o
      FunctorToposCorepresentability.CospanPoset.{0}) = 11 ∧
    Nat.card (FunctorToposCorepresentability.CospanPoset.{0} →o
      OrderDual FunctorToposCorepresentability.CospanPoset.{0}) = 9 ∧
    IsInfinityTopos.{0, 1} (functorTopos spaces.{0} cospanNerve.{0}) ∧
    SSet.categoricalEquivalences
      (functorToposOpEvalAlg isInfinityTopos_spaces.{0} cospanOpNerve.{0}) ∧
    Nat.card (π₀ (cospanFunctorToposObj.{0} ⟶[SSet.{2}] cospanFunctorToposObj.{0})) = 11 ∧
    Nat.card (π₀ (smallCatObj cospanNerve.{0} ⟶[SSet.{2}]
      thetaSimplicialObj spaces.{0} cospanFunctorToposObj.{0})) = 9 :=
  ⟨FunctorToposCorepresentability.CospanPoset.card_orderHom_self,
   FunctorToposCorepresentability.CospanPoset.card_orderHom_op,
   isInfinityTopos_functorTopos_cospan.{0},
   categoricalEquivalences_functorToposOpEvalAlg_cospanOp.{0},
   natCard_piZero_printedCorep_cospan.{0},
   natCard_piZero_thetaEval_cospan.{0}⟩

example :
    IsEmpty (LeanFormalizations.Quasicategories.toKanHomotopyCategory.obj
        (cospanFunctorToposObj.{0} ⟶[SSet.{2}] cospanFunctorToposObj.{0}) ≅
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.obj
        (smallCatObj cospanNerve.{0} ⟶[SSet.{2}]
          thetaSimplicialObj spaces.{0} cospanFunctorToposObj.{0})) ∧
    (∀ f : (cospanFunctorToposObj.{0} ⟶[SSet.{2}] cospanFunctorToposObj.{0}) ⟶
        (smallCatObj cospanNerve.{0} ⟶[SSet.{2}]
          thetaSimplicialObj spaces.{0} cospanFunctorToposObj.{0}),
      ¬ HasSimplicialHomotopyInverse f) ∧
    ¬ LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (toposVertex isInfinityTopos_functorTopos_cospan.{0}) :
            (Δ[0] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}))))
        (Over.mk (pullback.snd
          (simplicialUndercategoryProjection
            (SSet.const (catInfinity.vertexEquiv.{1}.symm (smallCatObj cospanNerve.{0})) :
              (Δ[0] : SSet.{2}) ⟶ largeCatInfinity.{0}))
          (theta spaces.{0}))) ∧
    ¬ (∀ (X : SSet.{1}) (hX : IsInfinityTopos.{0, 1} X)
        (C : SSet.{0}) [C.Quasicategory]
        (hCX : IsInfinityTopos.{0, 1} (functorTopos X C)),
        letI : X.Quasicategory := hX.quasicategory
        LeftFibrationCovariantZigzag
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (toposVertex hCX) : (Δ[0] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}))))
          (Over.mk (pullback.snd
            (simplicialUndercategoryProjection
              (SSet.const (catInfinity.vertexEquiv.{1}.symm (smallCatObj C)) :
                (Δ[0] : SSet.{2}) ⟶ largeCatInfinity.{0}))
            (theta X)))) :=
  ⟨not_iso_printedCorep_thetaEval_cospan.{0},
   not_hasSimplicialHomotopyInverse_printedCorep_cospan.{0},
   not_leftFibrationCovariantZigzag_printedCorep_cospan.{0},
   not_printed_remark_6_3_4_10_corepresentability.{0}⟩

/-! ### 2. Positive witness: corrected `Fun(Cᵒᵖ, X)` corepresentability on non-discrete `C` -/

example :
    (∃ r : (SSet.uliftFunctor.{1, 0}).obj cospanNerve.{0} ⟶
        (ClosedComplementSubtopos.geometricMorphisms spaces.{0}
          (functorToposOp spaces.{0} cospanNerve.{0}) : SSet.{1}),
      HasSimplicialHomotopyInverse
        (thetaCorepComparison isInfinityTopos_spaces.{0} cospanNerve.{0} r
          cospanFunctorToposObj.{0})) ∧
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (toposVertex (isInfinityTopos_functorToposOp
            isInfinityTopos_spaces.{0} cospanNerve.{0})) :
          (Δ[0] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}))))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{1}.symm (smallCatObj cospanNerve.{0})) :
            (Δ[0] : SSet.{2}) ⟶ largeCatInfinity.{0}))
        (theta spaces.{0}))) := by
  obtain ⟨r, hr⟩ := exists_functorToposOpRightMate isInfinityTopos_spaces.{0} cospanNerve.{0}
  exact ⟨⟨r, hasSimplicialHomotopyInverse_thetaCorepComparison isInfinityTopos_spaces.{0}
      cospanNerve.{0} r hr cospanFunctorToposObj.{0}⟩,
    leftFibrationCovariantZigzag_functorToposOp_theta isInfinityTopos_spaces.{0} cospanNerve.{0}⟩

example :
    let hArrow : IsInfinityTopos.{0, 1} (functorToposOp spaces.{0} (Δ[1] : SSet.{0})) :=
      isInfinityTopos_functorToposOp isInfinityTopos_spaces.{0} (Δ[1] : SSet.{0})
    letI : (functorToposOp spaces.{0} (Δ[1] : SSet.{0})).Quasicategory := hArrow.quasicategory
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (toposVertex (isInfinityTopos_functorToposOp hArrow (Δ[1] : SSet.{0}))) :
          (Δ[0] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}))))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{1}.symm (smallCatObj (Δ[1] : SSet.{0}))) :
            (Δ[0] : SSet.{2}) ⟶ largeCatInfinity.{0}))
        (theta (functorToposOp spaces.{0} (Δ[1] : SSet.{0}))))) := by
  let hArrow : IsInfinityTopos.{0, 1} (functorToposOp spaces.{0} (Δ[1] : SSet.{0})) :=
    isInfinityTopos_functorToposOp isInfinityTopos_spaces.{0} (Δ[1] : SSet.{0})
  exact leftFibrationCovariantZigzag_functorToposOp_theta hArrow (Δ[1] : SSet.{0})

/-! ### 3. Positive witness: small-limit preservation of `θ_X : RTop → Cat̂_∞` -/

example :
    PreservesSmallLimitsOfSize.{0, 2} (theta spaces.{0}) ∧
    (let hFun : IsInfinityTopos.{0, 1} (functorToposOp spaces.{0} cospanNerve.{0}) :=
       isInfinityTopos_functorToposOp isInfinityTopos_spaces.{0} cospanNerve.{0}
     letI : (functorToposOp spaces.{0} cospanNerve.{0}).Quasicategory := hFun.quasicategory
     PreservesSmallLimitsOfSize.{0, 2} (theta (functorToposOp spaces.{0} cospanNerve.{0}))) :=
  ⟨preservesSmallLimits_theta isInfinityTopos_spaces.{0},
   preservesSmallLimits_theta
     (isInfinityTopos_functorToposOp isInfinityTopos_spaces.{0} cospanNerve.{0})⟩

example {K : SSet.{2}} (q : simplicialLeftCone K ⟶ (rTop.{0} : SSet.{2})) (hq : IsLimitDiagram q) :
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.sectionSpaceRestriction
        (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{1}.symm (smallCatObj cospanNerve.{0})) :
            (Δ[0] : SSet.{2}) ⟶ largeCatInfinity.{0}))
        (q ≫ theta spaces.{0})) :=
  hasSimplicialHomotopyInverse_sectionRestriction_theta_of_isLimitDiagram
    isInfinityTopos_spaces.{0} cospanNerve.{0} q hq

end

end HigherToposTheoryExamples.FunctorToposCorepresentability
