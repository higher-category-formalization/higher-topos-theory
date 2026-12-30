module

import HigherToposTheory

/-! Root-export check for `HigherToposTheory.Chapter5.CompactlyGeneratedProofErratum`. -/

example : List Lean.Name :=
  [ ``HigherToposTheory.CompactlyGeneratedProofErratum.nerve_exists_isColimit_of_isColimitDiagram
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.admitsPushouts_nerve_of_span
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.admitsKappaSmallCoproducts_nerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isKappaClosed_nerve_of_pushouts_and_coproducts
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isIdempotentComplete_nerve_of_split
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.FinSetCat
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetObj
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetOne
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetTwo
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isKappaClosed_finSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isIdempotentComplete_finSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetCatRex
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.finSetCatRex_carrier
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.natSingletonFunctor
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.natSingletonDiagram
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.hom_finSetTwo_equiv_nat_bool_of_isColimit
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_exists_colimit_natSingletonDiagram
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsColimitsIndexedBy_smallShapes_finSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsColimitsIndexedBy_smallShapes_finSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsSmallColimits_finSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.admitsColimitsIndexedBy_smallShapes_indFinSet
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.admitsSmallColimits_indFinSet
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isKappaCompactlyGenerated_indFinSet
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.indFinSetCompact_isKappaClosed
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.KappaSmallSetCat
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSmallSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSmallSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isKappaClosed_kappaSmallSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.isIdempotentComplete_kappaSmallSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSmallSetCatRex
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSmallSetCatRex_carrier
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaOne
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSingletonFunctor
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.kappaSingletonDiagram
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_exists_colimit_kappaSingletonDiagram
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerve
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsColimitsIndexedBy_smallShapes_kappaSmallSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_admitsSmallColimits_kappaSmallSetNerveULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.PrintedProofFinalSentence
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.PrintedProofFinalSentenceULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_printedProofFinalSentence_aleph0
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_printedProofFinalSentence
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.not_printedProofFinalSentenceULift
  , ``HigherToposTheory.CompactlyGeneratedProofErratum.correctedProofFinalSentence
  ]
