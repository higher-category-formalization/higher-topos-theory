import HigherToposTheory.Chapter2.ArrowBifibrations

/-!
HTT Remark 2.4.7.1 notes that the statement of Corollary 2.4.7.12 makes no mention of
bifibrations. This checks that the types of the Book's 2.4.7.12 declarations do not refer to
`HigherToposTheory.IsBifibration`; bifibrations enter only their proofs.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``HigherToposTheory.isCartesianFibration_arrowTargetPullbackSource,
      ``HigherToposTheory.isCartesianEdge_arrowTargetPullbackSource_iff_isIso,
      ``HigherToposTheory.isCartesianEdge_arrowTargetPullbackSource_iff] do
    let some ci := env.find? n | throwError "missing declaration {n}"
    if ci.type.getUsedConstants.contains ``HigherToposTheory.IsBifibration then
      throwError "the type of {n} mentions IsBifibration"
