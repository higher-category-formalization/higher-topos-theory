module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeNativeReceiver
import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeComparisonProvider
import all Examples.MovingOriginalMarkedProbeRefinement
import Lean.Elab.Command

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.HoyoisEquivalenceRecognition

namespace HigherToposTheory.HoyoisEquivalenceRecognition

/-- The authored unconditional producer supplies the original native source input. -/
example {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (K : KanCat.{u}) :
    NativePrismSphereColimitProvider (J := J) (X := X) K :=
  nativePrismSphereColimit_of_originalMarkedProbe K fun {_} v n =>
    nonempty_originalMarkedProbeComparison K v n

example : List Lean.Name := [``moving_originalProbeRefinement_points]

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? ``HigherToposTheory.VerdierClasses.quotientSpherePoint
    | throwError "The canonical quotient sphere point is absent"
  unless env.header.moduleNames[idx.toNat]! == `HigherToposTheory.Chapter7.VerdierSphereClasses do
    throwError "The quotient sphere point must come from Book VerdierSphereClasses"
  if env.header.moduleNames.contains `VerdierPointedClasses then
    throwError "The legacy sphere provider was imported"
  unless env.header.moduleNames.contains `Examples.MovingOriginalMarkedProbeRefinement do
    throwError "The authored moving fixture was not loaded with the source join"

end HigherToposTheory.HoyoisEquivalenceRecognition
