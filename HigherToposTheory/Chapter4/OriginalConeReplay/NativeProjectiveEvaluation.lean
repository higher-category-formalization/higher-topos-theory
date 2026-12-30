module

import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalDiagramModels
import all HigherToposTheory.Chapter4.OriginalConeReplay.ReplacementHomData
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import all HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O)

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) originalDiagramsKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) originalDiagramsKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance originalDiagramsKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable (B I : SmallSimplicialCategory.{u})

local notation "Psh" => StrictEnrichedCocone.Presheaves
local notation "D" => EnrichedFunctorCategory SSet I (Psh B)

local instance originalCoefficientModel : ModelCategory (Psh B) := (coefficientProjectiveModel B).model
local instance originalCoefficientPresentable : IsLocallyPresentable.{u} (Psh B) := presentableNativePresheaves B

theorem nativeModel_projectiveFibrant_components {Y : D}
    (hy : letI := (nativeProjectiveDiagrams B I).model; IsFibrant Y) (i : I) :
    IsFibrant (Y.toEnrichedFunctor.obj i) := by
  let := (nativeProjectiveDiagrams B I).model
  let T := nativePresheafTensors B
  let (Z : Psh B) : (eCoyoneda SSet.{u} Z).IsRightAdjoint := (T.tensorParameterAdjunction Z).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{u} (Psh B) := ⟨fun _ ↦ {}⟩
  let := evaluation_preservesLimitsOfShape (V := SSet.{u}) (A := Psh B) (J := Discrete PEmpty.{1}) i
  let hi := IsTerminal.isTerminalObj (evaluation (V := SSet.{u}) (A := Psh B) i) _ terminalIsTerminal
  have hf := (fibration_iff _).1
    ((isFibrant_iff_of_isTerminal (terminal.from Y) terminalIsTerminal).1 hy)
  have hp : EnrichedFunctorCategory.projectiveFibrations (V := SSet.{u}) (C := I) (A := Psh B)
      (terminal.from Y) := (nativeProjectiveDiagrams B I).fibrations_eq ▸ hf
  exact (isFibrant_iff_of_isTerminal _ hi).2 ((fibration_iff _).2 (hp i))

end

end HigherToposTheory.StrictSimplicialDiagrams
