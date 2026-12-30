import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``BirepresentableDiagrams, ``rightAdjointPairing, ``leftAdjointPairing,
    ``mappingSpaceFamily_eq, ``rightAdjointPairing_ι, ``leftAdjointPairing_ι,
    ``IsQuasicategoryLeftAdjoint.areHomotopic_printedYonedaEmbedding,
    ``composeRightAdjoint, ``composeLeftAdjoint, ``restrictBirepresentable,
    ``leftAdjointPairing_restrictBirepresentable,
    ``areHomotopic_rightAdjointPairing_restrictBirepresentable,
    ``IsQuasicategoryLeftAdjoint.areHomotopic_toRepresentablePresheaves,
    ``AdjunctionUnitTransformation.areHomotopic_mappingSpaceDiagram]
