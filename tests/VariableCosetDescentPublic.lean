import HigherToposTheory

/-- The production umbrella exports the variable-coefficient descent constructions. -/
example : List Lean.Name := [
  ``HigherToposTheory.VariableCosetDescent.Lifts,
  ``HigherToposTheory.VariableCosetDescent.restrict,
  ``HigherToposTheory.VariableCosetDescent.sectionEquivalence,
  ``HigherToposTheory.VariableCosetDescent.embedKernel_label,
  ``HigherToposTheory.VariableCosetDescent.kernel_restriction,
  ``HigherToposTheory.VariableCosetDescent.transport_vertical,
  ``HigherToposTheory.VariableCosetDescent.mixed_image,
  ``HigherToposTheory.VariableCosetDescent.transport_id,
  ``HigherToposTheory.VariableCosetDescent.transport_comp,
  ``HigherToposTheory.VariableCosetDescent.glue,
  ``HigherToposTheory.VariableCosetDescent.glue_extracted,
  ``HigherToposTheory.VariableCosetDescent.glue_on_fiber,
  ``HigherToposTheory.VariableCosetDescent.glue_transport
]
