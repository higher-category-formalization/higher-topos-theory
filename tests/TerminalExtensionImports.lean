module

import HigherToposTheory.Appendix.TerminalExtension

/-! The single module supplies the extension-property definition, lifting equivalence,
and characterizations for an arbitrary terminal object. -/

open HigherToposTheory.TerminalExtension

example : List Lean.Name :=
  [``HasExtensionProperty,
    ``hasExtensionProperty_iff_surjective_precomp,
    ``liftEquivExtension,
    ``hasLiftingProperty_iff_hasExtensionProperty,
    ``hasLiftingProperty_iff_surjective_precomp,
    ``hasLiftingProperty_iff_of_isTerminal]
