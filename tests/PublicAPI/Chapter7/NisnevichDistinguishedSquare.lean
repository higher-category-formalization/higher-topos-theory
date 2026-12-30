module

import HigherToposTheory

/-!
Public API check for `HigherToposTheory.Chapter7.NisnevichDistinguishedSquare` (HTT Remark 7.2.4.22).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc,
    ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc.base,
    ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc.bot,
    ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc.openSub,
    ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc.pb,
    ``HigherToposTheory.NisnevichDistinguishedSquare.EtaleQc.restrictBase,
    ``HigherToposTheory.NisnevichDistinguishedSquare.coheight_le_topologicalKrullDim,
    ``HigherToposTheory.NisnevichDistinguishedSquare.IsNisnevichDistinguished,
    ``HigherToposTheory.NisnevichDistinguishedSquare.isOpenImmersion_section_of_etale,
    ``HigherToposTheory.NisnevichDistinguishedSquare.exists_nisnevichSquare_of_closed_section,
    ``HigherToposTheory.NisnevichDistinguishedSquare.exists_local_nisnevichSquare_at_component,
    ``HigherToposTheory.NisnevichDistinguishedSquare.shrink_nisnevichSquare_avoiding_closed ]
