module

import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Obstruction

/-! The second projection in HTT Remark 7.2.2.23 cannot be a Grothendieck fibration,
even for the ∞-topos of spaces. The first projection has a different source. -/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeBandFunctor

example : ¬ (relativeBandToBase isInfinityTopos_spaces.{0}).IsFibered := by
  intro h
  exact not_isPreFibered_relativeBandToBase_spaces h.toIsPreFibered
