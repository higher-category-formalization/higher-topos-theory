module

import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Limits and `κ`-filtered colimits

The commutation of limits with `κ`-filtered colimits used in step (2) of the proof of HTT
Corollary A.3.6.18 (printed p. 905): in the category of types, which is locally
`ℵ₀`-presentable, binary products commute with filtered colimits. The limit over the discrete
category on `Bool` is a binary product.
-/

open CategoryTheory Limits Cardinal

namespace HigherToposTheory.Examples.HomotopyLimitFilteredColimits

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Binary products of types preserve `ℵ₀`-filtered colimits. -/
example (J : Type) [SmallCategory J] [IsCardinalFiltered J Cardinal.aleph0.{0}] :
    PreservesColimitsOfShape J (lim : (Discrete Bool ⥤ Type) ⥤ Type) :=
  preservesColimitsOfShape_lim_of_isCardinalFiltered Cardinal.aleph0.{0}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance) J

/-- Concretely, for the filtered category `ℕ`: the colimit of the binary products of an
`ℕ`-indexed diagram of pairs of types is the binary product of the colimits. -/
example (X : ℕ ⥤ Discrete Bool ⥤ Type) (c : Cocone X) (hc : IsColimit c) :
    Nonempty (IsColimit (lim.mapCocone c)) := by
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff.{0} ℕ).2 inferInstance
  have := preservesColimitsOfShape_lim_of_isCardinalFiltered (M := Type) Cardinal.aleph0.{0}
    ((hasCardinalLT_aleph0_iff (Arrow (Discrete Bool))).2 inferInstance) ℕ
  exact ⟨isColimitOfPreserves lim hc⟩

end HigherToposTheory.Examples.HomotopyLimitFilteredColimits
