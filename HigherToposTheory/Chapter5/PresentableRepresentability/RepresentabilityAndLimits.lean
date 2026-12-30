module

import all HigherToposTheory.Chapter5.PresentableRepresentability.LimitValueLift
public import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
public import HigherToposTheory.Chapter5.YonedaValueUniverse
import HigherToposTheory.Chapter6.UniversalColimits

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+2,u+1}

/-- The given functor is equivalent to the Yoneda functor of an actual object.
Both classifiers are read in the common value universe. -/
@[expose] def IsRepresented {C : SSet.{u+1}} (f : C.op ⟶ spaces.{u}) : Prop :=
  ∃ x : C _⦋0⦌, AreHomotopic ((SSet.uliftFunctor.{u+2,u+1}).map f ≫ spacesValueUniverseLift)
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : C.op _⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
/-- The forward implication of HTT 5.5.2.2, for any original quasicategory. -/
theorem IsRepresented.preservesSmallLimits {C : SSet.{u+1}} [C.Quasicategory]
    {f : C.op ⟶ spaces.{u}} (hf : IsRepresented f) : PreservesSmallLimits.{u} f := by
  obtain ⟨x, hx⟩ := hf
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  intro K _ q hq
  let r := (printedYonedaLiftedConeIso K).inv ≫ U.map q
  have hr : IsLimitDiagram r := isLimitDiagram_printedYonedaLiftedCone q hq
  have hg := isLimitDiagram_comp_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x) r hr
  have hh := (isLimitDiagram_iff_of_areHomotopic (hx.comp_left r)).2 hg
  apply (isLimitDiagram_enlargedCone_iff (q ≫ f)).1
  change IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ U.map (q ≫ f) ≫ spacesValueUniverseLift)
  simpa only [r, Functor.map_comp, Category.assoc] using hh

end
end HigherToposTheory.PresentableRepresentability
