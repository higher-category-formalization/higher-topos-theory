module

import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter4.GeometricUniverseLift

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev V := SSet.uliftFunctor.{u+2,u+1}
private abbrev N := simplicialNerveFunctor.{u}

/-- Coherent compatibility of a strict nerve Hom diagram with value lift.
The enriched category on the right is the actual widened category. -/
def StrictNerveValueLiftCoherence : Prop :=
  ∀ (B : SmallSimplicialCategory.{u}) (a : B) (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex),
    AreHomotopic
      (V.map (SSet.opFunctor.map (coherentYonedaLiftNerveIso B).hom) ≫
        strictNerveRepresentable (coherentYonedaLiftObject a)
          (fun x ↦ (kanComplex_ulift_iff _).2 (h x.down)))
      (V.map ((liftedOpposite (N.obj B)).inv ≫ strictNerveRepresentable a h) ≫
        spacesValueUniverseLift)

end
end HigherToposTheory.PresentableRepresentability
