module

import HigherToposTheory.Chapter3.EnrichedKanProbeCounterexample

open CategoryTheory HigherToposTheory.EnrichedKanProbeCounterexample

namespace Examples.EnrichedKanProbeCounterexample

example : idExtensionTest (⊤ : MorphismProperty (Type 0)) emptyToPoint :=
  directions_separated.1

example : ¬ idExtensionTest (MorphismProperty.isomorphisms (Type 0)) (probed PUnit) :=
  single_noncofibrant_probe_fails

example (X : Type) (h : IsIso (↾PEmpty.elim : (PEmpty : Type) ⟶ X)) :
    idExtensionTest (MorphismProperty.isomorphisms (Type 0)) (probed X) :=
  any_cofibrant_probe_passes X h

example : idExtensionTest (MorphismProperty.isomorphisms (Type 0)) (probed PEmpty) :=
  empty_probe_passes

end Examples.EnrichedKanProbeCounterexample
