module

import HigherToposTheory

open CategoryTheory Limits HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped SSet.modelCategoryQuillen

universe u

example : List Lean.Name :=
  [``sharpMapOverPullbackEquiv_fst, ``sharpMapOverPullbackEquiv_snd,
    ``comp_sharpMapOverPullbackIso_hom, ``sharpMapOverRestriction_comp,
    ``sharpMapOverRestriction_eq, ``fibration_sharpMapOverRestriction]

-- A root-only caller can fill horns in the literal restriction to chosen strict pullbacks.
example {S T E D : SSet.{u}} (g : T ⟶ S) [Mono g] {p : E ⟶ S} {q : D ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) {n : ℕ} (k : Fin (n + 2)) :
    HasLiftingProperty (horn (n + 1) k).ι
      (sharpMapOverNaturalRestriction hp hq
        (IsPullback.of_hasPullback p g) (IsPullback.of_hasPullback q g)) := by
  have := fibration_sharpMapOverRestriction hp hq
    (IsPullback.of_hasPullback p g) (IsPullback.of_hasPullback q g)
  infer_instance
