module

import HigherToposTheory.Chapter7.PresheafRectificationFullyFaithful
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Examples for HTT Corollary 7.1.4.4 without hypotheses

1. The rectification comparison `Ψ_P` is an equivalence for the three-element chain `Fin 3`, and
   hence fully faithful and essentially surjective on homotopy categories.
2. For the unit interval `I` (compact Hausdorff, hence paracompact Hausdorff), `Sing_I` is an
   equivalence `N(Top°_{/I}) ⟶ Shv(I)` and `N(Top°_{/I})` is an `∞`-topos.
3. The same holds for the real line `ℝ`, which is paracompact (metric) but not compact.
-/

open CategoryTheory HigherToposTheory unitInterval

example : SimplicialMap.IsCategoricalEquivalence (strictPresheafNerveComparison (Fin 3)) :=
  PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison (Fin 3)

example : SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (Fin 3)) ∧
    SimplicialMap.IsEssentiallySurjective (strictPresheafNerveComparison (Fin 3)) :=
  (SimplicialMap.isGeometricEquivalence_iff _).1
    (PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison (Fin 3))

example : SimplicialMap.IsCategoricalEquivalence (singSheafFunctor (TopCat.of I)) :=
  isCategoricalEquivalence_singSheafFunctor_of_paracompact (TopCat.of I)

example : IsInfinityTopos.{0, 1}
    (spacesOverBaseBifibrantNerve (TopCat.of I) (paracompactOpens (TopCat.of I))) :=
  isInfinityTopos_spacesOverBaseBifibrantNerve_of_paracompact (TopCat.of I)

example : IsInfinityTopos.{0, 1}
    (spacesOverBaseBifibrantNerve (TopCat.of ℝ) (paracompactOpens (TopCat.of ℝ))) :=
  isInfinityTopos_spacesOverBaseBifibrantNerve_of_paracompact (TopCat.of ℝ)
