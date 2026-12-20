module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import Mathlib.Tactic.TFAE

/-!
# Equivalence tests for maps of right fibrations

[HTT Remark 2.2.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=98)
(April 9, 2017, printed p. 80) compares pointwise, contravariant and categorical
equivalence of the same map of right fibrations over any simplicial base.
The contravariant criterion is the weak-equivalence class identified by
`exists_contravariantModelCategory`.
-/

public section

open CategoryTheory MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- A map of right fibrations is a pointwise equivalence exactly when its
original total map is a categorical equivalence. -/
theorem rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
    {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) :
    RightFibrationPointwiseEquivalence f ↔ SimplicialMap.IsCategoricalEquivalence f.left := by
  obtain ⟨R, a, r, t, har, hat, hr, ht, hPoint⟩ :=
    exists_rightFibration_mappingPath_factorization f hp hq
  have har' : a.left ≫ r.left = 𝟙 P.left := congrArg Over.Hom.left har
  have hat' : a.left ≫ t.left = f.left := congrArg Over.Hom.left hat
  have ha : categoricalEquivalences a.left :=
    categoricalEquivalences.of_postcomp _ _ (categoricalEquivalence_of_rlp_monomorphisms hr)
      (har'.symm ▸ categoricalEquivalences.id_mem _)
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences, ← hat', hPoint]
  constructor
  · intro htTriv
    exact categoricalEquivalences.comp_mem _ _ ha (categoricalEquivalence_of_rlp_monomorphisms htTriv)
  · intro hComp
    have htCart : IsCartesianFibration t.left :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge t.left).1
        ((isRightFibration_iff_rightFibrations t.left).2 ht)).1
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨htCart.categoricalFibrations_of_arbitrary_base,
      categoricalEquivalences.of_precomp _ _ ha hComp⟩

/-- HTT Remark 2.2.3.3. The strict vertex-fiber test, the contravariant
weak-equivalence test, and the categorical equivalence test on the total
map agree for right fibrations over an arbitrary simplicial set. -/
theorem rightFibrationEquivalenceTests_tfae
    {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) :
    List.TFAE [RightFibrationPointwiseEquivalence f, contravariantHEquivalences S f,
      SimplicialMap.IsCategoricalEquivalence f.left] := by
  tfae_have 2 ↔ 1 := contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence f hp hq
  tfae_have 1 ↔ 3 := rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence f hp hq
  tfae_finish

end HigherToposTheory
