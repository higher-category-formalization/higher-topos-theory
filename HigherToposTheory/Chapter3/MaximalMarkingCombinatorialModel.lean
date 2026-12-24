module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MaximalMarkingQuillenEquivalence
import all HigherToposTheory.Chapter3.CartesianModelRecognition
import all HigherToposTheory.Chapter3.MarkedCartesianModel
import all HigherToposTheory.Chapter3.MaximalMarkingQuillenEquivalence
public import HigherToposTheory.Chapter1.AccessibleSubcategories
import all HigherToposTheory.Chapter1.AccessibleSmithRecognition
import HigherToposTheory.Chapter1.AccessibleSubcategoryInverseImage
import HigherToposTheory.Chapter1.PresentableArrowCategories
import HigherToposTheory.Chapter3.CartesianEquivalenceSaturation
import all HigherToposTheory.Chapter3.MarkedPresentability
import HigherToposTheory.Chapter3.SharpRightAnodyne
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# The left proper combinatorial maximal-marking model

[HTT Proposition 3.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=182)
(April 2017, printed pp. 164–165). The localized marked slice has the
underlying monomorphism cofibrations and tests weak equivalences after
maximally marking the original source and target.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

private theorem maximalMarkingPreservesColimits (S : SSet.{u}) :
    PreservesColimits (forgetOver S ⋙ sharpOver S) := by
  let : (forgetOver S).IsLeftAdjoint := (sharpOverAdjunction S).isLeftAdjoint
  let : (sharpOver S).IsLeftAdjoint :=
    (Over.postAdjunctionLeft (X := S) sharpCoreAdjunction).isLeftAdjoint
  infer_instance

/-- The exact weak class tested by maximal marking is accessible in the arrow
category of the original marked slice. -/
theorem isAccessibleSubcategory_maximalMarkingEquivalences (S : SSet.{u}) :
    IsAccessibleSubcategory.{u} (fun A : Arrow (MarkedSSetOver S) ↦
      maximalMarkingEquivalences S A.hom) := by
  let Q := forgetOver S ⋙ sharpOver S
  let : PreservesColimits Q := maximalMarkingPreservesColimits S
  let : IsLocallyPresentable.{u} (MarkedSSetOver S) := isLocallyPresentable_over (sharp.obj S)
  let : IsLocallyPresentable.{u} (Arrow (MarkedSSetOver S)) := isLocallyPresentable_arrow _
  obtain ⟨κ, hκ, hW⟩ := isAccessibleSubcategory_cartesianEquivalences S
  let : Q.IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : Q.mapArrow.IsCardinalAccessible κ := mapArrow_isCardinalAccessible Q κ
  refine ⟨κ, hκ, ?_⟩
  unfold maximalMarkingEquivalences
  exact hW.inverseImage Q.mapArrow

/-- Maximal marking detects the weak equivalence on the actual pushout leg
along an original marked cofibration. -/
theorem maximalMarkingEquivalences_of_isPushout_of_cofibration {S : SSet.{u}}
    {A B C D : MarkedSSetOver S} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (sq : IsPushout i j k l) (hi : cofibrationsOver S i) (hj : maximalMarkingEquivalences S j) :
    maximalMarkingEquivalences S k := by
  let Q := forgetOver S ⋙ sharpOver S
  let : PreservesColimits Q := maximalMarkingPreservesColimits S
  unfold maximalMarkingEquivalences at hj ⊢
  exact isCartesianEquivalence_of_isPushout_of_cofibration (sq.map Q) hi hj

/-- **HTT Proposition 3.1.5.2.** The actual maximal-marking model structure is
left proper and locally presentable, with small generators for cofibrations and
trivial cofibrations. Its fibrations are the right lifting class of the
intersection of the two printed classes. -/
theorem exists_leftProperCombinatorialMaximalMarkingModel (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsLeftProper (MarkedSSetOver S) ∧ IsLocallyPresentable.{u} (MarkedSSetOver S) ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ maximalMarkingEquivalences S).rlp ∧
      (∃ (I : MorphismProperty (MarkedSSetOver S)) (_ : IsSmall.{u} I),
        HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = weakSaturation.{u} I) ∧
      ∃ (J : MorphismProperty (MarkedSSetOver S)) (_ : IsSmall.{u} J),
        trivialCofibrations (MarkedSSetOver S) = weakSaturation.{u} J := by
  let I := sliceCofibrationGenerators S
  let W := maximalMarkingEquivalences S
  let hPresentable : IsLocallyPresentable.{u} (MarkedSSetOver S) :=
    isLocallyPresentable_over (sharp.obj S)
  obtain ⟨M₂, _, hC, hW, _, _, _, _⟩ := exists_maximalMarkingQuillenEquivalence S
  let := M₂
  have hI : weakSaturation.{u} I = cofibrationsOver S := weakSaturation_sliceCofibrationGenerators S
  let : W.HasTwoOutOfThreeProperty := by
    change (maximalMarkingEquivalences S).HasTwoOutOfThreeProperty
    rw [← hW]
    infer_instance
  let : IsWeaklySaturated.{u} (weakSaturation.{u} I ⊓ W) := by
    rw [hI, show W = maximalMarkingEquivalences S from rfl, ← hC, ← hW,
      ← trivialCofibrations, ← fibrations_llp]
    infer_instance
  have hP : W.IsStableUnderCobaseChangeAgainst (weakSaturation.{u} I) := by
    rw [hI]
    constructor
    intro A B i hi
    constructor
    intro _ _ _ k j sq hj
    exact maximalMarkingEquivalences_of_isPushout_of_cofibration sq hi hj
  have hIR : I.rlp ≤ W := by
    rw [← rlp_weakSaturation, hI, show W = maximalMarkingEquivalences S from rfl,
      ← hC, ← hW, cofibrations_rlp]
    exact trivialFibrations_sub_weakEquivalences _
  obtain ⟨M, hProper, hC', hW', hF', hJ⟩ :=
    exists_leftProper_combinatorialModelCategory_of_accessible W I
      (isAccessibleSubcategory_maximalMarkingEquivalences S) hP hIR
  rw [hI] at hF'
  exact ⟨M, hProper, hPresentable, hC'.trans hI, hW', hF', ⟨I, inferInstance, hC'⟩, hJ⟩

end

end HigherToposTheory.MarkedSSet
