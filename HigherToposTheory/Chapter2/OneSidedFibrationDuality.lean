module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import LeanFormalizations.Quasicategories.FibrationDuality
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!

# Duality of left and right fibrations

Simplicial opposition exchanges the left and right horn inclusions. This
exchanges the corresponding right lifting tests and their left orthogonals,
as in HTT Definition 2.0.0.3 and Remark 2.0.0.7.

We use Keima Akasaka's [shared fibration duality](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/FibrationDuality.lean)
through equivalences between the two formulations of the lifting properties.

-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A right fibration lifts against every horn whose omitted face index
is positive (HTT Definition 2.0.0.3). -/
def IsRightFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HasLiftingProperty (horn (n + 1) i).ι p

/-- A left anodyne map has the left lifting property against all left
fibrations (HTT Definition 2.0.0.3). -/
def IsLeftAnodyne {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y), IsLeftFibration p → HasLiftingProperty f p

/-- A right anodyne map has the left lifting property against all right
fibrations (HTT Definition 2.0.0.3). -/
def IsRightAnodyne {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y), IsRightFibration p → HasLiftingProperty f p

open LeanFormalizations.Quasicategories
  (leftFibrations rightFibrations leftHornInclusions rightHornInclusions
   leftAnodyneExtensions rightAnodyneExtensions)

/-- The Book and foundation left fibration predicates express the same horn tests. -/
theorem isLeftFibration_iff_leftFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsLeftFibration p ↔ leftFibrations p := by
  constructor
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    exact h n i hi
  · intro h n i hi
    exact h _ (leftHornInclusions.intro i hi)

/-- The Book and foundation right fibration predicates express the same horn tests. -/
theorem isRightFibration_iff_rightFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsRightFibration p ↔ rightFibrations p := by
  constructor
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    exact h n i hi
  · intro h n i hi
    exact h _ (rightHornInclusions.intro i hi)

/-- The left anodyne predicates are the left orthogonals of the equivalent fibration predicates. -/
theorem isLeftAnodyne_iff_leftAnodyneExtensions {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftAnodyne f ↔ leftAnodyneExtensions f := by
  constructor
  · intro h X Y p hp
    exact h p ((isLeftFibration_iff_leftFibrations p).2 hp)
  · intro h X Y p hp
    exact h p ((isLeftFibration_iff_leftFibrations p).1 hp)

/-- The right anodyne predicates are the left orthogonals of the equivalent fibration predicates. -/
theorem isRightAnodyne_iff_rightAnodyneExtensions {A B : SSet.{u}} (f : A ⟶ B) :
    IsRightAnodyne f ↔ rightAnodyneExtensions f := by
  constructor
  · intro h X Y p hp
    exact h p ((isRightFibration_iff_rightFibrations p).2 hp)
  · intro h X Y p hp
    exact h p ((isRightFibration_iff_rightFibrations p).1 hp)

/-- The opposite of a horn inclusion is the horn inclusion at the reversed
index, using the standard simplex's opposite isomorphism on the codomain. -/
noncomputable def oppositeHornInclusionIso (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk (opFunctor.{u}.map (horn n i).ι) ≅ Arrow.mk (horn.{u} n i.rev).ι :=
  LeanFormalizations.Quasicategories.opHornIso n i

/-- Reversing simplices preserves quasicategories. -/
theorem quasicategory_op {X : SSet.{u}} [X.Quasicategory] : X.op.Quasicategory :=
  LeanFormalizations.Quasicategories.quasicategory_op

/-- Simplicial opposition exchanges left fibrations and right fibrations
(HTT Remark 2.0.0.7). -/
theorem isLeftFibration_iff_op_isRightFibration {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsLeftFibration p ↔ IsRightFibration (opFunctor.map p) :=
  (isLeftFibration_iff_leftFibrations p).trans
    ((LeanFormalizations.Quasicategories.leftFibrations_iff_op_rightFibrations p).trans
      (isRightFibration_iff_rightFibrations _).symm)

/-- Right fibrations are exactly the maps whose simplicial opposites are left fibrations. -/
theorem isRightFibration_iff_op_isLeftFibration {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsRightFibration p ↔ IsLeftFibration (opFunctor.map p) :=
  (isRightFibration_iff_rightFibrations p).trans
    ((LeanFormalizations.Quasicategories.rightFibrations_iff_op_leftFibrations p).trans
      (isLeftFibration_iff_leftFibrations _).symm)

/-- Simplicial opposition sends a right fibration to a left fibration. -/
theorem isLeftFibration_op_of_isRightFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (h : IsRightFibration p) : IsLeftFibration (opFunctor.map p) :=
  (isRightFibration_iff_op_isLeftFibration p).1 h

/-- Simplicial opposition exchanges left and right anodyne maps
(HTT Remark 2.0.0.7). -/
theorem isLeftAnodyne_iff_op_isRightAnodyne {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftAnodyne f ↔ IsRightAnodyne (opFunctor.map f) :=
  (isLeftAnodyne_iff_leftAnodyneExtensions f).trans
    ((LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions f).trans
      (isRightAnodyne_iff_rightAnodyneExtensions _).symm)

end HigherToposTheory
