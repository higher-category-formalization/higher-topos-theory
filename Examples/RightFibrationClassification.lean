module

import HigherToposTheory.Chapter3.RightFibrationClassification
import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-! HTT Proposition 3.3.2.5 on a moving right fibration: the opposite of the
relative nerve of the two-valued diagram `Point → Two` over `Δ¹`. Its fibers
over the two vertices are a point and a two-point space. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RightFibrationClassificationExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem family_kan (i : Fin 2) : (family.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const _
  · exact kanComplex_const _

private abbrev p := SSet.opFunctor.map (relativeNerveProjection family)

private theorem p_rightFibration : rightFibrations p :=
  (relativeNerveToCoherentUnstraightening_rightFibrations family family_kan).1

-- The fiber over the last vertex still has the two original values.
example : SSet.op Two ≅ pullback p (ordinaryOppositeNervePoint (1 : Fin 2)) :=
  ordinaryOppositeRelativeNerveFiberIso family 1

-- (1) ⇒ (3): the explicit functor to the opposite of spaces classifies `p`.
example : ClassifiesCartesianFibration p (rightFibrationSpacesDiagram p ≫ spacesOppositeToAmbient) :=
  classifiesCartesianFibration_rightFibrationSpacesDiagram p p_rightFibration

-- (1) ⇒ (2): every classifying functor of `p` factors through the opposite of spaces.
example (χ : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ ambientOppositeCatInfinity.{0})
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ g : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ spaces.{0}.op,
      g ≫ spacesOppositeToAmbient = χ :=
  hχ.exists_factor_spaces_of_rightFibrations p_rightFibration

-- The full equivalence, with the classifying functor supplied by (1) ⇒ (3).
example : List.TFAE
    [rightFibrations p,
      ∀ χ : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ ambientOppositeCatInfinity.{0},
        ClassifiesCartesianFibration p χ →
          ∃ g : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ spaces.{0}.op,
            g ≫ spacesOppositeToAmbient = χ,
      ∃ g : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ spaces.{0}.op,
        ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient)] :=
  rightFibrationClassification_tfae p
    ⟨_, classifiesCartesianFibration_rightFibrationSpacesDiagram p p_rightFibration⟩

-- The unconditional printed form, for `p` as a Cartesian fibration.
example : List.TFAE
    [rightFibrations p,
      ∀ χ : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ ambientOppositeCatInfinity.{0},
        ClassifiesCartesianFibration p χ →
          ∃ g : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ spaces.{0}.op,
            g ≫ spacesOppositeToAmbient = χ,
      ∃ g : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)).op ⟶ spaces.{0}.op,
        ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient)] :=
  rightFibrationClassification_tfae_of_isCartesianFibration p
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
      ((isRightFibration_iff_rightFibrations p).2 p_rightFibration)).1

end

end RightFibrationClassificationExamples
