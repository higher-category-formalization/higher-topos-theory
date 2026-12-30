module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RealizationCone
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Restriction of Cartesian sections along
the prescribed augmented terminal shift. The shift convention follows
Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification ProperGeometricMorphisms CartesianSections

noncomputable section

private def shiftCone : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2} :=
  augmentedSimplicialObjectConeEquiv _ (SimplicialObjectIn.terminalShift (𝟙 Base))

private theorem shiftCone_vertex :
    shiftCone.app (op ⦋0⦌) (simplicialRightConeVertex Base) = zeroVertex.{u} := by
  unfold simplicialRightConeVertex
  rw [← SSet.yonedaEquiv_comp]
  unfold shiftCone
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ augmentedSimplicialObjectConeEquiv _
    (SimplicialObjectIn.terminalShift (𝟙 Base.{u + 2}))) = _
  rw [augmentedSimplicialObjectConeEquiv_inr, SimplicialObjectIn.terminalShift_augmentationVertex,
    SimplicialObjectIn.yonedaEquiv_degree]
  rfl

private theorem shiftCone_diagram :
    simplicialRightConeDiagram.app Base ≫ shiftCone.{u} = shift :=
  augmentedSimplicialObjectConeEquiv_inl _

/-- Restriction to the shifted diagram is an equivalence for the pullback
of the original fibration along the entire augmented shift. -/
private theorem shiftCone_restriction
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    let j := shiftCone.{u}
    let i := simplicialRightConeDiagram.app Base
    let hp := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q j) hclass.1
    categoricalEquivalences (cartesianSectionsRestriction (pullback.snd q j) hp i) := by
  intro j i hp
  let D : SimplicialObjectIn (rTop.{u} : SSet.{u + 2}) := X ≫ rTopEt.{u}.ι
  let pbar := realizationCone D.terminalShift
  have hlim : IsLimitDiagram (oppositeCoconeDiagram pbar) := (terminalShift_sections X).1
  have hc := markedFaceClassifier (hclass.classifiesLargeCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q j))
  have hw : j ≫ inverseImages X = pbar ≫ catInfinity.oppositeIso.hom := by
    rfl
  rw [hw] at hc
  let N := naturalOver (pullback.snd q j) hp
  have hN := rlp_naturalOver (pullback.snd q j) hp
  obtain ⟨_, e, he⟩ := hc
  have hcl : CartesianFibrationClassifiedBy N pbar :=
    cartesianFibrationClassifiedBy_of_isCartesianEquivalence (p := pbar) e he
  exact categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction N hN hp i
    ((isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar N hN hcl).1 hlim)

end

end HigherToposTheory.ShiftSection
