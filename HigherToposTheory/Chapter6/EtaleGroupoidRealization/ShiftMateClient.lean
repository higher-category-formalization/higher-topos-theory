module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ActualShift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EtaleRestriction
import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FinalLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReindexZero
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RestrictionComp
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DescendSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EtaleBicart
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLimit

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RealizationCone
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter6.FilteredRTopLimits
import HigherToposTheory.Chapter6.LTopEtaleDuality

/-!
HTT 6.3.5.13 (b″), p. 625. Restrict the cone classifier to the original
simplicial index and identify evaluation at [0] with the given augmentation.
The terminal shift convention follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification ProperGeometricMorphisms CartesianSections
open PresentableSectionLocalization
set_option backward.isDefEq.respectTransparency false

open AugmentedParallelPair PointwiseKanExtension

/-- Apply the groupoid case to the given augmentation. Only the actual
base-change mate for the shift, and separately the resolution, remain. -/
private theorem coequalizerOfShiftMate
    (hm : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        EtaleShiftComparison X q hq)
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  refine etaleCoequalizerLeg_of_etaleGroupoidRealizations hRes ?_ hU hEt
  intro X V hX hV
  refine actualShift ?_ X V hX hV
  intro Y hY Z q hq hclass one hpoint
  refine etaleRestrictionOfBaseChange Y hY q hq one hpoint ?_ hclass
  intro e he
  apply baseChange_of_shiftMate q e hq
  intro H h h₀ hv
  exact ⟨_, _, _, _, hm Y hY q hq hclass e he H h h₀ hv⟩

end HigherToposTheory.ShiftSection
