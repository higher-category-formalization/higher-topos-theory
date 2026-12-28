module

public import HigherToposTheory.Chapter7.CompactArrowCommaYoneda
import all HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
public import HigherToposTheory.Chapter7.CompactArrowCommaDegreeOneHom
import HigherToposTheory.Chapter7.CompactArrowCommaEndpointProduct
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests

/-!
# The literal Yoneda representative of compact comma degree one

The native relative Hom over the product of the original endpoint
representatives supplies the degree-one Yoneda comparison over the
original parameter topos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual degree-one compact comma core has a final arrow. Its
endpoint pair is pulled back along the product of the two original
degree-zero representatives. -/
theorem exists_isFinal_compactArrowCommaDegreeOne
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ e : ((compactArrowCommaDegrees hY F).obj (op ⦋1⦌)).left _⦋0⦌,
      IsFinal ((compactArrowCommaDegrees hY F).obj (op ⦋1⦌)).left e := by
  obtain ⟨_, _, _, _, _, _, _, _, z, hz, _, _⟩ :=
    exists_compactArrowCommaCore_dependentProductRepresentative hY F
  let q := compactArrowCommaCoreBase F
  let hq := (isRightFibration_iff_rightFibrations q).1 (isRightFibration_compactArrowCommaCoreBase hY F)
  let : InnerFibration q := ((isRightFibration_iff_rightFibrations q).2 hq).innerFibration
  let : (compactArrowCommaCore F).Quasicategory := quasicategory_of_innerFibration q
  have hPoint := (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative q hq z).1 hz
  obtain ⟨W, m, hm, hmY⟩ := exists_compactCommaEndpointProductChart hY q hq z hPoint
  have h₁ : m ≫ pullback.snd q q ≫ q = sliceProj W := by
    exact (congrArg (m ≫ ·) (pullback.condition (f := q) (g := q))).symm.trans hmY
  let s : Over.mk (sliceProj W) ⟶ Over.mk q := Over.homMk (m ≫ pullback.fst q q)
    ((Category.assoc _ _ _).trans hmY)
  let t : Over.mk (sliceProj W) ⟶ Over.mk q := Over.homMk (m ≫ pullback.snd q q)
    ((Category.assoc _ _ _).trans h₁)
  let D := originalFixedEndpointFamily hY F W s.left t.left
  let hD := rightFibrations_originalFixedEndpointFamily hY F W s t
  obtain ⟨_, _, _, _, _, _, _, e, _, _, _, he, _⟩ := exists_finalCompactProbeCounitAndComparison hY s t hD
  obtain ⟨f, hf, _⟩ := exists_compactCommaDegreeOneEndpointPullback hY F s t m rfl rfl hm
  let p := compactArrowPointCommaBase Y F
  let R := relativeDiagramCoreBase p (Δ[1] : SSet.{u + 1})
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration D.hom := ((isRightFibration_iff_rightFibrations D.hom).2 hD).innerFibration
  let : D.left.Quasicategory := quasicategory_of_innerFibration D.hom
  let : InnerFibration R := (isRightFibration_relativeDiagramCoreBase hp (Δ[1] : SSet.{u + 1})).innerFibration
  let : (relativeDiagramCore p (Δ[1] : SSet.{u + 1})).Quasicategory := quasicategory_of_innerFibration R
  exact ⟨f.app (op ⦋0⦌) e, (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hf e).1 he⟩

/-- The literal original degree-one projection has a printed Yoneda
representative over the lifted opposite parameter topos. -/
theorem hasPrintedYonedaRepresentative_compactArrowCommaDegreeOne
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) :
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj (op ⦋1⦌)) := by
  obtain ⟨e, he⟩ := exists_isFinal_compactArrowCommaDegreeOne hY F
  let p := ((compactArrowCommaDegrees hY F).obj (op ⦋1⦌)).hom
  let hp := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_relativeDiagramCoreBase (isCartesianFibration_compactArrowPointCommaBase hY F) Δ[1])
  let : InnerFibration p := ((isRightFibration_iff_rightFibrations p).2 hp).innerFibration
  let : ((compactArrowCommaDegrees hY F).obj (op ⦋1⦌)).left.Quasicategory :=
    quasicategory_of_innerFibration p
  have h := (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p hp e).1 he
  let m := rightFibrationSliceRepresentative p hp e
  have hSections : RightFibrationSectionEquivalence m :=
    ((rightFibrationPointwiseEquivalence_tfae m (rightFibrations_leftJoinExtensionsProjection _) hp).out 1 3).1 h
  exact ⟨p.app (op ⦋0⦌) e, printedYonedaZigzag_of_rightFibrationSliceRepresentative p hp e hSections⟩

end
end HigherToposTheory
