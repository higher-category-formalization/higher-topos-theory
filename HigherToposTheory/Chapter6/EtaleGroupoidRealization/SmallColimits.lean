module

public import HigherToposTheory.Chapter6.EtaleColimitEdgeDetection
import HigherToposTheory.Chapter6.EtaleGroupoidRealization.ActualCylinder
import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem

/-! # The small-colimit reduction of HTT 6.3.5.13, pp. 623–626 -/

open CategoryTheory Opposite SSet
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleColimitEdgeDetection

/-- Use full faithfulness from Remark 6.3.5.10 for edge detection and the
étale zeroth leg of the given groupoid realization in step (b″).
Only the sheaf input to Lemma 6.3.5.15 remains. The last conjunct is
Remark 6.3.5.2(c) for small diagrams. -/
public theorem etaleSmallColimits_of_sheafInputs (inp : EtaleSheafInputs.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι ∧
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
      (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2})),
      simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι →
      IsColimitDiagram q₀ →
      ∀ k : K _⦋0⦌,
        (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
          rTopEt.{u}.obj (op ⦋1⦌)) :=
  etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness inp
    ShiftSection.actualGroupoidLeg
    (fun {_} hX ↦ EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor hX)

end HigherToposTheory.EtaleColimitEdgeDetection
