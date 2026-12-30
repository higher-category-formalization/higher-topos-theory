module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import HigherToposTheory.Chapter6.LTopEtaleDuality

/-!
HTT 6.3.5.13 (b″), p. 625. The terminal shift convention and orientation
follow Keima Akasaka, Hub #4060 comment 8021263839. Transport the span of
the original classified square, retaining both triangles in the prism.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification

variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})

/-- The initial vertical leg is the inverse image of the shift at the target of e. -/
private theorem shiftVertEtale :
    SSet.yonedaEquiv (vert 0 ≫ reverseShift (shiftOpSquare X e)) ∈
      lTopEt.{u}.obj (op ⦋1⦌) := by
  change SSet.yonedaEquiv (leftCylinderEndpoint 0 Δ[1] ≫ reverseShift (shiftOpSquare X e)) ∈
    lTopEt.{u}.obj (op ⦋1⦌)
  rw [(shiftPushout_sides X e).2.1]
  let a := SSet.ι₁ ≫ square e ≫ X ≫ rTopEtToLTopEtOp
  have ha : reverseLeg (SSet.ι₁ ≫ square e ≫ X ≫ rTopEt.ι ≫ rTopToLTopOp) =
      reverseLeg (C := (lTopEt.{u} : SSet.{u + 2})) a ≫ lTopEt.ι := by
    rw [← rTopEtToLTopEtOp_comp_ι]
    simp only [a, reverseLeg, Functor.map_comp, Category.assoc,
      (show opFunctor.map (opFunctor.map lTopEt.{u}.ι) ≫
          (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).hom =
        (opFunctorCompOpFunctorIso.app (lTopEt.{u} : SSet.{u + 2})).hom ≫ lTopEt.ι from
          opFunctorCompOpFunctorIso.hom.naturality lTopEt.ι)]
  rw [ha, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (reverseLeg (C := (lTopEt.{u} : SSet.{u + 2})) a)).property

/-- Use the limit premise of EtaleTransportSquare before comparing mates.
The classifier equality concerns the whole original square. -/
private theorem shiftEtaleSpanTransport
    (he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι)))) :
    let s := reverseShift (shiftOpSquare X e)
    ∃ d : EtaleSquareSpanTransport s, IsPushoutSquare d.sq.t' ∧
      s ≫ LTop.ι = reverseShift (C := catInfinity.{u + 1})
        (square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv) := by
  obtain ⟨d⟩ := exists_etaleSquareSpanTransport _ (shiftVertEtale X e)
  exact ⟨d, d.sq.isPushout (shiftPushout X e he), shiftPushout_classifier X e⟩

end HigherToposTheory.ShiftSection
