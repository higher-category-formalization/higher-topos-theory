module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SpanPrism
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SquareBridge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ActualShift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EtaleRestriction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftEtale
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Return from the two triangles of the
terminal shift to the mate of the given cylinder. The shift convention
and comparison follow Keima Akasaka (Hub #4060, comment 8021263839).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w
namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms
open IntervalCorrespondence
noncomputable section

open RelativeHomotopySequence EtaleSliceFibration
variable {t₀ : Sq ⟶ Tops.{u}}

/-- Enough to transport the law on the distinguished faces of the geometric prism. -/
private def ReindexPrism (E : EtaleSquareSpanTransport t₀) : Prop :=
  ∀ {x m n y z : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z}
    {j : Edge x n} {l : Edge n z} {φ : Edge m n} {d d' : Edge x z}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g r d')
    (T : Edge.CompStruct i φ j) (R : Edge.CompStruct φ l k),
    P.simplex = (lTopSqDownComp t₀).simplex →
    Q.simplex = (lTopSqAcrossComp t₀).simplex →
    D.simplex = (lTopSqDownComp E.sq.t').simplex →
    A.simplex = (lTopSqAcrossComp E.sq.t').simplex →
    T.simplex = SSet.yonedaEquiv E.span.transport.τ →
    R.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1) →
    (∀ a, (mapHomotopyCategory (edgeInverseImage l)).map ((legIso T).hom.app a) ≫
        (legIso D ≪≫ (legIso A).symm).hom.app a =
      (legIso R).hom.app ((mapHomotopyCategory (edgeInverseImage i)).obj a) ≫
        (legIso P ≪≫ (legIso Q).symm).hom.app a) → SpanPrismEquation E

private theorem prismOfReindex (E : EtaleSquareSpanTransport t₀)
    (reindex : ReindexPrism E) : SpanPrismEquation E := by
  exact reindex (lTopSqDownComp t₀) (lTopSqAcrossComp t₀)
    (spanPrismDown'Comp E.sq) (spanPrismAcross'Comp E.sq)
    (spanPrismSourceTauComp E.sq E.span.τ_δ₂ E.span.transport.τ_δ₀)
    (spanPrismTargetComp E.sq E.span.τ_δ₂ E.span.transport.τ_δ₀)
    rfl rfl rfl rfl rfl rfl (fun a ↦ ((etaleSquareSpanTransport_prism_coherence E).2.2 a).symm)

private def CylinderFaces (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) : Prop :=
  IsCartesianClassifiedBy q (inverseImages X) →
  ∀ e : Δ[1] ⟶ Base.{u + 2},
    ∀ he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))),
    ∀ (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
      (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
      (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)),
      let P := transport q e H h
      let f := pullback.snd q (row e 1)
      let hf : IsCartesianFibration f :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let hf' : IsCartesianFibration (P ≫ f) := by
        unfold P f
        rw [transport_proj]
        exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let a := verticalAdjunction q e hq H h h₀ hv
      let R := rightTransport f hf
      let R' := rightTransport (P ≫ f) hf'
      let w := transportCell P f hf hf' R.choose_spec R'.choose_spec
        (a 0).2 (a 1).2
      let s := reverseShift (shiftOpSquare X e)
      CornerFaces.{u + 1, u + 2, w} (legIso (lTopSqDownComp s))
        (legIso (lTopSqAcrossComp s)) w

private theorem shiftFacesOfCylinders
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {Z : SSet.{u + 2}} {q : Z ⟶ Base} {hq : IsBicartesianFibration q}
    (reindex : ∀ {s : Sq ⟶ Tops.{u}} (E : EtaleSquareSpanTransport s), ReindexPrism E)
    (h : CylinderFaces.{u, w} X q hq) : ShiftCornerFaces.{u, w} X q hq :=
  fun cls e he ↦ ⟨prismOfReindex _ (reindex _), h cls e he⟩

end
end HigherToposTheory.ShiftSection
