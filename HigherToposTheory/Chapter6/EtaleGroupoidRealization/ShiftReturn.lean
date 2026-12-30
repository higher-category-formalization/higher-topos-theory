module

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

section
variable {U V W Z : SSet.{v}} {X Y M N : SSet.{u}}
    {I : HomotopyCategory U ⥤ HomotopyCategory W}
    {G : HomotopyCategory U ⥤ HomotopyCategory V}
    {J : HomotopyCategory V ⥤ HomotopyCategory Z}
    {L : HomotopyCategory W ⥤ HomotopyCategory Z}
    {i : HomotopyCategory X ⥤ HomotopyCategory M}
    {g : HomotopyCategory X ⥤ HomotopyCategory Y}
    {r : HomotopyCategory Y ⥤ HomotopyCategory N}
    {k : HomotopyCategory M ⥤ HomotopyCategory N}
    {d : HomotopyCategory X ⥤ HomotopyCategory N}
    (lower : i ⋙ k ≅ d) (upper : g ⋙ r ≅ d) (w : I ⋙ L ⟶ G ⋙ J)

/-- Both faces use the same arrow and endpoint identifications at each vertex. -/
private def CornerFaces : Prop :=
  ∃ (A : HomotopyCategory U ⥤ HomotopyCategory X)
      (B : HomotopyCategory V ⥤ HomotopyCategory Y)
      (C : HomotopyCategory W ⥤ HomotopyCategory M)
      (D : HomotopyCategory Z ⥤ HomotopyCategory N)
      (ci : I ⋙ C ≅ A ⋙ i) (cg : G ⋙ B ≅ A ⋙ g)
      (cr : J ⋙ D ≅ B ⋙ r) (ck : L ⋙ D ≅ C ⋙ k),
    A.IsEquivalence ∧ B.IsEquivalence ∧ C.IsEquivalence ∧ D.IsEquivalence ∧
    ∀ x : U _⦋0⦌,
      let y := HomotopyCategory.mk x
      ∃ (K : SSet.{w}) (F : HomotopyCategory K ⥤ HomotopyCategory N)
        (s t : K _⦋0⦌) (δ : Edge s t)
        (hs : D.obj (L.obj (I.obj y)) = F.obj (.mk s)) (ht : F.obj (.mk t) = d.obj (A.obj y)),
        FaceCoordinates F δ hs ht (ck.hom.app (I.obj y) ≫ k.map (ci.hom.app y))
          (lower.inv.app (A.obj y)) ∧
        FaceCoordinates F δ hs ht ((D.map (w.app y) ≫ cr.hom.app (G.obj y)) ≫ r.map (cg.hom.app y))
          (upper.inv.app (A.obj y))
end

private theorem transportSquare_of_cornerFaces
    {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {R : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {K : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight R)
    (hk : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight K)
    {B₀ : VerticalRight P f 0} {B₁ : VerticalRight P f 1}
    (a₀ : mapHomotopyCategory (correspondenceFiberMap P f 0) ⊣ mapHomotopyCategory B₀)
    (a₁ : mapHomotopyCategory (correspondenceFiberMap P f 1) ⊣ mapHomotopyCategory B₁)
    {X Y T N : SSet.{u}}
    {i : HomotopyCategory X ⥤ HomotopyCategory T}
    {g : HomotopyCategory X ⥤ HomotopyCategory Y}
    {r : HomotopyCategory Y ⥤ HomotopyCategory N}
    {k : HomotopyCategory T ⥤ HomotopyCategory N}
    {d : HomotopyCategory X ⥤ HomotopyCategory N}
    (lower : i ⋙ k ≅ d) (upper : g ⋙ r ≅ d)
    (hθ : IsLeftAdjointable (lower ≪≫ upper.symm)) :
    let w := transportCell P f hf hf' hr hk a₀ a₁
    CornerFaces.{u, v, w} lower upper w →
    ∃ _hw : IsIso w, IsLeftAdjointableSquare (p' := R) (p := K)
      (q' := B₁) (q := B₀) (asIso w) := by
  intro w charts
  obtain ⟨A, B, C, D, ci, cg, cr, ck, hA, hB, hC, hD, faces⟩ := charts
  have paste := cellPaste_of_diagonal lower upper w A B C D ci cg cr ck faces
  refine transportSquare_of_cellFaces P f hf hf' hr hk a₀ a₁ lower upper hθ ci cg cr ck ?_
  intro x
  let y := HomotopyCategory.mk x
  have eq := NatTrans.congr_app paste y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.trans_hom, Iso.symm_hom] at eq
  obtain ⟨_, F, _, _, δ, hs, ht, lo, _⟩ := faces x
  have hl := faceCoordinates_eq F δ hs ht lo
  refine ⟨eqToHom hs ≫ F.map (HomotopyCategory.homMk δ) ≫ eqToHom ht, hl, ?_⟩
  rw [hl, Category.assoc, Iso.inv_hom_id_app_assoc] at eq
  exact (Category.assoc _ _ _).trans eq.symm

/-- The prism is fixed before choosing a cylinder. Each cylinder uses its
own two column adjunctions and the original right transports of both rows. -/
private def ShiftCornerFaces (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) : Prop :=
  IsCartesianClassifiedBy q (inverseImages X) →
  ∀ e : Δ[1] ⟶ Base.{u + 2},
    ∀ he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))),
    SpanPrismEquation (shiftEtaleSpanTransport X e he).choose ∧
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

private theorem comparisonOfShiftCornerFaces
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {Z : SSet.{u + 2}} {q : Z ⟶ Base} {hq : IsBicartesianFibration q}
    (charts : ShiftCornerFaces.{u, w} X q hq) : EtaleShiftComparison X q hq := by
  apply comparisonOfTransportSquare
  intro hclass e he H h h₀ hv P f hf hf' a R R' w
  obtain ⟨law, faces⟩ := charts hclass e he
  let s := reverseShift (shiftOpSquare X e)
  exact transportSquare_of_cornerFaces P f hf hf' R.choose_spec R'.choose_spec
    (a 0).2 (a 1).2 (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s))
    (shiftSquareBridge X e he law).1 (faces H h h₀ hv)

open AugmentedParallelPair

/-- The expanded hGpd input of the small-colimit assembly, before the
separate resolution step. Keep the augmentation of the given realization. -/
private theorem groupoidLegOfShiftCornerFaces
    (charts : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        ShiftCornerFaces.{u, w} X q hq)
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
  refine actualShift ?_ X V hX hV
  intro Y hY Z q hq hclass one hpoint
  refine etaleRestrictionOfBaseChange Y hY q hq one hpoint ?_ hclass
  intro e he
  apply baseChange_of_shiftMate q e hq
  intro H h h₀ hv
  exact ⟨_, _, _, _, comparisonOfShiftCornerFaces (charts Y hY q hq) hclass e he H h h₀ hv⟩

private theorem coequalizerOfShiftCornerFaces
    (charts : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        ShiftCornerFaces.{u, w} X q hq)
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  coequalizerOfShiftMate (fun X hX {_} q hq ↦
    comparisonOfShiftCornerFaces (charts X hX q hq)) hRes hU hEt

end
end HigherToposTheory.ShiftSection
