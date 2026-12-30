module

import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import all HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.YonedaValueUniverse
import HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import HigherToposTheory.Chapter6.RepresentableToposSheaves
import HigherToposTheory.Chapter6.SliceTopoi
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.EtaleRepresentability.PrismLifting
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import all LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.EtaleRepresentability.NativeTarget
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPoints
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.LTopRTopDuality

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

local notation "mk₀" => SSet.HomotopyCategory.mk

theorem exists_edge_lift_of_leftFibrations {E B : SSet.{v}} {p : E ⟶ B}
    (hp : leftFibrations p) {w : E _⦋0⦌} {b : B _⦋0⦌}
    (e : Edge (p.app (op ⦋0⦌) w) b) :
    ∃ (w' : E _⦋0⦌) (eL : Edge w w'),
      p.app (op ⦋0⦌) w' = b ∧ (eL.map p).edge = e.edge := by
  have hAnod : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :=
    leftAnodyneExtensions_initialEndpoint
  have hcomm : SSet.const w ≫ p = stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [SSet.const_comp, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  let sq : CommSq (SSet.const w) (stdSimplex.δ (1 : Fin 2)) p (SSet.yonedaEquiv.symm e.edge) :=
    ⟨hcomm⟩
  have := hAnod _ hp
  let l := sq.lift
  have hl₁ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const w := sq.fac_left
  have hlP : l ≫ p = SSet.yonedaEquiv.symm e.edge := sq.fac_right
  let w' := E.δ (0 : Fin 2) (SSet.yonedaEquiv l)
  let eL : Edge w w' := Edge.mk (SSet.yonedaEquiv l)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl₁, SSet.yonedaEquiv_const]) rfl
  refine ⟨w', eL, ?_, ?_⟩
  · change p.app (op ⦋0⦌) (E.δ (0 : Fin 2) (SSet.yonedaEquiv l)) = b
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hlP, Equiv.apply_symm_apply, e.tgt_eq]
  · change p.app (op ⦋1⦌) (SSet.yonedaEquiv l) = e.edge
    rw [← SSet.yonedaEquiv_comp, hlP, Equiv.apply_symm_apply]

private theorem pointUnder_zigzag_of_iso {D : SSet.{v}} [D.Quasicategory] {a b : D _⦋0⦌}
    (i : mk₀ a ≅ mk₀ b) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ D)))
      (Over.mk (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{v}) ⟶ D))) := by
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ D))
  let Q := Over.mk (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{v}) ⟶ D))
  have hp : leftFibrations P.hom := leftFibrations_pointUnder a
  have hq : leftFibrations Q.hom := leftFibrations_pointUnder b
  have : Q.left.Quasicategory := quasicategory_of_leftFibrations hq
  have hQlf : IsLeftFibration Q.hom := (isLeftFibration_iff_leftFibrations Q.hom).2 hq
  obtain ⟨u, hu, hui⟩ := exists_isInitial_undercategory a
  obtain ⟨w, hw, hwi⟩ := exists_isInitial_undercategory b
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.inv
  change Edge b a at e
  have heIso : IsIso (homMk e) := he.symm ▸ i.isIso_inv
  obtain ⟨w', eL, hw', heL⟩ := exists_edge_lift_of_leftFibrations hq (e.ofEq hw.symm rfl)
  have heLIso : IsIso (homMk eL) := by
    apply isIso_homMk_of_isLeftFibration Q.hom hQlf eL
    exact isIso_homMk_of_edge_eq e (eL.map Q.hom) heL.symm heIso
  have hwi' : IsInitial Q.left w' := by
    rw [← SimplicialMap.isHInitial_iff_isInitial] at hwi ⊢
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk eL)).symm).2 hwi
  obtain ⟨f, hf⟩ := exists_covariantHEquivalences_of_isInitial hq (hu.trans hw'.symm) hui hwi'
  exact Relation.EqvGen.rel _ _ ⟨hp, hq, f, hf⟩

private theorem geometric_rightMap_of_ff {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SimplicialMap.IsFullyFaithful q) (a x : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap q a x) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap q).1 hq a x)

private theorem zigzag_pullback_over_ff {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (hq : SimplicialMap.IsFullyFaithful q) (a : C _⦋0⦌) (b : B ⟶ C) :
    LeftFibrationCovariantZigzag
      ((Over.pullback b).obj (Over.mk (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C))))
      ((Over.pullback (b ≫ q)).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) a) : (Δ[0] : SSet.{v}) ⟶ D)))) :=
  pointUnderComparison_pullback_zigzag q a b (fun _ ↦ geometric_rightMap_of_ff hq a _)

private theorem zigzag_restricted_ulift {X : SSet.{u + 1}} {S M : SSet.{u + 2}}
    [M.Quasicategory] (R : S ⟶ M) (ι : M ⟶ printedPresheaves X)
    (hι : SimplicialMap.IsFullyFaithful ι) (jU : M _⦋0⦌) (U : X _⦋0⦌)
    (hjU : ι.app (op ⦋0⦌) jU = printedYonedaVertex U) :
    LeftFibrationCovariantZigzag
      ((Over.post up).obj ((Over.pullback R).obj
        (Over.mk (simplicialUndercategoryProjection (SSet.const jU : (Δ[0] : SSet.{u + 2}) ⟶ M)))))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 2}
        (up.map ((R ≫ ι) ≫ evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) ≫
          spacesValueUniverseLift.{u + 1}))) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ev := evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}
  have h1 := zigzag_pullback_over_ff ι hι jU R
  rw [hjU] at h1
  have h2 := zigzag_pullback (R ≫ ι) (printedYonedaEvaluation_corepresentable U)
  have h3 : LeftFibrationCovariantZigzag
      ((Over.pullback (R ≫ ι)).obj (Over.mk (pullback.snd pointedSpacesProjection.{u + 1} ev)))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 1} ((R ≫ ι) ≫ ev))) :=
    LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp (R ≫ ι) ev).app (Over.mk pointedSpacesProjection.{u + 1})).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
  have hbase := Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
  refine Relation.EqvGen.trans _ _ _ (zigzag_ulift' hbase) ?_
  exact LeftFibrationCovariantZigzag.of_iso
    (pointedSpacesValueUniverseLiftPullbackIso.{u + 1} ((R ≫ ι) ≫ ev))
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection)

private theorem zigzag_corep_ulift {C : SSet.{u + 2}} {S : SSet.{u + 2}} [S.Quasicategory]
    (b : up.obj S ⟶ printedPresheaves C) (hb : SimplicialMap.IsFullyFaithful b)
    (H : S _⦋0⦌) (c : C _⦋0⦌)
    (isoH : mk₀ (b.app (op ⦋0⦌) (ULift.up H)) ≅ mk₀ (printedYonedaVertex c)) :
    LeftFibrationCovariantZigzag
      ((Over.post up).obj (Over.mk (simplicialUndercategoryProjection (SSet.const H : (Δ[0] : SSet.{u + 2}) ⟶ S))))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 2}
        (b ≫ evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 2}))) := by
  let : (up.obj S).Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ev := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 2}
  have h1 : LeftFibrationCovariantZigzag
      ((Over.post up).obj (Over.mk (simplicialUndercategoryProjection (SSet.const H : (Δ[0] : SSet.{u + 2}) ⟶ S))))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up H) : (Δ[0] : SSet.{u + 3}) ⟶ up.obj S))) :=
    LeftFibrationCovariantZigzag.of_iso
      (Over.isoMk (liftedPointUnderIso' H) (liftedPointUnderIso'_projection H))
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have h2 : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up H) : (Δ[0] : SSet.{u + 3}) ⟶ up.obj S)))
      ((Over.pullback b).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (b.app (op ⦋0⦌) (ULift.up H)) : (Δ[0] : SSet.{u + 3}) ⟶ _)))) := by
    have h := zigzag_pullback_over_ff b hb (ULift.up H) (𝟙 (up.obj S))
    have h' := castZigzagPullbackTarget (Category.id_comp b) _ _ h
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := up.obj S)).app _).symm
        (leftFibration_pullback ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryProjection _)) (𝟙 _))) h'
  have h3 := zigzag_pullback b (pointUnder_zigzag_of_iso isoH)
  have h4 := zigzag_pullback b (printedYonedaEvaluation_corepresentable c)
  have h5 : LeftFibrationCovariantZigzag
      ((Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection.{u + 2} ev)))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 2} (b ≫ ev))) :=
    LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp b ev).app (Over.mk pointedSpacesProjection.{u + 2})).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2
      (Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h4 h5)))

private theorem castPullbackSndZigzag {X Y B : SSet.{v}} {p : X ⟶ Y} {f g : B ⟶ Y}
    (h : f = g) {P : Over B}
    (hZ : LeftFibrationCovariantZigzag P (Over.mk (pullback.snd p f))) :
    LeftFibrationCovariantZigzag P (Over.mk (pullback.snd p g)) := by
  subst h
  exact hZ

theorem exists_isInitial_of_ulift_zigzag {X : SSet.{u + 1}} {C S M : SSet.{u + 2}}
    [S.Quasicategory] [M.Quasicategory]
    (R : S ⟶ M) (ι : M ⟶ printedPresheaves X) (hι : SimplicialMap.IsFullyFaithful ι)
    (bMap : up.obj S ⟶ printedPresheaves C) (hb : SimplicialMap.IsFullyFaithful bMap)
    (H : S _⦋0⦌) (jU : M _⦋0⦌) (U : X _⦋0⦌) (c : C _⦋0⦌)
    (hjU : ι.app (op ⦋0⦌) jU = printedYonedaVertex U)
    (isoH : mk₀ (bMap.app (op ⦋0⦌) (ULift.up H)) ≅ mk₀ (printedYonedaVertex c))
    (hMapEq : up.map ((R ≫ ι) ≫ evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) ≫
        spacesValueUniverseLift.{u + 1} =
      bMap ≫ evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 2}) :
    let Q := (Over.pullback R).obj
      (Over.mk (simplicialUndercategoryProjection (SSet.const jU : (Δ[0] : SSet.{u + 2}) ⟶ M)))
    ∃ w : Q.left _⦋0⦌, Q.hom.app (op ⦋0⦌) w = H ∧ IsInitial Q.left w := by
  intro Q
  let : (up.obj S).Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  let P : Over S := Over.mk (simplicialUndercategoryProjection (SSet.const H : (Δ[0] : SSet.{u + 2}) ⟶ S))
  have hQ := castPullbackSndZigzag hMapEq (zigzag_restricted_ulift R ι hι jU U hjU)
  have hP := zigzag_corep_ulift bMap hb H c isoH
  have hPQ : LeftFibrationCovariantZigzag ((Over.post up).obj P) ((Over.post up).obj Q) :=
    Relation.EqvGen.trans _ _ _ hP (Relation.EqvGen.symm _ _ hQ)
  obtain ⟨u, hu, hui⟩ := exists_isInitial_undercategory (C := S) H
  have hP_init : ∃ v : ((Over.post up).obj P).left _⦋0⦌,
      ((Over.post up).obj P).hom.app (op ⦋0⦌) v = ULift.up H ∧
      IsInitial ((Over.post up).obj P).left v :=
    ⟨ULift.up u, congrArg ULift.up hu, (isInitial_ulift_iff (X := P.left) (x := u)).2 hui⟩
  obtain ⟨w, hw, hwi⟩ := (hPQ.exists_isInitial_iff (ULift.up H)).1 hP_init
  exact ⟨w.down, congrArg ULift.down hw, (isInitial_ulift_iff (X := Q.left) (x := w.down)).1 hwi⟩

private theorem evalMap_eq {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    up.map ((lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι) ≫
        evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) ≫
      spacesValueUniverseLift.{u + 1} =
    (up.map lTopSheaves.{u}.ι ≫ J.{u}) ≫
      evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm (sliceAt hX U) : L.{u}.op _⦋0⦌))
        spaces.{u + 2} := by
  calc
    up.map ((lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι) ≫
        evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) ≫
      spacesValueUniverseLift.{u + 1}
        = up.map (lTopSheafRestriction.{u} hX ≫ evalLargeSheaf.{u} X U) ≫
            spacesValueUniverseLift.{u + 1} := by
          rw [Category.assoc]; rfl
    _ = up.map (lTopSheaves.{u}.ι ≫
          evalAtVertex (sliceAt hX U) spaces.{u + 1}) ≫
          spacesValueUniverseLift.{u + 1} := by
          rw [lTopSheafRestriction_comp_evalLargeSheaf hX U]
    _ = up.map lTopSheaves.{u}.ι ≫
          (up.map (evalAtVertex (sliceAt hX U) spaces.{u + 1}) ≫
            spacesValueUniverseLift.{u + 1}) := by
          rw [Functor.map_comp, Category.assoc]
    _ = up.map lTopSheaves.{u}.ι ≫
          (J.{u} ≫ evalAtVertex
            (printedYonedaEvaluationVertex (opObjEquiv.symm (sliceAt hX U) : L.{u}.op _⦋0⦌))
            spaces.{u + 2}) := by
          rw [← Jeval (sliceAt hX U)]
    _ = (up.map lTopSheaves.{u}.ι ≫ J.{u}) ≫
          evalAtVertex
            (printedYonedaEvaluationVertex (opObjEquiv.symm (sliceAt hX U) : L.{u}.op _⦋0⦌))
            spaces.{u + 2} :=
          (Category.assoc _ _ _).symm

private theorem bMap_ff : SimplicialMap.IsFullyFaithful (up.map lTopSheaves.{u}.ι ≫ J.{u}) := by
  let : A.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hι : SimplicialMap.IsFullyFaithful lTopSheaves.{u}.ι := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
    exact isFullyFaithful_fullSubcategory_ι _
  exact (isFullyFaithful_uliftFunctor_map hι).comp Jff

private theorem smallToLargeSheavesObj_ι {X : SSet.{u + 1}} [X.Quasicategory] (U : X _⦋0⦌) :
    (largeSheaves.{u} X).ι.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} X U) =
      printedYonedaVertex U :=
  rfl

private theorem smallRep_ι {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    (largeSheaves.{u} X).ι.app (op ⦋0⦌) (smallRep hX U) = printedYonedaVertex U :=
  @smallToLargeSheavesObj_ι X hX.quasicategory U

private theorem largeSheaves_ι_ff (X : SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  unfold largeSheaves
  exact isFullyFaithful_fullSubcategory_ι _

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
local notation "mk₀" => SSet.HomotopyCategory.mk

/-! HTT 6.3.5.25, pp. 630–631. Work at the actual slice vertex of the
tautological transformation used in 6.3.5.26. -/

variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)

/-- Apply the comparison of PathInitial at the native Yoneda image of the
slice. The original overcategory representative is only isomorphic to it. -/
private theorem exists_initial_nativeSlice :
    let H := (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up U)
    let R := lTopSheafRestriction hX
    let Q := (Over.pullback R).obj (Over.mk (underProjection (smallToLargeSheavesObj X U)))
    ∃ w : Q.left _⦋0⦌, Q.hom.app (op ⦋0⦌) w = H ∧ IsInitial Q.left w := by
  intro H R Q
  let : (largeSheaves.{u} X : SSet.{u+2}).Quasicategory := largeSheaves_quasicategory X
  let x := (etaleSliceOpFunctor hX).app (op ⦋0⦌) (ULift.up U)
  obtain ⟨i⟩ := nativeJrep x
  exact @exists_isInitial_of_ulift_zigzag X L.{u}.op (lTopSheaves.{u} : SSet.{u+2})
    (largeSheaves.{u} X : SSet.{u+2}) _ _ R (largeSheaves.{u} X).ι
    (largeSheaves_ι_ff X) (up.map lTopSheaves.{u}.ι ≫ J.{u}) bMap_ff
    H (smallToLargeSheavesObj X U) U x (smallRep_ι hX U) i (evalMap_eq hX U)

/-- Full faithfulness of the same embedding as in NativeFF, cancelling
the equivalence from right to opposite left geometric morphisms. -/
private theorem nativeSliceFF :
    Nonempty (mapHomotopyCategory lTopYoneda.{u}).FullyFaithful := by
  let : L.{u}.op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u+2}).Quasicategory := quasicategory_rTop
  let E := mapHomotopyCategory rTopToLTopOp.{u}
  let F := mapHomotopyCategory lTopYoneda.{u}
  let : E.IsEquivalence := isCategoricalEquivalence_rTopToLTopOp.isEquivalence_mapHomotopyCategory
  have h : Nonempty (E ⋙ F).FullyFaithful := by
    unfold E F
    rw [hoComp]
    exact nativeFF.ordinary
  exact ⟨(E.asEquivalence.fullyFaithfulInverse.comp h.some).ofIso
    (E.asEquivalence.invFunIdAssoc F)⟩


/-- In the chart of 6.3.5.26 the actual tautological component acts by
an isomorphism. Hence only the identity endomorphism fixes it. -/
private theorem tautSlice_stabilizer :
    let H := (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up U)
    let A := evalNatTrans (tautSliceNatTrans hX) (ULift.up U)
    ∀ f : mk₀ H ⟶ mk₀ H, A ≫ (mapHomotopyCategory (lTopSheafRestriction hX)).map f = A →
      f = 𝟙 (mk₀ H) := by
  intro H A f hf
  let : L.{u}.op.Quasicategory := quasicategory_op
  let x := (etaleSliceOpFunctor hX).app (op ⦋0⦌) (ULift.up U)
  let F := mapHomotopyCategory lTopYoneda.{u}
  obtain ⟨ff⟩ := nativeSliceFF.{u}
  obtain ⟨m, hm⟩ := ff.map_surjective (X := mk₀ x) (Y := mk₀ x) f
  obtain ⟨e, he⟩ : ∃ e : Edge x x, homMk e = m :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom m
  have hmap : F.map (homMk e) = f := (congrArg F.map he).trans hm
  have hfix : A ≫ homMk (e.map (res26 hX)) = A := by
    let R := lTopSheafRestriction hX
    have he' : homMk (e.map lTopYoneda) = f :=
      (mapHomotopyCategory_map_homMk lTopYoneda e).symm.trans hmap
    have h := (mapHomotopyCategory_map_homMk R (e.map lTopYoneda)).symm.trans
      (congrArg (mapHomotopyCategory R).map he')
    exact (congrArg (A ≫ ·) h).trans hf
  let a := chartEquiv26 hX U x A
  have : IsIso a := tautIso26 hX U
  have h : homMk e = 𝟙 (mk₀ x) := by
    apply (cancel_epi a).mp
    rw [Category.comp_id]
    exact (chartNat26 hX U e A).symm.trans (congrArg (chartEquiv26 hX U x) hfix)
  exact hmap.symm.trans ((congrArg F.map h).trans (F.map_id _))


/-- Retain the two prescribed comma vertices when realizing the reverse
comparison. Its triangle has the actual component as its first side. -/
private theorem tautSlice_reverse :
    let j := smallToLargeSheavesObj X U
    let H := (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up U)
    let R := lTopSheafRestriction hX
    let Q := (Over.pullback R).obj (Over.mk (underProjection j))
    let A := evalNatTrans (tautSliceNatTrans hX) (ULift.up U)
    ∀ {w w₀ : Q.left _⦋0⦌} (hw : Q.hom.app (op ⦋0⦌) w = H)
      (hw₀ : Q.hom.app (op ⦋0⦌) w₀ = H),
      homMk ((commaArrow R j w).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw)) = A →
      ∃ b : Edge w w₀, A ≫ (mapHomotopyCategory R).map
          (homMk ((b.map Q.hom).ofEq hw hw₀)) =
        homMk ((commaArrow R j w₀).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw₀)) := by
  intro j H R Q A w w₀ hw hw₀ ha
  let a := (commaArrow R j w).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw)
  let a₀ := (commaArrow R j w₀).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw₀)
  obtain ⟨γ, hγ⟩ := point26 hX U (sliceAt hX U) (homMk a₀)
  let k : Edge H H := (opEdge γ).map lTopYoneda
  have hk : homMk a ≫ homMk (k.map R) = homMk a₀ := by
    rw [← mapHomotopyCategory_map_homMk, show homMk a = A from ha]
    exact hγ
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk
  obtain ⟨l, hl, hs, ht, _⟩ := exists_underEdge_exact t
  let p := pullback.fst (underProjection j) R
  have face (z : Q.left _⦋0⦌) {y} (hz : Q.hom.app (op ⦋0⦌) z = y) :
      SSet.yonedaEquiv (underPointOfEdge
        ((commaArrow R j z).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hz))) =
        p.app (op ⦋0⦌) z := by
    subst y
    change SSet.yonedaEquiv (underPointOfEdge (commaArrow R j z)) = _
    unfold commaArrow
    simp only [underPointOfEdge_underArrow, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, p]
  let d : Edge (p.app (op ⦋0⦌) w) (p.app (op ⦋0⦌) w₀) := Edge.mk (SSet.yonedaEquiv l)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs]; exact face w hw)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ht]; exact face w₀ hw₀)
  have hcompat : (d.map (underProjection j)).edge = ((k.ofEq hw.symm hw₀.symm).map R).edge := by
    change (underProjection j).app (op ⦋1⦌) (SSet.yonedaEquiv l) = (k.map R).edge
    rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
  obtain ⟨b, _, hb⟩ := exists_edge_of_isPullback (IsPullback.of_hasPullback (underProjection j) R)
    (x := w) (y := w₀) d (k.ofEq hw.symm hw₀.symm) hcompat
  refine ⟨b, ?_⟩
  change b.map Q.hom = k.ofEq hw.symm hw₀.symm at hb
  rw [hb]
  exact hγ


/-- The component of the tautological slice square is a universal arrow
for restriction. This applies to the given comma vertex, so its edge
representative need not be changed. -/
theorem isInitial_tautSliceNatTrans :
    let j := smallToLargeSheavesObj X U
    let H := (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up U)
    let R := lTopSheafRestriction hX
    let Q := (Over.pullback R).obj (Over.mk (underProjection j))
    ∀ {w : Q.left _⦋0⦌} (hw : Q.hom.app (op ⦋0⦌) w = H),
      homMk ((commaArrow R j w).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw)) =
        evalNatTrans (tautSliceNatTrans hX) (ULift.up U) → IsInitial Q.left w := by
  intro j H R Q w hw ha
  have hq : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback (underProjection j) R)
      (leftFibrations_pointUnder j)
  let : Q.left.Quasicategory := quasicategory_of_leftFibrations hq
  obtain ⟨w₀, hw₀, hi⟩ := exists_initial_nativeSlice hX U
  obtain ⟨s, hs, ht⟩ := hi.exists_hom w
  let e : Edge w₀ w := Edge.mk s hs ht
  let r : Edge H H := (e.map Q.hom).ofEq hw₀ hw
  obtain ⟨b, hb⟩ := tautSlice_reverse hX U hw hw₀ ha
  let k : Edge H H := (b.map Q.hom).ofEq hw hw₀
  have hkr : homMk k ≫ homMk r = 𝟙 (mk₀ H) := by
    apply tautSlice_stabilizer hX U
    let F := mapHomotopyCategory R
    let A : mk₀ j ⟶ F.obj (mk₀ H) := evalNatTrans (tautSliceNatTrans hX) (ULift.up U)
    refine (congrArg (A ≫ ·) (F.map_comp (homMk k) (homMk r))).trans ?_
    refine (Category.assoc A (F.map (homMk k)) (F.map (homMk r))).symm.trans ?_
    exact (congrArg (· ≫ F.map (homMk r)) hb).trans
      ((commaArrow_comp_proj R H j e hw₀ hw r rfl).trans ha)
  obtain ⟨hi₀⟩ := ((SimplicialMap.isHInitial_iff_isInitial w₀).2 hi).isInitial_homotopyCategory
  have hrk : homMk r ≫ homMk k = 𝟙 (mk₀ H) := by
    have h := congrArg (mapHomotopyCategory Q.hom).map
      (show homMk e ≫ homMk b = 𝟙 (mk₀ w₀) from hi₀.hom_ext _ _)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h
    have transport {p q : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
        (f : Edge p q) (g : Edge q p) (hp : p = H) (hq : q = H)
        (hfg : homMk f ≫ homMk g = 𝟙 (mk₀ p)) :
        homMk (f.ofEq hp hq) ≫ homMk (g.ofEq hq hp) = 𝟙 (mk₀ H) := by
      subst p q
      exact hfg
    exact transport _ _ hw₀ hw h
  have hr : IsIso (homMk r) := ⟨⟨homMk k, hrk, hkr⟩⟩
  have he : IsIso (homMk e) := by
    apply isIso_homMk_of_isLeftFibration Q.hom ((isLeftFibration_iff_leftFibrations _).2 hq) e
    have transport {p q : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
        (f : Edge p q) (hp : p = H) (hq : q = H)
        (hf : IsIso (homMk (f.ofEq hp hq))) : IsIso (homMk f) := by
      subst p q
      exact hf
    exact transport (e.map Q.hom) hw₀ hw hr
  rw [← SimplicialMap.isHInitial_iff_isInitial] at hi ⊢
  exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e)).symm).2 hi


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
