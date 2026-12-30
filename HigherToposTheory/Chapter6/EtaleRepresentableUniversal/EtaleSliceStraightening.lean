module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ArrowSliceFinalLift
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraighteningFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.LTopSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport

/-!
# Straightened objects, final objects, and section matching for `etaleSliceFunctor`

Given an ∞-topos `Z` in `SSet.{u + 1}`, this module uses the classification equivalence
`classifies_etaleSliceFunctor hZ` together with `LTopSimplexTransport`, `FiberStraighteningFunctor`,
and `ArrowSliceFinalLift` to:

1. Extract the classification map `etaleSliceClassifierMap hZ`, total-space map
   `etaleSliceTotalMap hZ`, base point `etaleSliceObjPoint hZ U`, and fiber equivalences
   `etaleSliceFiberMap hZ U`.
2. Extract the straightened objects `etaleSliceStraightenedObj hZ a` and final objects
   `etaleSliceFinalObj hZ U` (`isFinal_etaleSliceFinalObj`), together with the diagonal section
   `etaleSliceDiagSection hZ f` and triangle section `etaleSliceTriangleSection hZ hΔ`.
3. Prove `etaleSliceUnderPoint_matchesSections`: `etaleSliceUnderPoint hZ hΔ` matches
   `etaleSliceDiagSection hZ f` with `etaleSliceTriangleSection hZ hΔ`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev ambVal (b : ambientOppositeQuasicategories.{u + 1}) : SSet.{u + 2} :=
  (ambientMarkedValue b).obj

private theorem straightenedVertex_congr {Y : SSet.{u + 2}}
    {w₁ w₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left}
    (hw : w₁ = w₂)
    {h1 : (ambientMarkedValue ((SSet.yonedaEquiv
      (w₁ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y}
    {h2 : (ambientMarkedValue ((SSet.yonedaEquiv
      (w₂ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y} :
    straightenedVertex w₁ ≫ eqToHom h1 = straightenedVertex w₂ ≫ eqToHom h2 := by
  subst hw; rfl

private theorem straightenedEdge_congr {Y : SSet.{u + 2}}
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left}
    (he : e₁ = e₂)
    {h1 : (ambientMarkedValue ((SSet.yonedaEquiv
      (e₁ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y}
    {h2 : (ambientMarkedValue ((SSet.yonedaEquiv
      (e₂ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y} :
    straightenedEdge e₁ ≫ eqToHom h1 = straightenedEdge e₂ ≫ eqToHom h2 := by
  subst he; rfl

/-! ### Section 1: Classification equivalence and fiber equivalences for `etaleSliceFunctor` -/

/-- The chosen equivalence of Cartesian fibrations
`U₂(Fun(Δ¹, Z)) ⟶ pullback ambientUniversalProjection.hom (oppositeOfClassifier (etaleSliceFunctor hZ ≫ LTop.ι))`
witnessing `classifies_etaleSliceFunctor hZ`. -/
def etaleSliceClassifierMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Z) ⟶
      pullback ambientUniversalProjection.{u + 1}.hom
        (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)) :=
  (classifies_etaleSliceFunctor hZ).2.choose

theorem etaleSliceClassifierMap_proj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    etaleSliceClassifierMap hZ ≫
        pullback.snd ambientUniversalProjection.{u + 1}.hom
          (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) :=
  (classifies_etaleSliceFunctor hZ).2.choose_spec.1

theorem etaleSliceClassifierMap_preserves_cartesian {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (e : (Δ[1] : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Z))
    (he : IsCartesianEdge ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z)) e) :
    IsCartesianEdge (pullback.snd ambientUniversalProjection.{u + 1}.hom
      (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)))
      (e ≫ etaleSliceClassifierMap hZ) :=
  (classifies_etaleSliceFunctor hZ).2.choose_spec.2.1 e he

theorem etaleSliceClassifierMap_isCategoricalEquivalence {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceClassifierMap hZ) :=
  (classifies_etaleSliceFunctor hZ).2.choose_spec.2.2

/-- Total-space map `U₂(Fun(Δ¹, Z)) ⟶ ambientUniversalProjection.{u + 1}.left`. -/
def etaleSliceTotalMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Z) ⟶
      ambientUniversalProjection.{u + 1}.left :=
  etaleSliceClassifierMap hZ ≫ pullback.fst _ _

theorem etaleSliceTotalMap_proj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    etaleSliceTotalMap hZ ≫ ambientUniversalProjection.{u + 1}.hom =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) ≫
        oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι) := by
  dsimp only [etaleSliceTotalMap]
  rw [Category.assoc, pullback.condition, ← Category.assoc, etaleSliceClassifierMap_proj]

theorem etaleSliceTotalMap_isCartesian {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he : IsCartesianEdge (targetEval Z) e) :
    IsCartesianEdge ambientUniversalProjection.{u + 1}.hom
      (liftSimplex e ≫ etaleSliceTotalMap hZ) := by
  have heU : IsCartesianEdge ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z)) (liftSimplex e) :=
    isCartesianEdge_uliftFunctor_map he
  have hPb := etaleSliceClassifierMap_preserves_cartesian hZ (liftSimplex e) heU
  have hCart := ((isCartesianFibration_ambientUniversalProjection.{u + 1}).isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom
      (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)))
    (liftSimplex e ≫ etaleSliceClassifierMap hZ)).1 hPb
  simpa only [etaleSliceTotalMap, Category.assoc] using hCart

/-- The base point `Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}` assigned to `U : Z _⦋0⦌`. -/
def etaleSliceObjPoint {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
  SSet.const (ULift.up U) ≫ oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)

theorem etaleSliceObjPoint_eq_lTopVertex {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : Z _⦋0⦌) :
    etaleSliceObjPoint hZ U =
      SSet.const ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
        (op (etaleSliceObj hZ U).val)) := by
  dsimp only [etaleSliceObjPoint, oppositeOfClassifier]
  have hConstOp : SSet.const (ULift.up U : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) _⦋0⦌) ≫
      SSet.opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (SSet.const (SSet.opObjEquiv.symm (ULift.up U))) := by
    apply SSet.yonedaEquiv.injective; rfl
  rw [← Category.assoc, hConstOp, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    SSet.const_comp]
  have hVtx : (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (ULift.up U)) =
      LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ U)) := by
    rw [lTopVertex_etaleSliceObj]; rfl
  rw [hVtx]
  have hConstOp2 : (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.const (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ U)))) =
      SSet.const (SSet.opObjEquiv.symm (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ U)))) := by
    apply SSet.yonedaEquiv.injective; rfl
  rw [← Category.assoc, hConstOp2, SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  exact (Equiv.eq_symm_apply _).2
    ((catInfinity.oppositeIso_vertex _).trans (congrArg Opposite.op (vertexEquiv_lTopVertex _)))

theorem coherentNerveVertexEquiv_etaleSliceObjPoint {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (etaleSliceObjPoint hZ U)) = op (etaleSliceObj hZ U).val := by
  rw [etaleSliceObjPoint_eq_lTopVertex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

theorem etaleSliceObjPoint_yonedaEquiv_obj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : Z _⦋0⦌) :
    (SSet.yonedaEquiv (etaleSliceObjPoint hZ U)).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ U).val :=
  (coherentNerveVertexEquiv_eval _).symm.trans (coherentNerveVertexEquiv_etaleSliceObjPoint hZ U)

/-- Base-change equivalence on strict fibers over `U : Z _⦋0⦌`:
`U₂(fixedTargetArrowFiber (SSet.const U)) ⟶ pullback ambientUniversalProjection.hom (etaleSliceObjPoint hZ U)`. -/
def etaleSliceFiberMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)) ⟶
      pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ U) :=
  pullback.lift
    ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.fst (targetEval Z) (SSet.const U)) ≫
      etaleSliceTotalMap hZ)
    ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.snd (targetEval Z) (SSet.const U)) ≫
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
    (by
      rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc,
        ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, pullback.condition,
        (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, Category.assoc]
      have hC : (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z) =
          (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ≫ SSet.const (ULift.up U) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hC, Category.assoc]; rfl)

theorem etaleSliceFiberMap_fst {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    etaleSliceFiberMap hZ U ≫ pullback.fst _ _ =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.fst (targetEval Z) (SSet.const U)) ≫
        etaleSliceTotalMap hZ :=
  pullback.lift_fst _ _ _

private theorem isPullback_ulift_targetEval {Z : SSet.{u + 1}} (U : Z _⦋0⦌) :
    IsPullback
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.fst (targetEval Z) (SSet.const U)))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.snd (targetEval Z) (SSet.const U)) ≫
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z))
      (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 2, u + 1}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering; infer_instance
  refine IsPullback.of_iso
    ((IsPullback.of_hasPullback (targetEval Z) (SSet.const U)).map
      (SSet.uliftFunctor.{u + 2, u + 1}))
    (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
    (by dsimp only [Iso.refl_hom]; rw [Category.id_comp, Category.comp_id])
    (by dsimp only [Iso.refl_hom]; rw [Category.id_comp])
    (by dsimp only [Iso.refl_hom]; rw [Category.id_comp, Category.comp_id]) ?_
  dsimp only [Iso.refl_hom]
  rw [Category.comp_id]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem isPullback_etaleSliceObjPoint {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    IsPullback
      (pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)))
          (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom
          (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)))
      (pullback.snd (pullback.snd ambientUniversalProjection.{u + 1}.hom
        (oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)))
        (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ _))
      ambientUniversalProjection.{u + 1}.hom
      (etaleSliceObjPoint hZ U) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

private theorem etaleSliceFiberMap_eq_baseChangeMap {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    etaleSliceFiberMap hZ U =
      (isPullback_ulift_targetEval U).isoPullback.hom ≫
        baseChangeMap (etaleSliceClassifierMap_proj hZ)
          (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
        (isPullback_etaleSliceObjPoint hZ U).isoPullback.hom := by
  apply pullback.hom_ext
  · rw [etaleSliceFiberMap_fst, Category.assoc, Category.assoc,
      (isPullback_etaleSliceObjPoint hZ U).isoPullback_hom_fst,
      ← Category.assoc (baseChangeMap _ _), baseChangeMap_fst, Category.assoc,
      ← Category.assoc (isPullback_ulift_targetEval U).isoPullback.hom,
      (isPullback_ulift_targetEval U).isoPullback_hom_fst]
    rfl
  · dsimp only [etaleSliceFiberMap]
    rw [pullback.lift_snd, Category.assoc, Category.assoc,
      (isPullback_etaleSliceObjPoint hZ U).isoPullback_hom_snd,
      baseChangeMap_snd, (isPullback_ulift_targetEval U).isoPullback_hom_snd]

private theorem categoricalEquivalences_baseChangeMap_of_equiv
    {X Y S : SSet.{u + 2}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (heq : SimplicialMap.IsCategoricalEquivalence f)
    (s : (Δ[0] : SSet.{u + 2}) ⟶ S) :
    SSet.categoricalEquivalences (baseChangeMap w s) := by
  have hB : ∀ t : (Δ[0] : SSet.{u + 2}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w t) :=
    ((cartesianFibrationEquivalence_tfae hp hq f w hf).out 1 2).1 heq
  exact (hB s).categoricalEquivalences

private theorem categoricalEquivalences_etaleSlice_baseChangeMap {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    SSet.categoricalEquivalences
      (baseChangeMap (etaleSliceClassifierMap_proj hZ)
        (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) := by
  let q := ambientUniversalProjection.{u + 1}.hom
  let χ := oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)
  exact categoricalEquivalences_baseChangeMap_of_equiv
    (isCartesianFibration_uliftFunctor_map (isCartesianFibration_targetEval hZ))
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ)
      (isCartesianFibration_ambientUniversalProjection.{u + 1}))
    (etaleSliceClassifierMap hZ)
    (etaleSliceClassifierMap_proj hZ)
    (etaleSliceClassifierMap_preserves_cartesian hZ)
    (etaleSliceClassifierMap_isCategoricalEquivalence hZ)
    (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Z)

theorem categoricalEquivalences_etaleSliceFiberMap {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    SSet.categoricalEquivalences (etaleSliceFiberMap hZ U) := by
  rw [etaleSliceFiberMap_eq_baseChangeMap hZ U]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_etaleSlice_baseChangeMap hZ U)
      (SSet.categoricalEquivalences.of_isIso _))

/-! ### Section 2: Straightened objects, final objects, and sections -/

/-- The vertex of `Fun(Δ¹, Z)` corresponding to an edge `a : Z.Edge V U`. -/
def arrowVertexOfEdge {Z : SSet.{u + 1}} {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    ((ihom (Δ[1] : SSet.{u + 1})).obj Z) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm a.edge))

theorem arrowVertexOfEdge_target {Z : SSet.{u + 1}} {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    SSet.yonedaEquiv.symm (arrowVertexOfEdge a) ≫ targetEval Z = SSet.const U := by
  dsimp only [arrowVertexOfEdge, targetEval]
  rw [Equiv.symm_apply_apply]
  change curry _ ≫ evalAtVertex _ Z = _
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    lift_fst, ← stdSimplex.δ_zero_eq_const, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

theorem arrowVertexOfEdge_source {Z : SSet.{u + 1}} {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    SSet.yonedaEquiv.symm (arrowVertexOfEdge a) ≫ arrowEndpoint Z 0 = SSet.const V := by
  dsimp only [arrowVertexOfEdge]
  rw [Equiv.symm_apply_apply]
  change curry _ ≫ evalAtVertex _ Z = _
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    lift_fst, ← stdSimplex.δ_one_eq_const, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

theorem arrowVertexOfEdge_id_eq {Z : SSet.{u + 1}} (U : Z _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id U)) =
      curry (snd (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.const U) := by
  dsimp only [arrowVertexOfEdge]
  rw [Equiv.symm_apply_apply]
  congr 1
  have hId : SSet.yonedaEquiv.symm (SSet.Edge.id U).edge = SSet.const U := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) U,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [hId, SSet.comp_const, SSet.comp_const]

/-- The vertex of `fixedTargetArrowFiber (SSet.const U)` representing `a : Z.Edge V U`. -/
def fixedTargetFiberVertex {Z : SSet.{u + 1}} {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (arrowVertexOfEdge a)) (𝟙 Δ[0])
    (by rw [arrowVertexOfEdge_target, Category.id_comp]))

theorem fixedTargetFiberVertex_fst {Z : SSet.{u + 1}} {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    SSet.yonedaEquiv.symm (fixedTargetFiberVertex a) ≫ pullback.fst (targetEval Z) (SSet.const U) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge a) := by
  dsimp only [fixedTargetFiberVertex]; rw [Equiv.symm_apply_apply, pullback.lift_fst]

theorem isFinal_fixedTargetFiberVertex_id {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : Z _⦋0⦌) :
    IsFinal (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z))
      (fixedTargetFiberVertex (SSet.Edge.id U)) := by
  have := hZ.quasicategory_ambient
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : InnerFibration (pullback.snd (arrowEndpoint Z 1)
      (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hZ)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Z 1) _)
  have hFin := isFinal_overcategoryVertex_id U
  have hImg : (overcategoryToFixedTargetArrowFiber (SSet.const U)).app (op ⦋0⦌)
      (overcategoryVertex (SSet.Edge.id U)) = fixedTargetFiberVertex (SSet.Edge.id U) := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [fixedTargetFiberVertex_fst, arrowVertexOfEdge_id_eq, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc]
      rw [overcategoryToFixedTargetArrowFiber, ← Category.assoc]
      change (SSet.yonedaEquiv.symm (overcategoryVertex (SSet.Edge.id U)) ≫
        fatOvercategoryComparison (SSet.const U)) ≫
        fixedTargetFatHomEquiv (SSet.const U) _ (𝟙 _) ≫ pullback.fst _ _ = _
      rw [← Category.assoc, ← fixedTargetFatHomEquiv_natural, Category.comp_id]
      simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, Equiv.coe_fn_mk,
        pullback.lift_fst, targetCylinderEquiv]
      rw [fatOvercategoryHomEquiv_comparison]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_curry]
      -- Both sides equal `SSet.const U : Δ[1] ⊗ Δ[0] ⟶ Z`!
      have hId : SSet.yonedaEquiv.symm (SSet.Edge.id U).edge = SSet.const U := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.Edge.id_edge,
          ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) U,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      have hOv : (simplicialOvercategoryHomEquiv (SSet.const U) Δ[0]
            (SSet.yonedaEquiv.symm (overcategoryVertex (SSet.Edge.id U)))).val =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.const U := by
        rw [← hId]
        exact (simplicialOvercategoryVertexEquiv_apply_val (SSet.const U)
          (overcategoryVertex (SSet.Edge.id U))).symm.trans
          (simplicialOvercategoryVertexEquiv_overcategoryVertex (SSet.Edge.id U))
      rw [hOv, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hImg]
  exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const U))
    (overcategoryVertex (SSet.Edge.id U))).1 hFin

/-- Helper: transport a vertex of `(ambientMarkedValue b).obj` along `b = op A.val` down to `A.val.1`. -/
def uliftDownMarkedVertex {A : LTopStrict.{u}} {b : ambientOppositeQuasicategories.{u + 1}}
    (hb : b = op A.val) (v : (ambientMarkedValue b).obj _⦋0⦌) : A.val.1 _⦋0⦌ :=
  ((eqToHom (congrArg ambVal hb)).app (op ⦋0⦌) v).down

/-- The straightened object in `(etaleSliceObj hZ U).val.1` corresponding to `a : Z.Edge V U`. -/
def etaleSliceStraightenedObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {V U : Z _⦋0⦌} (a : Z.Edge V U) : (etaleSliceObj hZ U).val.1 _⦋0⦌ :=
  uliftDownMarkedVertex (coherentNerveVertexEquiv_etaleSliceObjPoint hZ U)
    (straightenedFiberObj (etaleSliceObjPoint hZ U)
      ((etaleSliceFiberMap hZ U).app (op ⦋0⦌) (ULift.up (fixedTargetFiberVertex a))))

/-- The canonical final object `1_U` of `(etaleSliceObj hZ U).val.1` corresponding to `Edge.id U`. -/
def etaleSliceFinalObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    (etaleSliceObj hZ U).val.1 _⦋0⦌ :=
  etaleSliceStraightenedObj hZ (SSet.Edge.id U)

theorem uliftUp_etaleSliceStraightenedObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {V U : Z _⦋0⦌} (a : Z.Edge V U) :
    straightenedVertex (liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a)) ≫
        etaleSliceTotalMap hZ) ≫
      eqToHom (congrArg ambVal
        (show (SSet.yonedaEquiv ((liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a)) ≫
            etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ =
            op (etaleSliceObj hZ U).val by
          rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
          have hP : liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a)) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
              SSet.const (ULift.up U) := by
            dsimp only [liftSimplex]
            rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp,
              arrowVertexOfEdge_target]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          rw [hP]
          exact etaleSliceObjPoint_yonedaEquiv_obj hZ U)) =
      SSet.const (ULift.up (etaleSliceStraightenedObj hZ a)) := by
  dsimp only [etaleSliceStraightenedObj, uliftDownMarkedVertex, straightenedFiberObj]
  set vFib := (etaleSliceFiberMap hZ U).app (op ⦋0⦌) (ULift.up (fixedTargetFiberVertex a))
  have hMapEq : SSet.yonedaEquiv.symm vFib ≫ pullback.fst _ _ =
      liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a)) ≫ etaleSliceTotalMap hZ := by
    have hY : SSet.yonedaEquiv.symm vFib =
        liftSimplex (SSet.yonedaEquiv.symm (fixedTargetFiberVertex a)) ≫
          etaleSliceFiberMap hZ U := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change vFib = (etaleSliceFiberMap hZ U).app (op ⦋0⦌)
        (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (fixedTargetFiberVertex a))))
      rw [Equiv.apply_symm_apply]
    rw [hY, Category.assoc, etaleSliceFiberMap_fst, ← Category.assoc]
    congr 1
    dsimp only [liftSimplex]
    rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, fixedTargetFiberVertex_fst]
  have h1 : (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm vFib ≫ pullback.fst _ _) ≫
      ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ U).val := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hT : SSet.yonedaEquiv.symm vFib ≫ pullback.snd _ _ = 𝟙 (Δ[0] : SSet.{u + 2}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hT, Category.id_comp]
    exact etaleSliceObjPoint_yonedaEquiv_obj hZ U
  refine (straightenedVertex_congr hMapEq.symm (h2 := congrArg ambVal h1)).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply ULift.ext
  have hAssoc : (straightenedVertex (SSet.yonedaEquiv.symm vFib ≫
      pullback.fst ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ U)) ≫
      eqToHom (congrArg ambVal (fiberVertex_base_eq (etaleSliceObjPoint hZ U) vFib))) ≫
      eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ U)) =
      straightenedVertex (SSet.yonedaEquiv.symm vFib ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ U)) ≫
      eqToHom (congrArg ambVal h1) := by
    rw [Category.assoc, eqToHom_trans]
  have hY := congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ ambVal (op (etaleSliceObj hZ U).val) ↦
    (SSet.yonedaEquiv f).down) hAssoc.symm
  rw [SSet.yonedaEquiv_comp] at hY
  exact hY

/-- `etaleSliceFinalObj hZ U` is a final object of `(etaleSliceObj hZ U).val.1`. -/
theorem isFinal_etaleSliceFinalObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : Z _⦋0⦌) : IsFinal (etaleSliceObj hZ U).val.1 (etaleSliceFinalObj hZ U) := by
  have := hZ.quasicategory_ambient
  have hFin1 := isFinal_fixedTargetFiberVertex_id hZ U
  have hFinU : IsFinal
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)))
      (ULift.up (fixedTargetFiberVertex (SSet.Edge.id U))) :=
    isFinal_ulift_iff.2 hFin1
  have : InnerFibration (pullback.snd (arrowEndpoint Z 1)
      (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hZ)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Z 1) _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hFinFib : IsFinal (pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ U))
      ((etaleSliceFiberMap hZ U).app (op ⦋0⦌)
        (ULift.up (fixedTargetFiberVertex (SSet.Edge.id U)))) :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (categoricalEquivalences_etaleSliceFiberMap hZ U) _).1 hFinU
  have hFinSt := (isFinal_straightenedFiberObj_iff (etaleSliceObjPoint hZ U) _).2 hFinFib
  have hCast : ∀ (b : ambientOppositeQuasicategories.{u + 1})
      (hb : b = op (etaleSliceObj hZ U).val) (v : (ambientMarkedValue b).obj _⦋0⦌),
      IsFinal (ambientMarkedValue b).obj v →
      IsFinal (etaleSliceObj hZ U).val.1 (uliftDownMarkedVertex hb v) := by
    rintro _ rfl v hv
    exact isFinal_ulift_iff.1 hv
  exact hCast _ (coherentNerveVertexEquiv_etaleSliceObjPoint hZ U) _ hFinSt

/-- Helper: lift an edge `e : Δ[1] ⟶ Fun(Δ¹, Z)` over `base : Z.Edge X t` to an edge in
`ambientUniversalProjection.{u + 1}.left` over the opposite of `lTopEdge (isInverseImageFunctor_etaleSliceMap hZ base)`. -/
theorem etaleSliceTotalMap_edge_base {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {X t : Z _⦋0⦌} (base : Z.Edge X t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he : e ≫ targetEval Z = SSet.yonedaEquiv.symm base.edge) :
    (liftSimplex e ≫ etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm
          (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ base)).edge ≫ LTop.{u}.ι) ≫
        catInfinity.oppositeIso.hom := by
  rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
  have hLift : liftSimplex e ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
      liftSimplex (SSet.yonedaEquiv.symm base.edge) := by
    dsimp only [liftSimplex]; rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, he]
  rw [hLift, lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge]
  dsimp only [oppositeOfClassifier, opLiftedEdgeMap]
  have hOpInv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
      SSet.opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    ext ⟨⟨n⟩⟩ x; apply stdSimplex.ext; intro i
    change ((x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i.rev.rev).rev.rev = x i
    rw [Fin.rev_rev, Fin.rev_rev]
  have hNat := SSet.opFunctorCompOpFunctorIso.inv.naturality
    (liftSimplex (SSet.yonedaEquiv.symm base.edge))
  change SSet.opFunctorCompOpFunctorIso.inv.app Δ[1] ≫
      SSet.opFunctor.map (SSet.opFunctor.map (liftSimplex (SSet.yonedaEquiv.symm base.edge))) =
    liftSimplex (SSet.yonedaEquiv.symm base.edge) ≫
      SSet.opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) at hNat
  symm
  rw [Category.assoc, Category.assoc, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, ← Category.assoc ((stdSimplex.opIso ⦋1⦌).inv),
    ← Category.assoc ((stdSimplex.opIso ⦋1⦌).inv), hOpInv,
    ← Category.assoc (SSet.opFunctorCompOpFunctorIso.inv.app Δ[1]), hNat,
    Category.assoc, Category.assoc]

theorem etaleSliceTotalMap_edge_source_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X V₀ : Z _⦋0⦌} (a₀ : Z.Edge V₀ X)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) :
    (SSet.yonedaEquiv ((liftSimplex e ≫ etaleSliceTotalMap hZ) ≫
      ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ X).val := by
  have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = stdSimplex.δ (1 : Fin 2) := by
    congr 1; ext i; fin_cases i; rfl
  refine (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) _ 0).symm.trans ?_
  rw [hδ, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_liftSimplex, h0]
  rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
  have hP : liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) = SSet.const (ULift.up X) := by
    dsimp only [liftSimplex]
    rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, arrowVertexOfEdge_target]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hP]
  exact etaleSliceObjPoint_yonedaEquiv_obj hZ X

/-- Helper: extract a concrete edge in `(etaleSliceObj hZ X).val.1` from `straightenedEdge` of any
edge `e : Δ[1] ⟶ Fun(Δ¹, Z)` lying over `base : Z.Edge X t` with endpoints `arrowVertexOfEdge a₀`
and `arrowVertexOfEdge a₁`. -/
def etaleSliceStraightenedEdge {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {X t V₀ V₁ : Z _⦋0⦌} (base : Z.Edge X t)
    (a₀ : Z.Edge V₀ X) (a₁ : Z.Edge V₁ t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he : e ≫ targetEval Z = SSet.yonedaEquiv.symm base.edge)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁)) :
    (etaleSliceObj hZ X).val.1.Edge (etaleSliceStraightenedObj hZ a₀)
      ((etaleSliceMap hZ base).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ a₁)) := by
  let eAmb := liftSimplex e ≫ etaleSliceTotalMap hZ
  have hBase := etaleSliceTotalMap_edge_base hZ base e he
  have hb₀ := etaleSliceTotalMap_edge_source_eq hZ a₀ e h0
  let m : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (etaleSliceObj hZ X).val.1 :=
    straightenedEdge eAmb ≫ eqToHom (congrArg ambVal hb₀)
  refine SSet.Edge.mk (SSet.yonedaEquiv m).down ?_ ?_
  · apply ULift.up.inj
    change (SSet.uliftFunctor.{u + 2, u + 1}.obj (etaleSliceObj hZ X).val.1).δ 1 (SSet.yonedaEquiv m) =
      ULift.up (etaleSliceStraightenedObj hZ a₀)
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ m =
        SSet.const (ULift.up (etaleSliceStraightenedObj hZ a₀)) := by
      dsimp only [m]
      rw [← Category.assoc, δ1_comp_straightenedEdge eAmb, Category.assoc, eqToHom_trans]
      have hv0 : stdSimplex.δ (1 : Fin 2) ≫ eAmb =
          liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ := by
        dsimp only [eAmb]
        rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, h0]
      exact (straightenedVertex_congr hv0).trans (uliftUp_etaleSliceStraightenedObj hZ a₀)
    rw [hSrc, SSet.yonedaEquiv_const]
  · apply ULift.up.inj
    change (SSet.uliftFunctor.{u + 2, u + 1}.obj (etaleSliceObj hZ X).val.1).δ 0 (SSet.yonedaEquiv m) =
      ULift.up ((etaleSliceMap hZ base).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ a₁))
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ m =
        SSet.const (ULift.up ((etaleSliceMap hZ base).app (op ⦋0⦌)
          (etaleSliceStraightenedObj hZ a₁))) := by
      dsimp only [m]
      refine (δ0_comp_straightenedEdge_of_lTopEdge
        (isInverseImageFunctor_etaleSliceMap hZ base) eAmb hBase).trans ?_
      have hv1 : stdSimplex.δ (0 : Fin 2) ≫ eAmb =
          liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁)) ≫ etaleSliceTotalMap hZ := by
        dsimp only [eAmb]
        rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, h1]
      refine (congrArg (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ base))
        ((straightenedVertex_congr hv1).trans (uliftUp_etaleSliceStraightenedObj hZ a₁))).trans ?_
      rw [SSet.const_comp]
      rfl
    rw [hTgt, SSet.yonedaEquiv_const]

theorem yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t V₀ V₁ : Z _⦋0⦌} (base : Z.Edge X t)
    (a₀ : Z.Edge V₀ X) (a₁ : Z.Edge V₁ t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he : e ≫ targetEval Z = SSet.yonedaEquiv.symm base.edge)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁)) :
    straightenedEdge (liftSimplex e ≫ etaleSliceTotalMap hZ) ≫
      eqToHom (congrArg ambVal (etaleSliceTotalMap_edge_source_eq hZ a₀ e h0)) =
      SSet.yonedaEquiv.symm
        (edgeULiftUp.{u + 2} (etaleSliceStraightenedEdge hZ base a₀ a₁ e he h0 h1)).edge := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  dsimp only [etaleSliceStraightenedEdge, edgeULiftUp]
  rfl

theorem arrowSliceDiagEdge_δ1 {Z : SSet.{u + 1}} {X t : Z _⦋0⦌} (f : Z.Edge X t) :
    stdSimplex.δ (1 : Fin 2) ≫ arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id X)) := by
  rw [arrowVertexOfEdge_id_eq]
  dsimp only [arrowSliceDiagEdge]
  rw [← curry_natural_left]
  congr 1
  have hMap : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ arrowSliceDiagMap =
      snd (Δ[1] : SSet.{u + 1}) Δ[0] ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    apply stdSimplex.ext; intro i
    change (if stdSimplex.objEquiv a i = 0 then 0 else (1 : Fin 2).succAbove (stdSimplex.objEquiv b i)) =
      (1 : Fin 2).succAbove (stdSimplex.objEquiv b i)
    have hb0 : stdSimplex.objEquiv b i = 0 := Fin.eq_zero _
    rw [hb0]; split_ifs <;> rfl
  rw [← Category.assoc, hMap, Category.assoc, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

theorem arrowSliceDiagEdge_δ0 {Z : SSet.{u + 1}} {X t : Z _⦋0⦌} (f : Z.Edge X t) :
    stdSimplex.δ (0 : Fin 2) ≫ arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge f) := by
  dsimp only [arrowVertexOfEdge, arrowSliceDiagEdge]
  rw [Equiv.symm_apply_apply, ← curry_natural_left]
  congr 1
  have hMap : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ arrowSliceDiagMap =
      fst (Δ[1] : SSet.{u + 1}) Δ[0] := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    apply stdSimplex.ext; intro i
    change (if stdSimplex.objEquiv a i = 0 then 0 else (0 : Fin 2).succAbove (stdSimplex.objEquiv b i)) =
      stdSimplex.objEquiv a i
    have hb0 : stdSimplex.objEquiv b i = 0 := Fin.eq_zero _
    rw [hb0]
    generalize stdSimplex.objEquiv a i = k; fin_cases k <;> rfl
  rw [← Category.assoc, hMap]

/-- The diagonal section `α_f : 1_X ⟶ (etaleSliceMap hZ f)(U_f)` for any edge `f : Z.Edge X t`. -/
def etaleSliceDiagSection {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {X t : Z _⦋0⦌} (f : Z.Edge X t) :
    (etaleSliceObj hZ X).val.1.Edge (etaleSliceFinalObj hZ X)
      ((etaleSliceMap hZ f).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)) :=
  etaleSliceStraightenedEdge hZ f (SSet.Edge.id X) f
    (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge))
    (arrowSliceDiagEdge_targetEval _) (arrowSliceDiagEdge_δ1 f) (arrowSliceDiagEdge_δ0 f)

/-- The triangle section `β_Δ : 1_W ⟶ (etaleSliceMap hZ w)(U_f)` induced by a composition 2-simplex
`hΔ : g.CompStruct f w` (`W ──g──▶ X ──f──▶ t`). -/
def etaleSliceTriangleSection {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌} {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    (etaleSliceObj hZ W).val.1.Edge (etaleSliceFinalObj hZ W)
      ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)) :=
  etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f
    (stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle (SSet.yonedaEquiv.symm hΔ.simplex))
    (by rw [Category.assoc, arrowSliceTriangle_targetEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁])
    (by
      rw [arrowVertexOfEdge_id_eq, ← Category.assoc]
      have h11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h11, vertex0_arrowSliceTriangle]
      congr 2
      rw [← h11, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁,
        w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (by
      dsimp only [arrowVertexOfEdge]
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      have h01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h01, vertex2_arrowSliceTriangle, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀])

/-! ### Section 3: Section matching for `etaleSliceUnderPoint` -/

/-- **Section matching for `etaleSliceUnderPoint`:** the undercategory point
`etaleSliceUnderPoint hZ hΔ` matches `etaleSliceDiagSection hZ f` with
`etaleSliceTriangleSection hZ hΔ`. -/
theorem etaleSliceUnderPoint_matchesSections {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌} {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    (etaleSliceUnderPoint hZ hΔ).MatchesSections (etaleSliceUnderPoint_hasFunctor hZ hΔ)
      (etaleSliceDiagSection hZ f) (etaleSliceTriangleSection hZ hΔ) := by
  let Δ := SSet.yonedaEquiv.symm hΔ.simplex
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left :=
    liftSimplex (arrowSliceTriangle Δ) ≫ etaleSliceTotalMap hZ
  have hτ : τ ≫ ambientUniversalProjection.{u + 1}.hom =
      lTopUnderPointAmbientSimplex (etaleSliceUnderPoint hZ hΔ) := by
    dsimp only [τ]
    rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
    have hLift : liftSimplex (arrowSliceTriangle Δ) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) = liftSimplex Δ := by
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, arrowSliceTriangle_targetEval]
    rw [hLift, lTopUnderPointAmbientSimplex_etaleSliceUnderPoint]
  let e₀₁ := etaleSliceStraightenedEdge hZ g (SSet.Edge.id W) (SSet.Edge.id X)
    (stdSimplex.δ (2 : Fin 3) ≫ arrowSliceTriangle Δ)
    (by rw [Category.assoc, arrowSliceTriangle_targetEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂])
    (by
      rw [arrowVertexOfEdge_id_eq, ← Category.assoc]
      have h12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h12, vertex0_arrowSliceTriangle]
      congr 2
      rw [← h12, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂,
        g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (by
      rw [arrowVertexOfEdge_id_eq, ← Category.assoc]
      have h02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h02, vertex1_arrowSliceTriangle]
      congr 2
      rw [← h02, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂,
        g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  refine lTopUnderPoint_matchesSections_of_twoSimplex (etaleSliceUnderPoint hZ hΔ)
    (etaleSliceUnderPoint_hasFunctor hZ hΔ) τ hτ
    (etaleSliceDiagSection hZ f) (etaleSliceTriangleSection hZ hΔ) e₀₁ ?_ ?_ ?_ ?_
  · have h2 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ =
        liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge f)) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τ]
      rw [← Category.assoc]
      have hL : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫
          liftSimplex (arrowSliceTriangle Δ) =
          liftSimplex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫
            arrowSliceTriangle Δ) := by
        dsimp only [liftSimplex]; rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]; rfl
      rw [hL, vertex2_arrowSliceTriangle, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀]
      rfl
    exact (straightenedVertex_congr h2).trans (uliftUp_etaleSliceStraightenedObj hZ f)
  · have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
        liftSimplex (stdSimplex.δ (2 : Fin 3) ≫ arrowSliceTriangle Δ) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τ]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex]
    exact (straightenedEdge_congr hδ2).trans (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ g _ _ _ _ _ _)
  · have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
        liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge)) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τ]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, δ0_arrowSliceTriangle,
        stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀]
    exact (straightenedEdge_congr hδ0).trans (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ f _ _ _ _ _ _)
  · have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
        liftSimplex (stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle Δ) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τ]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex]
    exact (straightenedEdge_congr hδ1).trans (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ w _ _ _ _ _ _)

end

end HigherToposTheory.EtaleRepresentableUniversal
