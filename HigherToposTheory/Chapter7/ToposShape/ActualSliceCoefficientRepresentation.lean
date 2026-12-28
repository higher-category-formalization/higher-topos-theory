module

public import HigherToposTheory.Chapter7.ToposShape.UniversalClassifierIdentityCoeff
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# Representable coefficients in the certified Cartesian chart

The universal marked coefficient comparison transports a whole bivariate
coefficient section to a representable section over the same classifier.
-/


public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.LeftExactInfinityCategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The universal marked coefficient comparison pulled back along the
specified classifier, with its literal strict-pullback presentations. -/
def classifierCoefficientComparisonOver {S : SSet.{v + 1}} (χ : S ⟶ catInfinity.{v}.op)
    (D : SmallQuasicategory.{v}) :
    classifierCoefficientOver χ D ⟶
      Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D) (cartesianClassifierPullback χ)) :=
  (classifierCoefficientOverBaseChangeIso χ D).hom ≫
    (Over.pullback χ).map (classifierCoefficientPullbackMap (𝟙 catInfinity.{v}.op) D) ≫
    (coefficientProjectionBaseChangeIso (catInfinity.lift D)
      (cartesianClassifierPullback (𝟙 catInfinity.{v}.op)) χ).hom ≫
    coefficientProjectionPost (catInfinity.lift D) (cartesianClassifierPullbackBaseChangeIso χ).hom

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCoefficientComparisonOver_pointwise {S : SSet.{v + 1}}
    (χ : S ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v}) :
    RightFibrationPointwiseEquivalence (classifierCoefficientComparisonOver χ D) := by
  let B := catInfinity.{v}.op
  let K := catInfinity.lift D
  let Z := cartesianClassifierPullback (𝟙 B)
  let Z' := cartesianClassifierPullback χ
  let W := (Over.pullback (MarkedSSet.sharp.map χ)).obj Z
  let P := classifierCoefficientOver χ D
  let P₀ := classifierCoefficientOver (𝟙 B) D
  let Q₀ := Over.mk (MarkedSSet.coefficientProjection K Z)
  let Q := Over.mk (MarkedSSet.coefficientProjection K Z')
  let R := Over.mk (MarkedSSet.coefficientProjection K W)
  let M := classifierCoefficientComparisonOver χ D
  have : B.Quasicategory := quasicategory_op
  have hp₀ : rightFibrations P₀.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hp : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hq₀ : rightFibrations Q₀.hom :=
    MarkedSSet.rightFibrations_coefficientProjection K _ (cartesianClassifierPullback_rlp (𝟙 B))
  have hz' : MarkedSSet.markedAnodyne.rlp Z'.hom := cartesianClassifierPullback_rlp χ
  have hq : rightFibrations Q.hom := MarkedSSet.rightFibrations_coefficientProjection K _ hz'
  have hw : MarkedSSet.markedAnodyne.rlp W.hom := MarkedSSet.markedAnodyne.rlp.of_isPullback
    (IsPullback.of_hasPullback _ _) (cartesianClassifierPullback_rlp (𝟙 B))
  have hr : rightFibrations R.hom := MarkedSSet.rightFibrations_coefficientProjection K _ hw
  have hp₁ : rightFibrations ((Over.pullback χ).obj P₀).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp₀
  have hq₁ : rightFibrations ((Over.pullback χ).obj Q₀).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq₀
  have hM : RightFibrationPointwiseEquivalence M :=
    rightFibrationPointwiseEquivalence_comp hp hp₁ hq
      (rightFibrationPointwiseEquivalence_of_iso (classifierCoefficientOverBaseChangeIso χ D))
      (rightFibrationPointwiseEquivalence_comp hp₁ hq₁ hq
        (rightFibrationPointwiseEquivalence_baseChange χ hp₀ hq₀
          (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap (𝟙 B) D))
        (rightFibrationPointwiseEquivalence_comp hq₁ hr hq
          (rightFibrationPointwiseEquivalence_of_iso (coefficientProjectionBaseChangeIso K Z χ))
          (rightFibrationPointwiseEquivalence_coefficientProjectionPost_of_iso K hw hz'
            (cartesianClassifierPullbackBaseChangeIso χ))))
  exact hM

set_option backward.isDefEq.respectTransparency false in
/-- A section of the full marked coefficient fibration has a single
representable section whose evaluation is homotopic to it over the base. -/
theorem exists_classifierCoefficientSection_homotopicOver {S : SSet.{v + 1}}
    (χ : S ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v})
    (s : Over.mk (𝟙 S) ⟶ Over.mk
      (MarkedSSet.coefficientProjection (catInfinity.lift D) (cartesianClassifierPullback χ))) :
    ∃ r : Over.mk (𝟙 S) ⟶ classifierCoefficientOver χ D,
      SimplicialHomotopicOver (r ≫ classifierCoefficientComparisonOver χ D) s := by
  let M := classifierCoefficientComparisonOver χ D
  have : catInfinity.{v}.op.Quasicategory := quasicategory_op
  have hp : rightFibrations (classifierCoefficientOver χ D).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hq := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift D) _
    (cartesianClassifierPullback_rlp χ)
  have hM := classifierCoefficientComparisonOver_pointwise χ D
  obtain ⟨r, _, H⟩ := ((rightFibrationPointwiseEquivalence_tfae M hp hq).out 1 2).1 hM
  refine ⟨s ≫ r, ?_⟩
  simpa only [Category.assoc, Category.comp_id] using H.precomp s

set_option backward.isDefEq.respectTransparency false in
/-- A classified pullback functor is inverse image exactly when the reversed
classifier edge belongs to the geometric-morphism subcategory. -/
theorem mem_LTop_reversedEdge_iff_inverseImage_associatedRight
    (e : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    (h0 : SSet.opObjEquiv (edgeVertex e 0) ∈ LTop.{u}.obj (op ⦋0⦌))
    (h1 : SSet.opObjEquiv (edgeVertex e 1) ∈ LTop.{u}.obj (op ⦋0⦌))
    {g : pullback (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
        (edgeEndpointPoint e 1) ⟶
      pullback (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
        (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge
      (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom e).IsAssociatedRight g) :
    SSet.yonedaEquiv (opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) ∈
        LTop.{u}.obj (op ⦋1⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u} g ∧ IsLeftExact g := by
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1} :=
    opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      eL = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj C.1).Quasicategory := (quasicategory_ulift_iff _).2 C.2
  let : (U.obj D.1).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let Z := cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)
  have : InnerFibration Z.hom.hom := classifiesLargeCartesianFibration_universal.{u}.1.innerFibration
  have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have hEq : AreEquivalentFunctors g (U.map F) :=
    classifiesLargeCartesianFibration_universal.{u}.areEquivalentFunctors_edge e hg hF
  have hC : IsInfinityTopos.{u, u + 1} C.1 := by
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ eL = SSet.const (catInfinity.vertexEquiv.symm C) := by
      rw [hF]; exact catInfinityEdgeOf_source_local F
    have hEqV : catInfinity.vertexEquiv.symm C = SSet.opObjEquiv (edgeVertex e 1) := by
      have := congrArg SSet.yonedaEquiv (hSrc.symm.trans (opEdgeMap_comp_opOpIso_δ e 1))
      simpa [SSet.yonedaEquiv_const] using this
    rw [mem_LTop_vertex_iff, ← hEqV, Equiv.apply_symm_apply] at h1
    exact h1
  have hD : IsInfinityTopos.{u, u + 1} D.1 := by
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ eL = SSet.const (catInfinity.vertexEquiv.symm D) := by
      rw [hF]; exact catInfinityEdgeOf_target_local F
    have hEqV : catInfinity.vertexEquiv.symm D = SSet.opObjEquiv (edgeVertex e 0) := by
      have := congrArg SSet.yonedaEquiv (hTgt.symm.trans (opEdgeMap_comp_opOpIso_δ e 0))
      simpa [SSet.yonedaEquiv_const] using this
    rw [mem_LTop_vertex_iff, ← hEqV, Equiv.apply_symm_apply] at h0
    exact h0
  change SSet.yonedaEquiv eL ∈ LTop.{u}.obj (op ⦋1⦌) ↔ _
  rw [hF, mem_LTop_catInfinityEdgeOf_iff, hEq.preservesSmallColimits_iff, hEq.isLeftExact_iff,
    preservesSmallColimits_ulift_iff.{u, u + 1} F, isLeftExact_ulift_iff F]
  constructor
  · rintro ⟨_, _, hCol, hFin⟩
    exact ⟨hCol, (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).2 hFin⟩
  · rintro ⟨hCol, hLex⟩
    exact ⟨hC, hD, hCol, (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).1 hLex⟩

end
end HigherToposTheory.ToposShape
