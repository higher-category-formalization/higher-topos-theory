module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierFinality
public import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
import HigherToposTheory.Chapter6.LTopRTopDuality

/-!
# Full faithfulness of the printed slice diagram

The map from the represented right fibration gives the actual map on
right mapping spaces. Passing through the duality retains this property
on the supplied diagram in right-adjoint variance.
-/

public section
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ToposShape

set_option backward.isDefEq.respectTransparency false in
/-- The literal opposite classifier is fully faithful on the lifted space base. -/
theorem isFullyFaithful_actualSliceOppositeBase
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    SimplicialMap.IsFullyFaithful (actualSliceOppositeBase ψ) := by
  let B := sliceClassifierSpaces.{u}
  let b := actualSliceOppositeBase ψ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap b).2
  intro x y
  obtain ⟨L⟩ := y
  let k : B _⦋0⦌ := ULift.up L
  let t : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
  let s : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const x
  let p := simplicialOvercategoryProjection t
  let q := simplicialOvercategoryProjection (t ≫ b)
  let a := actualSliceClassifierSliceMap ψ L
  let f : pullback p s ⟶ pullback (pullback.snd q b) s := ((Over.pullback s).map a).left
  have hf : HasSimplicialHomotopyInverse f :=
    rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap hψ L s
  let e := pullbackLeftPullbackSndIso q b s
  let j := simplicialOvercategoryFiberCongr (r := t ≫ b) (SSet.const_comp k b) (SSet.const_comp x b)
  have he : (f ≫ e.hom) ≫ j.hom = HigherToposTheory.rightMappingSpaceMap b x k := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom, ← rightMappingSpaceHomEquiv_val]
    conv_rhs => rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMap b x k),
      HigherToposTheory.rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_val]
    rw [simplicialOvercategoryFiberHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, Category.id_comp]
    have hfst : (f ≫ e.hom) ≫ pullback.fst q (s ≫ b) =
        pullback.fst p s ≫ simplicialOvercategoryPostcomp t b := by
      simp [f, e, pullbackLeftPullbackSndIso, a, actualSliceClassifierSliceMap, p, q, t, b, k]
    rw [hfst, simplicialOvercategoryHomEquiv_postcomp]
  change HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap b x k)
  rw [← he, Category.assoc]
  let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  let : (pullback p s).KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection t)) _
  let : (pullback (pullback.snd q b) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations.pullback_snd _ _ hq) _
  let : (pullback q (s ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hq _
  let : (HigherToposTheory.rightMappingSpace (b.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) k)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_comp_v hf (hasSimplicialHomotopyInverse_of_isIso (e.hom ≫ j.hom))

/-- The printed slice functor in right-adjoint variance is fully faithful. -/
theorem isFullyFaithful_representableSliceFunctor
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    SimplicialMap.IsFullyFaithful (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := by
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let a : (LTop.{u} : SSet.{u + 2}).op ⟶ (rTop.{u} : SSet.{u + 2}) := opFunctor.map lTopToRTopOp.{u} ≫ (opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).hom
  have ha : categoricalEquivalences a := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 isCategoricalEquivalence_lTopToRTopOp.categoricalEquivalences)
    (categoricalEquivalences.of_isIso _)
  have h := (isFullyFaithful_actualSliceOppositeBase hψ).comp
    (((SimplicialMap.isGeometricEquivalence_iff a).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences a ha)).1)
  simpa only [SuppliedRepresentableSliceFunctor.ofLTop, dualizeLTopDiagram,
    Functor.map_comp, Category.assoc, actualSliceOppositeBase, a] using! h

/-- Each value of this same functor represents the original space slice. -/
theorem nonempty_iso_representableSliceFunctor_spaceSliceVertex
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk
      ((SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop.app (op ⦋0⦌) (ULift.up K)) ≅
      HomotopyCategory.mk (spaceSliceVertex K)) := by
  let a : (LTop.{u} : SSet.{u + 2}).op ⟶ (rTop.{u} : SSet.{u + 2}) := opFunctor.map lTopToRTopOp.{u} ≫ (opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).hom
  have he : (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop = actualSliceOppositeBase ψ ≫ a := by
    simp only [SuppliedRepresentableSliceFunctor.ofLTop, dualizeLTopDiagram,
      Functor.map_comp, Category.assoc, actualSliceOppositeBase, a]
    rfl
  let v := lTopVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)
  have hv : a.app (op ⦋0⦌) (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)) =
      spaceSliceVertex K := by
    change opObjEquiv (lTopToRTopOp.app (op ⦋0⦌) v) = _
    rw [lTopToRTopOp_vertex, Equiv.apply_symm_apply]
    rfl
  have h := (areHomotopic_actualSliceOppositeBase_point hψ K).comp_right a
  rw [Category.assoc, ← he, SSet.const_comp (lTopOpVertex _ _) a, hv] at h
  erw [SSet.const_comp (ULift.up K) (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop] at h
  simpa using h.nonempty_iso_app (stdSimplex.obj₀Equiv.symm 0)

end HigherToposTheory.ToposShape
