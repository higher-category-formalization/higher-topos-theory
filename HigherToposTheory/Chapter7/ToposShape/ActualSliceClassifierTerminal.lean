module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams

/-!
# The actual slice classifier at a terminal space

The literal postcomposition map between relative overcategories is a pointwise
equivalence at each terminal space.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem isFinal_of_homotopic_const {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) (SSet.const y))
    (hy : IsFinal C y) : IsFinal C x := by
  obtain ⟨e, h₀, h₁, h⟩ := exists_equivalenceEdge_of_areHomotopic_const h
  have hI : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 h
  have h₀' : C.δ (1 : Fin 2) (SSet.yonedaEquiv e) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_zero e]
    change SSet.yonedaEquiv (SSet.const (edgeVertex e 0)) = x
    rw [SSet.yonedaEquiv_const, h₀]
  have h₁' : C.δ (0 : Fin 2) (SSet.yonedaEquiv e) = y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_one e]
    change SSet.yonedaEquiv (SSet.const (edgeVertex e 1)) = y
    rw [SSet.yonedaEquiv_const, h₁]
  exact isFinal_of_nonempty_iso hy ⟨(eqToIso (congrArg HomotopyCategory.mk h₁')).symm ≪≫
    (asIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))).symm ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₀')⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_actualSliceClassifierValue_of_isFinal
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    {p : spaces.{u} _⦋0⦌} (hp : IsFinal spaces.{u} p) :
    IsFinal (LTop.{u} : SSet.{u + 2}).op
      ((actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up p)) := by
  let X := spaceSliceTopos p
  let hX := isInfinityTopos_spaceSliceTopos p
  let a := lTopVertex X hX
  let z := lTopVertex spaces.{u} isInfinityTopos_spaces.{u}
  let C := catInfinity.vertexEquiv a.val
  let D := catInfinity.vertexEquiv z.val
  have hC : C.1 = X := congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv _)
  have hD : D.1 = spaces.{u} := congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv _)
  let t : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const p
  let f := simplicialOvercategoryProjection t
  have hf : categoricalEquivalences f :=
    categoricalEquivalence_of_rlp_monomorphisms (by
      rw [SSet.rlp_monomorphisms]
      exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection p).1 hp)
  let g : C.1 ⟶ D.1 := eqToHom hC ≫ f ≫ eqToHom hD.symm
  have hg : categoricalEquivalences g := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences.comp_mem _ _ hf
      (categoricalEquivalences.of_isIso _))
  have h := areHomotopic_lTopPoints_of_equivalence a z g hg
  have hOp := h.op.comp_left (stdSimplex.opIso ⦋0⦌).inv
  rw [opFunctor_map_const_vertex, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc] at hOp
  have hF := (isInitial_iff_isFinal_op spacesLTopVertex.{u}).1 isInitial_spaces_LTop.{u}
  have hZ : IsFinal (LTop.{u} : SSet.{u + 2}).op (SSet.opObjEquiv.symm z) := by
    rw [show z = spacesLTopVertex.{u} from lTopVertex_spaces]
    exact hF
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hPoint := areHomotopic_actualSliceOppositeBase_point hψ p
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up p
  change AreHomotopic (SSet.const k ≫ actualSliceOppositeBase ψ) _ at hPoint
  rw [SSet.const_comp] at hPoint
  exact isFinal_of_homotopic_const (hPoint.trans hOp) hZ

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the terminal space the literal postcomposition map is pointwise
an equivalence, since both of its relative overcategories are terminal. -/
theorem rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    {p : spaces.{u} _⦋0⦌} (hp : IsFinal spaces.{u} p) :
    RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ p) := by
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up p
  let b := actualSliceOppositeBase ψ
  let x := b.app (op ⦋0⦌) k
  let t : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const k
  let f := actualSliceClassifierSliceMap ψ p
  let q := simplicialOvercategoryProjection (t ≫ b)
  let π := simplicialOvercategoryProjection t
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hFin : IsFinal sliceClassifierSpaces.{u} k := (isFinal_ulift_iff (x := p)).2 hp
  have hπ : trivialKanFibrations π :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection k).1 hFin
  have hFin' : IsFinal (LTop.{u} : SSet.{u + 2}).op x :=
    isFinal_actualSliceClassifierValue_of_isFinal hψ hp
  have ht : t ≫ b = SSet.const x := SSet.const_comp k b
  have hq : trivialKanFibrations q := by
    change trivialKanFibrations (simplicialOvercategoryProjection (t ≫ b))
    rw [ht]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).1 hFin'
  have hq' : trivialKanFibrations (pullback.snd q b) := trivialKanFibrations.pullback_snd _ _ hq
  have hCatπ : categoricalEquivalences π :=
    categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact hπ)
  have hCatq : categoricalEquivalences (pullback.snd q b) :=
    categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact hq')
  have hRπ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection t)
  have hRq := rightFibrations.pullback_snd q b ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection (t ≫ b)))
  apply (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence f hRπ hRq).2
  refine .of_categoricalEquivalences _ (categoricalEquivalences.of_postcomp f.left _ hCatq ?_)
  change categoricalEquivalences (f.left ≫ ((Over.pullback b).obj (Over.mk q)).hom)
  rw [Over.w f]
  exact hCatπ

end
end HigherToposTheory.ToposShape
