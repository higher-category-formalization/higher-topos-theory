module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients

/-!
# Canonical section pairs from the actual marked classifier

A coefficient equivalence at the represented identity changes the fixed
coefficient of the actual marked section to the canonical slice coefficient.
It gives a pointwise equivalence to the canonical section-pair right
fibration. Its arrow coordinate agrees by homotopy with the marked arrow
on a source with a right-anodyne point.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.LeftExactInfinityCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

/-- The opposite canonical slice unit in the lifted coefficient category. -/
def spaceSliceOppositeUnit (K : spaces.{u} _⦋0⦌) :
    (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op :=
  spaceSliceUnitEdgeOp K

private theorem yonedaEquiv_opEdgeMap_actualSlice {X : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (opEdgeMap f) = SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  have hEdge : (opEdge (Edge.mk' (SSet.yonedaEquiv f))).edge = SSet.yonedaEquiv (opEdgeMap f) := by
    rw [opEdge_edge]
    change opObjEquiv.symm (f.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      opObjEquiv.symm (f.app (op ⦋1⦌)
        (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    congr 2
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [← hEdge, opEdge_edge]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceCanonicalCoefficientChart_arrow
    (K : spaces.{u} _⦋0⦌) {W : SSet.{u + 2}} :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let q := overcategoryToFixedTargetArrowFiber d
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    ∀ J : U.obj P ⟶ W,
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ J
      let β := opEdgeMap (r ≫ α)
      spaceSliceUnitEdgeOp K ≫ actualSliceCanonicalCoefficientChart K J = β := by
  intro d P U q r J α β
  let A := spaceSliceTopos K
  let e := actualSliceCanonicalUnitEdge K
  let f := SSet.yonedaEquiv.symm e.edge
  let w := r ≫ U.map f
  have hα : r ≫ α = w ≫ U.map q ≫ J := by
    have he : SSet.yonedaEquiv.symm (e.map q).edge = f ≫ q :=
      (SSet.yonedaEquiv_symm_comp e.edge q).symm
    change r ≫ U.map (SSet.yonedaEquiv.symm (e.map q).edge) ≫ J = _
    rw [he, Functor.map_comp]
    simp only [w, Category.assoc]
  have hW : opEdgeMap w = spaceSliceUnitEdgeOp K ≫ (uliftOpIsoLocal A).inv := by
    apply SSet.yonedaEquiv.injective
    have hw : SSet.yonedaEquiv w = ULift.up e.edge := yonedaEquiv_uliftStdIso_inv_comp e.edge
    have hK : SSet.yonedaEquiv (spaceSliceUnitEdgeOp K) = ULift.up (SSet.opObjEquiv.symm e.edge) :=
      yonedaEquiv_uliftStdIso_inv_comp (SSet.opObjEquiv.symm e.edge)
    calc
      SSet.yonedaEquiv (opEdgeMap w) = SSet.opObjEquiv.symm (SSet.yonedaEquiv w) :=
        yonedaEquiv_opEdgeMap_actualSlice w
      _ = SSet.opObjEquiv.symm (ULift.up e.edge) := congrArg SSet.opObjEquiv.symm hw
      _ = SSet.yonedaEquiv (spaceSliceUnitEdgeOp K ≫ (uliftOpIsoLocal A).inv) := by
        rw [SSet.yonedaEquiv_comp, hK]
        rfl
  have hNat : (uliftOpIsoLocal A).inv ≫ SSet.opFunctor.map (U.map q) =
      U.map (SSet.opFunctor.map q) ≫ (uliftOpIsoLocal P).inv := rfl
  change spaceSliceUnitEdgeOp K ≫ (U.map (SSet.opFunctor.map q) ≫
    (uliftOpIsoLocal P).inv ≫ SSet.opFunctor.map J) = opEdgeMap (r ≫ α)
  rw [hα]
  unfold opEdgeMap
  simp only [Functor.map_comp]
  have hEqual : (stdSimplex.opIso (⦋1⦌ : SimplexCategory)).inv ≫ SSet.opFunctor.map w =
      spaceSliceUnitEdgeOp K ≫ (uliftOpIsoLocal A).inv := hW
  rw [← Category.assoc _ (SSet.opFunctor.map w), hEqual]
  simp only [Category.assoc]
  rw [← Category.assoc ((uliftOpIsoLocal A).inv), hNat, Category.assoc]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_actualSliceCanonicalCoefficientChart
    (K : spaces.{u} _⦋0⦌) {W : SSet.{u + 2}} [W.Quasicategory] :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    ∀ J : U.obj P ⟶ W, categoricalEquivalences J →
      categoricalEquivalences (actualSliceCanonicalCoefficientChart K J) := by
  intro d P U J hJ
  let q := overcategoryToFixedTargetArrowFiber d
  let : (spaceSliceTopos K).Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  let : P.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hq : categoricalEquivalences q := categoricalEquivalences_overcategoryToFixedTargetArrowFiber d
  change categoricalEquivalences
    (U.map (SSet.opFunctor.map q) ≫ (uliftOpIsoLocal P).inv ≫ SSet.opFunctor.map J)
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map ((categoricalEquivalences_op_iff q).2 hq))
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      ((categoricalEquivalences_op_iff _).2 hJ))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_equivalent_actualCanonicalMarkedArrow
    (K : spaces.{u} _⦋0⦌) {D : SmallQuasicategory.{u + 1}}
    {W V : SSet.{u + 2}} [W.Quasicategory] [V.Quasicategory] :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let q := overcategoryToFixedTargetArrowFiber d
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    ∀ (d₀ : U.obj P ⟶ W) (e : U.obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D)
      (G : U.obj D.1.op ⟶ V) (J : W.op ⟶ V),
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
      let a := opEdgeMap (r ≫ e) ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv
      categoricalEquivalences d₀ → categoricalEquivalences G → categoricalEquivalences J →
      AreHomotopic (SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv ≫ G)
        (SSet.opFunctor.map α ≫ J) →
      ∃ E : U.obj (spaceSliceTopos K).op ⟶ U.obj D.1.op,
        categoricalEquivalences E ∧
        AreHomotopic (E ≫ G) (actualSliceCanonicalCoefficientChart K d₀ ≫ J) ∧
        AreHomotopic (spaceSliceUnitEdgeOp K ≫ E) a := by
  intro d P U q r d₀ e G J α a hd₀ hG hJ h
  let C := actualSliceCanonicalCoefficientChart K d₀
  let β := opEdgeMap (r ≫ α)
  let n := (stdSimplex.opIso (⦋1⦌ : SimplexCategory)).inv ≫ SSet.opFunctor.map r
  let : D.1.Quasicategory := D.2
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let : (catInfinity.lift D).op.Quasicategory := quasicategory_op
  let : (U.obj D.1.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : W.op.Quasicategory := quasicategory_op
  obtain ⟨I, hGI, hIG⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hG
  have hI : categoricalEquivalences I := (categoricalEquivalences_iff_exists_inverse _).2 ⟨G, hIG, hGI⟩
  have hD : AreHomotopic (G ≫ I) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hGI
  have hV : AreHomotopic (I ≫ G) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hIG
  let E := C ≫ J ≫ I
  have hC := categoricalEquivalences_actualSliceCanonicalCoefficientChart K d₀ hd₀
  refine ⟨E, categoricalEquivalences.comp_mem _ _ hC (categoricalEquivalences.comp_mem _ _ hJ hI), ?_, ?_⟩
  · simpa only [E, Category.assoc, Category.comp_id] using hV.comp_left (C ≫ J)
  · have h' : AreHomotopic (β ≫ J) (a ≫ G) := by
      have ha : a = n ≫ SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv := by
        simp only [a, n, opEdgeMap, Functor.map_comp, Category.assoc]
      have hβ : β = n ≫ SSet.opFunctor.map α := by
        simp only [β, n, opEdgeMap, Functor.map_comp, Category.assoc]
      rw [ha, hβ]
      simpa only [Category.assoc] using h.symm.comp_left n
    have h₀ := h'.comp_right I
    have h₁ := hD.comp_left a
    have hEq : spaceSliceUnitEdgeOp K ≫ C = β := actualSliceCanonicalCoefficientChart_arrow K d₀
    have hE : spaceSliceUnitEdgeOp K ≫ E = β ≫ J ≫ I := by
      change spaceSliceUnitEdgeOp K ≫ C ≫ J ≫ I = _
      rw [← Category.assoc, ← Category.assoc, hEq, Category.assoc]
    rw [hE]
    simp only [Category.assoc] at h₀ h₁
    exact h₀.trans h₁

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationPointwiseEquivalence_coefficientProjectionPre_of_equivalence
    {S C D : SSet.{v}} {Z : MarkedSSetOver S}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (k : C ⟶ D)
    (hk : categoricalEquivalences k) :
    RightFibrationPointwiseEquivalence (coefficientProjectionPre k Z) := by
  intro s
  let V := pullback Z.hom.hom s
  let f := coefficientProjectionPre k Z
  let p := ((Over.pullback s).map f).left
  let i := coefficientFiberCoreIso C Z hZ s
  let j := coefficientFiberCoreIso D Z hZ s
  let a := (pre k).app V
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have hC := MarkedSSet.rightFibrations_coefficientProjection C Z hZ
  have hD := MarkedSSet.rightFibrations_coefficientProjection D Z hZ
  let : (pullback (MarkedSSet.coefficientProjection C Z) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hC _
  let : (pullback (MarkedSSet.coefficientProjection D Z) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hD _
  let : (pullback (Over.mk (MarkedSSet.coefficientProjection C Z)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hC _
  let : (pullback (Over.mk (MarkedSSet.coefficientProjection D Z)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hD _
  let : ((Over.pullback s).obj (Over.mk (MarkedSSet.coefficientProjection C Z))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hC _
  let : ((Over.pullback s).obj (Over.mk (MarkedSSet.coefficientProjection D Z))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hD _
  let : (equivalenceCore ((ihom C).obj V) : SSet.{v}).KanComplex := kanComplex_of_iso i
  let : (equivalenceCore ((ihom D).obj V) : SSet.{v}).KanComplex := kanComplex_of_iso j
  let : InnerFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have ha : categoricalEquivalences a :=
    ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences k hk).functorSimplicialSet_precomp V).categoricalEquivalences
  have hp : p ≫ i.hom = j.hom ≫ equivalenceCoreMap a := coefficientFiberCoreIso_natural_pre k Z hZ s
  have hb : HasSimplicialHomotopyInverse (p ≫ i.hom) := by
    rw [hp]
    exact hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso j.hom)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences ha)
  exact hasSimplicialHomotopyInverse_of_comp_right_v (hasSimplicialHomotopyInverse_of_isIso i.hom) hb

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_equivalentRestrictedMarkedCoefficientPre
    (A B : SSet.{u + 1}) (hA : IsInfinityTopos.{u, u + 1} A) (hB : IsInfinityTopos.{u, u + 1} B)
    (k : (SSet.uliftFunctor.{u + 2, u + 1}).obj A.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj B.op)
    (hk : categoricalEquivalences k) :
    ∃ f : Over.mk (lTopInverseImageCoeffProj B) ⟶ Over.mk (lTopInverseImageCoeffProj A),
      RightFibrationPointwiseEquivalence f ∧
      f ≫ lTopInverseImageCoefficientInclusion A =
        lTopInverseImageCoefficientInclusion B ≫ coefficientProjectionPre k lTopMarkedFibration.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Z := lTopMarkedFibration.{u}
  let hZ := rlp_lTopMarkedFibration.{u}
  let p := MarkedSSet.coefficientProjection (U.obj B.op) Z
  let q := MarkedSSet.coefficientProjection (U.obj A.op) Z
  let f := coefficientProjectionPre k Z
  have hp : rightFibrations p := MarkedSSet.rightFibrations_coefficientProjection _ _ hZ
  have hq : rightFibrations q := MarkedSSet.rightFibrations_coefficientProjection _ _ hZ
  have hf : RightFibrationPointwiseEquivalence f :=
    rightFibrationPointwiseEquivalence_coefficientProjectionPre_of_equivalence hZ k hk
  refine exists_vertexRestrictionMap hp hq f hf (isInverseImageCoeffVertex B) (isInverseImageCoeffVertex A)
    (isInverseImageCoeffVertex_fiber_edge A hA) ?_
  intro x
  let y := f.left.app (op ⦋0⦌) x
  have hb : q.app (op ⦋0⦌) y = p.app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app f.w (op ⦋0⦌)) x
  let j := eqToIso (congrArg (fun z ↦ pullback Z.hom.hom
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) z)) hb)
  have he : AreEquivalentFunctors (coefficientVertexFunctor hZ y) (coefficientVertexFunctor hZ x) :=
    ⟨k, j.hom, hk, categoricalEquivalences.of_isIso _, by
      rw [show coefficientVertexFunctor hZ y ≫ j.hom = k ≫ coefficientVertexFunctor hZ x from
        coefficientVertexFunctor_pre_local k hZ x]
      exact .refl _⟩
  let : A.Quasicategory := hA.quasicategory
  let : B.Quasicategory := hB.quasicategory
  let : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : (U.obj B.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : (U.obj A.op).op.Quasicategory := quasicategory_op
  let : (U.obj B.op).op.Quasicategory := quasicategory_op
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have hFib (v : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
      (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) v)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let := hFib (q.app (op ⦋0⦌) y)
  let := hFib (p.app (op ⦋0⦌) x)
  let : (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (q.app (op ⦋0⦌) y))).op.Quasicategory :=
    quasicategory_op
  let : (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) x))).op.Quasicategory :=
    quasicategory_op
  have h₁ := he.op.preservesSmallColimits_iff.{u}
  have h₂ := he.op.isLeftExact_iff
  exact (and_congr h₁ h₂).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rechart the actual marked classifier section at its represented identity.
The resulting map to canonical section pairs is a pointwise equivalence,
and the recharting still identifies the chosen coefficient arrow. -/
theorem exists_actualSlicePointwiseCanonicalSectionComparison
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let q := overcategoryToFixedTargetArrowFiber d
    let k : B _⦋0⦌ := ULift.up K
    let k₀ : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let b := actualSliceOppositeBase ψ
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Z₀ := cartesianClassifierPullback (actualSliceRawClassifierDiagram ψ)
    let W := pullback Z₀.hom.hom k₀
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection (U.obj X.op) Z
    let j := lTopInverseImageCoefficientInclusion X
    let QL := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∀ (s : Q ⟶ QL) (d₀ : U.obj P ⟶ W) (e : U.obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D),
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
      let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
      let G := coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v
      let V := pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) v))
      let a := opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ e) ≫
        (HigherToposTheory.ToposShape.uliftOpIso X).inv
      RightFibrationPointwiseEquivalence s → categoricalEquivalences d₀ → categoricalEquivalences G →
      ∀ J : W.op ⟶ V, categoricalEquivalences J →
        AreHomotopic (SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso X).inv ≫ G)
          (SSet.opFunctor.map α ≫ J) →
      ∃ (E : U.obj (spaceSliceTopos K).op ⟶ U.obj X.op)
        (ρ : Over.mk (lTopInverseImageCoeffProj X) ⟶ Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K))),
        categoricalEquivalences E ∧
        AreHomotopic (spaceSliceOppositeUnit K ≫ E) a ∧
        ρ ≫ lTopInverseImageCoefficientInclusion (spaceSliceTopos K) =
          lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre E Z ∧
        RightFibrationPointwiseEquivalence ρ ∧
        RightFibrationPointwiseEquivalence (s ≫ (Over.pullback b).map ρ ≫
          (Over.pullback b).map (lTopSliceSectionComparison K)) := by
  intro C B U d P q k k₀ b Q D X Z₀ W Z p j QL u s d₀ e α v G V a hs hd₀ hG J hJ h
  let hZ := cartesianClassifierPullback_rlp (actualSliceRawClassifierDiagram ψ)
  let : InnerFibration Z₀.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z₀.hom.hom k₀)
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  let Y := spaceSliceTopos K
  have hX := isInfinityTopos_actualSliceRawClassifierCoefficient ψ K
  have hY := isInfinityTopos_spaceSliceTopos K
  obtain ⟨E, hE, _, hArrow⟩ :=
    exists_equivalent_actualCanonicalMarkedArrow (D := D) K d₀ e G J hd₀ hG hJ h
  obtain ⟨ρ, hρ, hρeq⟩ := exists_equivalentRestrictedMarkedCoefficientPre Y X hY hX E hE
  refine ⟨E, ρ, hE, hArrow, hρeq, hρ, ?_⟩
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  have hQ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hP₀ := rightFibrations_lTopInverseImageCoeffProj X hX
  have hP₁ := rightFibrations_lTopInverseImageCoeffProj Y hY
  have hP₂ := rightFibrations_lTopSliceSectionPairsProj K
  have hPull {P : Over (LTop.{u} : SSet.{u + 2}).op} (hP : rightFibrations P.hom) :
      rightFibrations ((Over.pullback b).obj P).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP
  exact rightFibrationPointwiseEquivalence_comp hQ (hPull hP₀) (hPull hP₂) hs
    (rightFibrationPointwiseEquivalence_comp (hPull hP₀) (hPull hP₁) (hPull hP₂)
      (rightFibrationPointwiseEquivalence_baseChange b hP₀ hP₁ hρ)
      (rightFibrationPointwiseEquivalence_baseChange b hP₁ hP₂
        (rightFibrationPointwiseEquivalence_lTopSliceSectionComparison K)))

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_of_vertexRestrictionInclusion
    {S : SSet.{v}} {P Q : Over S} (Pred : Q.left _⦋0⦌ → Prop) :
    let V := vertexSubcomplex Q.left Pred
    let Q' := Over.mk (V.ι ≫ Q.hom)
    let j := vertexRestrictionInclusion Q Pred
    ∀ {f g : P ⟶ Q'}, SimplicialHomotopicOver (f ≫ j) (g ≫ j) → SimplicialHomotopicOver f g := by
  intro V Q' j f g h
  obtain ⟨H, hH⟩ := h
  let I := (Δ[1] : SSet.{v})
  have hV (v : (P.left ⊗ I) _⦋0⦌) : Pred (H.h.app (op ⦋0⦌) v) := by
    obtain ⟨x, y⟩ := v
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases t
    · have h₀ := congrArg (fun m : P.left ⟶ Q.left ↦ m.app (op ⦋0⦌) x) H.h₀
      change H.h.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0) =
        V.ι.app (op ⦋0⦌) (f.left.app (op ⦋0⦌) x) at h₀
      change Pred (H.h.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0))
      rw [h₀]
      exact (mem_vertexSubcomplex_zero_iff.1 (f.left.app (op ⦋0⦌) x).property)
    · have h₁ := congrArg (fun m : P.left ⟶ Q.left ↦ m.app (op ⦋0⦌) x) H.h₁
      change H.h.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 1) =
        V.ι.app (op ⦋0⦌) (g.left.app (op ⦋0⦌) x) at h₁
      change Pred (H.h.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 1))
      rw [h₁]
      exact (mem_vertexSubcomplex_zero_iff.1 (g.left.app (op ⦋0⦌) x).property)
  have hRange : Subcomplex.range H.h ≤ V := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
    rw [← NatTrans.naturality_apply H.h k.op σ]
    exact hV _
  let l := Subcomplex.lift H.h hRange
  refine ⟨simplicialHomotopyOfCylinder l ?_ ?_, ?_⟩
  · apply (cancel_mono V.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, H.h₀]
    rfl
  · apply (cancel_mono V.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, H.h₁]
    rfl
  · change l ≫ V.ι ≫ Q.hom = _
    rw [Subcomplex.lift_ι_assoc]
    exact hH

set_option backward.isDefEq.respectTransparency false in
private theorem lTopSliceCoeffPointedEval_comp_initialArrowInclusion
    (K : spaces.{u} _⦋0⦌) :
    lTopSliceCoeffPointedEval K ≫ lTopInitialArrowCoefficientInclusion =
      lTopInverseImageCoefficientInclusion (spaceSliceTopos K) ≫
        coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u} := by
  apply Over.OverMorphism.ext
  exact lTopCoeffInitialArrowEvaluation_left_comp _ _ _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_canonicalPointedEval_of_markedCoefficientMatch
    {R : Over (LTop.{u} : SSet.{u + 2}).op}
    (x : (Δ[0] : SSet.{u + 2}) ⟶ R.left) (hx : rightAnodyneExtensions x)
    (K : spaces.{u} _⦋0⦌) (X : SSet.{u + 1})
    (E : (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hArrow : AreHomotopic (spaceSliceUnitEdgeOp K ≫ E) a)
    (ρ : Over.mk (lTopInverseImageCoeffProj X) ⟶ Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)))
    (hρ : ρ ≫ lTopInverseImageCoefficientInclusion (spaceSliceTopos K) =
      lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre E lTopMarkedFibration.{u})
    (s : R ⟶ Over.mk (lTopInverseImageCoeffProj X)) (m : R ⟶ Over.mk lTopArrowInitialProj.{u})
    (hm : m ≫ lTopInitialArrowCoefficientInclusion =
      s ≫ lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre a lTopMarkedFibration.{u}) :
    SimplicialHomotopicOver (s ≫ ρ ≫ lTopSliceCoeffPointedEval K) m := by
  let Z := lTopMarkedFibration.{u}
  let j := lTopInitialArrowCoefficientInclusion.{u}
  let g := s ≫ lTopInverseImageCoefficientInclusion X
  let p := spaceSliceUnitEdgeOp K ≫ E
  refine homotopicOver_of_vertexRestrictionInclusion
    (Q := Over.mk (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z))
    isArrowInitialCoeffVertex.{u} (f := s ≫ ρ ≫ lTopSliceCoeffPointedEval K) (g := m) ?_
  change SimplicialHomotopicOver ((s ≫ ρ ≫ lTopSliceCoeffPointedEval K) ≫ j) (m ≫ j)
  have hRel : (s ≫ ρ ≫ lTopSliceCoeffPointedEval K) ≫ j =
      g ≫ coefficientProjectionPre p Z := by
    rw [Category.assoc, Category.assoc, lTopSliceCoeffPointedEval_comp_initialArrowInclusion,
      ← Category.assoc ρ, hρ]
    simp only [g, p, Z, coefficientProjectionPre_comp, Category.assoc]
  rw [hRel, hm]
  change SimplicialHomotopicOver (g ≫ coefficientProjectionPre p Z) (g ≫ coefficientProjectionPre a Z)
  apply homotopicOver_coefficientProjectionPre_of_homotopicAtPoint rlp_lTopMarkedFibration.{u}
    x hx g (g ≫ coefficientProjectionPre a Z) p
  rw [coefficientSectionPointFunctor_pre]
  exact hArrow.comp_right _

/-- The marked initial-target arrow in a pair with a varying spaces coefficient. -/
def lTopSliceSectionPairArrow (K : spaces.{u} _⦋0⦌) :
    Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u}) ⟶ Over.mk lTopArrowInitialProj.{u} := by
  let p := lTopArrowInitialEvalZero.{u}.left
  let c := (lTopSpacesEvalAt K).left
  let q := MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}
  refine Over.homMk (pullback.fst p c) ?_
  change pullback.fst p c ≫ lTopArrowInitialProj.{u} =
    pullback.snd p c ≫ lTopInverseImageCoeffProj spaces.{u}
  have hp : p ≫ q = lTopArrowInitialProj.{u} := Over.w lTopArrowInitialEvalZero.{u}
  have hc : c ≫ q = lTopInverseImageCoeffProj spaces.{u} := Over.w (lTopSpacesEvalAt K)
  rw [← hp, pullback.condition_assoc, hc]

theorem lTopSliceSectionComparison_comp_arrow (K : spaces.{u} _⦋0⦌) :
    lTopSliceSectionComparison K ≫ lTopSliceSectionPairArrow K = lTopSliceCoeffPointedEval K := by
  ext : 1
  simp only [lTopSliceSectionComparison, lTopSliceSectionPairArrow, Over.comp_left, Over.homMk_left]
  exact pullback.lift_fst _ _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- After changing the base, the canonical evaluation of the recharted section
agrees by a homotopy over that base with the marked evaluation of the chosen arrow. -/
theorem homotopicOver_canonicalPointedEval_baseChange
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    {R : Over B} (x : (Δ[0] : SSet.{u + 2}) ⟶ R.left) (hx : rightAnodyneExtensions x)
    (K : spaces.{u} _⦋0⦌) (X : SSet.{u + 1})
    (E : (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hArrow : AreHomotopic (spaceSliceOppositeUnit K ≫ E) a)
    (ρ : Over.mk (lTopInverseImageCoeffProj X) ⟶ Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)))
    (hρ : ρ ≫ lTopInverseImageCoefficientInclusion (spaceSliceTopos K) =
      lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre E lTopMarkedFibration.{u})
    (s : R ⟶ (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X)))
    (m : R ⟶ (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{u}))
    (hm : m ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
      s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X) ≫
        (Over.pullback b).map (coefficientProjectionPre a lTopMarkedFibration.{u})) :
    SimplicialHomotopicOver
      (s ≫ (Over.pullback b).map ρ ≫ (Over.pullback b).map (lTopSliceCoeffPointedEval K)) m := by
  let U := Over.pullback b
  let adj := Over.mapPullbackAdj b
  let M := (Over.map b).obj R
  let Z := lTopMarkedFibration.{u}
  let ι := lTopInitialArrowCoefficientInclusion.{u}
  let j := lTopInverseImageCoefficientInclusion X
  let f := coefficientProjectionPre a Z
  let g := (adj.homEquiv R _).symm s
  let m₀ := (adj.homEquiv R _).symm m
  have h : m₀ ≫ ι = g ≫ j ≫ f := by
    have H := congrArg ((adj.homEquiv R (Over.mk (MarkedSSet.coefficientProjection Δ[1] Z))).symm) hm
    change (adj.homEquiv R _).symm (m ≫ U.map ι) =
      (adj.homEquiv R _).symm (s ≫ U.map j ≫ U.map f) at H
    rw [← Functor.map_comp, adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm] at H
    exact H
  have H := homotopicOver_canonicalPointedEval_of_markedCoefficientMatch (R := M)
    x hx K X E a hArrow ρ hρ g m₀ h
  have H' := homotopicOver_homEquiv_of_homotopicOver b H
  change SimplicialHomotopicOver (adj.homEquiv R _ (g ≫ ρ ≫ lTopSliceCoeffPointedEval K))
    (adj.homEquiv R _ m₀) at H'
  rw [adj.homEquiv_naturality_right, Functor.map_comp] at H'
  simpa only [g, m₀, Equiv.apply_symm_apply] using H'

end
end HigherToposTheory.ToposShape
