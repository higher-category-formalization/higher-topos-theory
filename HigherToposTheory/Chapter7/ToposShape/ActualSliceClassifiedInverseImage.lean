module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientInverseImage
public import HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter7.ToposShape.CoefficientFiberCoreComparison
import all HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Inverse image in a certified chart of the actual space slices

A Cartesian categorical equivalence from the lifted actual arrow fibration
preserves the inverse-image property of the exact coefficient family.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open HigherToposTheory.LeftExactInfinityCategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape
noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Every Cartesian categorical-equivalence chart of the actual slice fibration
inherits the inverse-image property of the literal bivariate family at each
base vertex. -/
theorem exists_inverseImage_actualSliceCoefficient_in_chart
    {Z : SSet.{u + 2}}
    {q : Z ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj spaces.{u}}
    (hq : IsCartesianFibration q)
    (c : SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) ⟶ Z)
    (hc : c ≫ q = SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u}))
    (hcCart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶
        SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}),
      IsCartesianEdge (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u})) e →
        IsCartesianEdge q (e ≫ c))
    (hcEq : SimplicialMap.IsCategoricalEquivalence c)
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hj₁ : j ≫ targetEval spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u}))
    (hl₀ : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd _ _ ≫ j))
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (hl : IsCartesianEdge ((ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u})) l)
    (k : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let b : (Δ[0] : SSet.{u + 2}) ⟶ U.obj C := SSet.const (ULift.up k)
    ∃ g : U.obj C ⟶ pullback q b,
      g ≫ pullback.fst q b = U.map (lift (SSet.const k) (𝟙 C) ≫ SSet.ι₀ ≫ uncurry l) ≫ c ∧
      PresheafAmbient.PreservesSmallColimits.{u} g ∧ IsLeftExact g := by
  intro C U b
  let p := targetEval C
  let a := actualSliceCoefficientBaseEdge j k
  let z := edgeEndpointPoint a 0
  let z' := (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ U.map z
  have hz : z = SSet.const k := by
    change edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 0 = _
    rw [actualSliceCoefficientBaseEdge_endpoint, hj₀]
    rfl
  have hb : z' = b := by
    dsimp only [z', b]
    rw [hz]
    apply SSet.yonedaEquiv.injective
    rfl
  let e := uliftFiberIso p z ≪≫ pullback.congrHom (rfl : U.map p = U.map p) hb
  have hE : e.hom ≫ pullback.fst (U.map p) b = U.map (pullback.fst p z) := by
    change (uliftFiberIso p z).hom ≫ (pullback.congrHom rfl hb).hom ≫
      pullback.fst (U.map p) b = _
    rw [pullback.congrHom_hom, pullback.lift_fst]
    exact uliftFiberIso_hom_fst p z
  have hp := isCartesianFibration_targetEval isInfinityTopos_spaces.{u}
  have hpL := isCartesianFibration_uliftFunctor_map hp
  have hcFib : SSet.categoricalEquivalences (baseChangeMap hc b) := by
    have hAll := (cartesianFibrationEquivalence_tfae hpL hq c hc hcCart).out 1 2
    exact ((hAll.1 hcEq) b).categoricalEquivalences
  let F := actualSliceCoefficientFiberFunctor j l hlp k 0
  let g : U.obj C ⟶ pullback q b := U.map F ≫ e.hom ≫ baseChangeMap hc b
  have hF := isInverseImageFunctor_actualSliceCoefficientFiberFunctor j l hj₀ hj₁ hl₀ hlp hl k
  let : (fixedTargetArrowFiber z).Quasicategory :=
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u} (edgeVertex a 0)).quasicategory
  let : (U.obj (fixedTargetArrowFiber z)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : InnerFibration (U.map p) := hpL.innerFibration
  let : InnerFibration q := hq.innerFibration
  let : (pullback (U.map p) b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hCat : SSet.categoricalEquivalences (e.hom ≫ baseChangeMap hc b) :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.hom) hcFib
  refine ⟨g, ?_, ?_, ?_⟩
  · dsimp only [g]
    rw [Category.assoc, Category.assoc, baseChangeMap_fst, ← Category.assoc e.hom, hE,
      ← Category.assoc, ← Functor.map_comp, actualSliceCoefficientFiberFunctor_zero_fst]
  · exact preservesSmallColimits_comp ((preservesSmallColimits_ulift_iff.{u, u + 1} F).2 hF.1)
      (preservesSmallColimits_of_categoricalEquivalences hCat)
  · exact ((isLeftExact_ulift_iff F).2 hF.2).comp (isLeftExact_of_categoricalEquivalences hCat)

set_option backward.isDefEq.respectTransparency false in
/-- The functor at a marked coefficient vertex evaluates the same whole
coefficient-parameter diagram as the bivariate family restricted at that
base vertex. -/
private theorem coefficientVertexFunctor_fst_eq_family_slice
    {B T K : SSet.{v}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (b : T ⟶ B)
    (j : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection K Z)) (t : T _⦋0⦌) :
    let x := j.left.app (op ⦋0⦌) t
    coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom
        (SSet.const ((MarkedSSet.coefficientProjection K Z).app (op ⦋0⦌) x)) =
      lift (SSet.const t) (𝟙 K) ≫ ((MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j).left.hom := by
  intro x
  let p := MarkedSSet.coefficientProjection K Z
  let q : (Δ[0] : SSet.{v}) ⟶ B := SSet.const (p.app (op ⦋0⦌) x)
  let i := pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
    (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj B)))
  let d := (MarkedSSet.markedCore _).ι ≫ i.hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) Z.left).ι
  let F := coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom q
  let xFib : (pullback p q) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
  have hv : (SSet.const (X := (Δ[0] : SSet.{v})) xFib) ≫ pullback.fst p q = SSet.const x := by
    have hd : (SSet.const (X := (Δ[0] : SSet.{v})) xFib) =
        pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]; rfl) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hd, pullback.lift_fst]
  have hFun : SSet.const (X := (Δ[0] : SSet.{v}))
      (functionSpaceVertexEquiv K (pullback Z.hom.hom q) (coefficientVertexFunctor hZ x)) =
        SSet.const xFib ≫ (coefficientFiberCoreIso K Z hZ q).hom ≫
          (equivalenceCore ((ihom K).obj (pullback Z.hom.hom q))).ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact functionSpaceVertexEquiv_coefficientVertexFunctor hZ x
  have hF : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv K Z.left.obj F) =
      SSet.const x ≫ d := by
    have hPost : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv K Z.left.obj F) =
        SSet.const (functionSpaceVertexEquiv K (pullback Z.hom.hom q) (coefficientVertexFunctor hZ x)) ≫
          (ihom K).map (pullback.fst Z.hom.hom q) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact (functionSpaceVertexEquiv_post _ _).symm
    rw [hPost, hFun, Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst K Z hZ q,
      ← Category.assoc (SSet.const xFib), hv]
    rfl
  have hFam : ((MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j).left.hom =
      MonoidalClosed.uncurry (swapFamily (j.left ≫ d)) := by
    rw [markedCoefficientFamily_formula, MarkedSSet.sharpFamily_apply, swapFamily,
      MonoidalClosed.uncurry_curry, MarkedSSet.comp_hom]
    congr 1
  rw [hFam, ← comp_evalAtVertex, swapFamily_evaluation]
  apply (functionSpaceVertexEquiv K Z.left.obj).injective
  rw [Equiv.apply_symm_apply]
  have hF' := congrArg SSet.yonedaEquiv hF
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hF'
  exact hF'

set_option backward.isDefEq.respectTransparency false in
/-- The literal raw bivariate pullback family in the given marked chart.
Only changes of the slice base are marked in its domain. -/
def actualSliceRawCoefficientMarkedFamily
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (c : SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) ⟶ Z.left.obj)
    (hc : c ≫ Z.hom.hom = SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u}))
    (hcCart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶
        SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}),
      IsCartesianEdge (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u})) e →
        IsCartesianEdge Z.hom.hom (e ≫ c))
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (hlCart : ∀ (k : spaces.{u} _⦋0⦌) (a : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}),
      IsCartesianEdge (targetEval spaces.{u}) (lift a (SSet.const k) ≫ SSet.ι₀ ≫ uncurry l)) :
    MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver sliceClassifierSpaces.{u}).obj (Over.mk (𝟙 sliceClassifierSpaces.{u})))
      (MarkedSSet.flat.obj sliceClassifierSpaces.{u}) ⟶ Z := by
  let C := spaces.{u}
  let B := sliceClassifierSpaces.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let μ := Functor.Monoidal.μIso U C C
  let F := SSet.ι₀ ≫ uncurry l
  let f : U.obj (C ⊗ C) ⟶ Z.left.obj := U.map F ≫ c
  let P := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj (Over.mk (𝟙 B)))
    (MarkedSSet.flat.obj B)
  have hMark := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).2
  have hForall (a : (Δ[1] : SSet.{u + 2}) ⟶ P.left.obj) (ha : a ∈ P.left.marked) :
      (a ≫ μ.hom ≫ f) ∈ Z.left.marked := by
    apply (hMark _).2
    apply isCartesianEdge_liftedSliceProductEdge f _ a ((MarkedSSet.mem_flat_marked_iff _ _).1 ha.2)
    intro k g
    dsimp only [f]
    rw [← Category.assoc (U.map (lift g (SSet.const k))), ← Functor.map_comp, ← Category.assoc]
    exact hcCart _ (isCartesianEdge_uliftFunctor_map (hlCart k g))
  let m : P.left ⟶ Z.left := ⟨μ.hom ≫ f, hForall _⟩
  refine Over.homMk m (MarkedSSet.hom_ext ?_)
  change (μ.hom ≫ U.map F ≫ c) ≫ Z.hom.hom = fst B B ≫ 𝟙 B
  have hF : F ≫ targetEval C = fst C C := by
    change (SSet.ι₀ ≫ uncurry l) ≫ targetEval C = _
    rw [Category.assoc, ← uncurry_natural_right, hlp, uncurry_first_endpoint, Category.assoc,
      hj₀, Category.comp_id]
  rw [Category.assoc, Category.assoc, hc, ← Functor.map_comp, hF, Category.comp_id]
  exact Functor.Monoidal.μ_fst U C C


/-- The marked family has the given charted bivariate pullback as its
underlying simplicial map. -/
theorem actualSliceRawCoefficientMarkedFamily_left_hom
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (c : SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) ⟶ Z.left.obj)
    (hc : c ≫ Z.hom.hom = SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u}))
    (hcCart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶
        SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}),
      IsCartesianEdge (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u})) e →
        IsCartesianEdge Z.hom.hom (e ≫ c))
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (hlCart : ∀ (k : spaces.{u} _⦋0⦌) (a : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}),
      IsCartesianEdge (targetEval spaces.{u}) (lift a (SSet.const k) ≫ SSet.ι₀ ≫ uncurry l)) :
    (actualSliceRawCoefficientMarkedFamily hZ c hc hcCart j l hj₀ hlp hlCart).left.hom =
      (Functor.Monoidal.μIso SSet.uliftFunctor.{u + 2, u + 1} spaces.{u} spaces.{u}).hom ≫
        SSet.uliftFunctor.{u + 2, u + 1}.map (SSet.ι₀ ≫ uncurry l) ≫ c := by
  unfold actualSliceRawCoefficientMarkedFamily
  rfl

/-- Transpose the given marked bivariate family before changing the variance
of the slice fibers. -/
def actualSliceRawCoefficientMarkedSection
    (Z : MarkedSSetOver sliceClassifierSpaces.{u})
    (m : MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver sliceClassifierSpaces.{u}).obj (Over.mk (𝟙 sliceClassifierSpaces.{u})))
      (MarkedSSet.flat.obj sliceClassifierSpaces.{u}) ⟶ Z) :
    Over.mk (𝟙 sliceClassifierSpaces.{u}) ⟶
      Over.mk (MarkedSSet.coefficientProjection sliceClassifierSpaces.{u} Z) :=
  MarkedSSet.coefficientOverHomEquiv _ _ _ m

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The transpose of the literal bivariate pullback family has the inverse-image
property at each vertex in any marked Cartesian-equivalence chart. -/
theorem inverseImage_actualSliceRawCoefficientMarkedSection
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (c : SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) ⟶ Z.left.obj)
    (hc : c ≫ Z.hom.hom = SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u}))
    (hcCart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶
        SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}),
      IsCartesianEdge (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval spaces.{u})) e →
        IsCartesianEdge Z.hom.hom (e ≫ c))
    (hcEq : SimplicialMap.IsCategoricalEquivalence c)
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hj₁ : j ≫ targetEval spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u}))
    (hl₀ : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd _ _ ≫ j))
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (hl : IsCartesianEdge ((ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u})) l)
    (m : MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver sliceClassifierSpaces.{u}).obj (Over.mk (𝟙 sliceClassifierSpaces.{u})))
      (MarkedSSet.flat.obj sliceClassifierSpaces.{u}) ⟶ Z)
    (hm : m.left.hom = (Functor.Monoidal.μIso SSet.uliftFunctor.{u + 2, u + 1} spaces.{u} spaces.{u}).hom ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map (SSet.ι₀ ≫ uncurry l) ≫ c)
    (k : spaces.{u} _⦋0⦌) :
    let x := (actualSliceRawCoefficientMarkedSection Z m).left.app (op ⦋0⦌) (ULift.up k)
    PresheafAmbient.PreservesSmallColimits.{u} (coefficientVertexFunctor hZ x) ∧
      IsLeftExact (coefficientVertexFunctor hZ x) := by
  intro x
  let C := spaces.{u}
  let B := sliceClassifierSpaces.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let μ := Functor.Monoidal.μIso U C C
  let s := actualSliceRawCoefficientMarkedSection Z m
  let q := Z.hom.hom
  let p := MarkedSSet.coefficientProjection B Z
  let z : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (p.app (op ⦋0⦌) x)
  let b : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up k)
  have hb : z = b := by
    apply congrArg SSet.const
    have hf : s.left ≫ p = 𝟙 B := Over.w s
    exact congrArg (fun f : B ⟶ B ↦ f.app (op ⦋0⦌) (ULift.up k : B _⦋0⦌)) hf
  have hq := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  obtain ⟨g, hg, hgCol, hgLex⟩ :=
    exists_inverseImage_actualSliceCoefficient_in_chart hq c hc hcCart hcEq j l hj₀ hj₁ hl₀ hlp hl k
  have hμ : lift (SSet.const (ULift.up k)) (𝟙 B) ≫ μ.hom =
      U.map (lift (SSet.const k) (𝟙 C)) := by
    have h₁ : μ.hom ≫ U.map (fst C C) = fst B B := Functor.Monoidal.μ_fst U C C
    have h₂ : μ.hom ≫ U.map (snd C C) = snd B B := Functor.Monoidal.μ_snd U C C
    have e₁ : μ.inv ≫ fst B B = U.map (fst C C) := by rw [← h₁, Iso.inv_hom_id_assoc]
    have e₂ : μ.inv ≫ snd B B = U.map (snd C C) := by rw [← h₂, Iso.inv_hom_id_assoc]
    let kU : (U.obj C) _⦋0⦌ := ULift.up k
    change lift (SSet.const kU) (𝟙 (U.obj C)) ≫ μ.hom = _
    apply (cancel_mono μ.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, e₁, ← Functor.map_comp, lift_fst]
      rfl
    · rw [lift_snd, Category.assoc, e₂, ← Functor.map_comp, lift_snd]
      exact (U.map_id C).symm
  have hS : coefficientVertexFunctor hZ x ≫ pullback.fst q z =
      g ≫ pullback.fst q b := by
    have he := coefficientVertexFunctor_fst_eq_family_slice hZ (𝟙 B) s (ULift.up k)
    have hEval : ((MarkedSSet.coefficientOverHomEquiv B (Over.mk (𝟙 B)) Z).symm s).left.hom =
        m.left.hom := congrArg (fun a ↦ a.left.hom) ((MarkedSSet.coefficientOverHomEquiv B
          (Over.mk (𝟙 B)) Z).symm_apply_apply m)
    change coefficientVertexFunctor hZ x ≫ pullback.fst q z = _
    rw [he, hEval, hm, ← Category.assoc, hμ, ← Category.assoc, ← Functor.map_comp]
    exact hg.symm
  let e := pullback.congrHom (rfl : q = q) hb
  have hEq : coefficientVertexFunctor hZ x ≫ e.hom = g := by
    apply pullback.hom_ext
    · change coefficientVertexFunctor hZ x ≫ e.hom ≫ pullback.fst q b = _
      rw [pullback.congrHom_hom, pullback.lift_fst]
      exact hS
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEquiv : AreEquivalentFunctors (coefficientVertexFunctor hZ x) g :=
    AreEquivalentFunctors.of_iso (Iso.refl _) e (by simpa only [Iso.refl_hom, Category.id_comp] using hEq)
  let : InnerFibration q := hq.innerFibration
  let : (pullback q z).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  exact ⟨hEquiv.preservesSmallColimits_iff.2 hgCol, hEquiv.isLeftExact_iff.2 hgLex⟩

end
end HigherToposTheory.ToposShape
