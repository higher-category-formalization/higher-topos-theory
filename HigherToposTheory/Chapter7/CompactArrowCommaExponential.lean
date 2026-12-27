module
public import HigherToposTheory.Chapter7.CompactArrowCommaRepresentation
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import all HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.PullbackSquaresOfColimits
import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-!
# The slice exponential representing the fixed-target compact comma core

The Cartesian cylinder for the universal compact arrow gives its actual pullback family over
the classifying slice. Testing that family against the fixed target is represented by the
dependent product of the fixed target pulled back to the domain of the universal arrow.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal arrowEndpoint
  leftJoinExtensionsProjection rightFibrations_leftJoinExtensionsProjection sectionSpacePostcomposeNatTrans)
open HigherToposTheory SliceClassification IntervalCorrespondence
open scoped Simplicial

universe u

noncomputable section

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem arrowVertexEquiv_spaceVertex {X : SSet.{u}}
    (w : (Δ[1] : SSet.{u}) ⟶ X) :
    arrowVertexEquiv X (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X w) = w := by
  have he : SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X w =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X) (curry' w) := by
    simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.yonedaEquiv_comp]
    rfl
  rw [he]
  exact uncurry'_curry' w

theorem exists_compactClassifierFamily_of_pullbackCylinder
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (hf : f ∈ etaleLocallyConstantCompactArrows Y)
    (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 0))
    (G : (arrowPullbackCorrespondence f).Cylinder
      (g ≫ (arrowPullbackCorrespondence f).sourceInclusion) (arrowPullbackCorrespondence f).targetInclusion)
    (hG : ∀ x, IsCartesianEdge (arrowPullbackCorrespondence f).projection (intervalEdge x ≫ G.hom)) :
    ∃ m : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
        (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).toSSet,
      m ≫ arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y) =
        fixedTargetSource (edgeEndpointPoint f 1) ∧
      m ≫ compactArrowClassifierSource = g ≫ fixedTargetSource (edgeEndpointPoint f 0) ∧
      ∀ x,
        arrowVertexEquiv Y
          ((m ≫ (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).ι ≫
            (arrowClassFullSubcategory (etaleLocallyConstantCompactArrows Y)).ι).app (op ⦋0⦌) x) =
          (intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f) ≫ arrowEndpoint Y 0 := by
  let I : SSet.{u + 1} := Δ[1]
  let L := etaleLocallyConstantCompactArrows Y
  let A := arrowClassFullSubcategory L
  let B := arrowClassPullbackSubcategory L
  let p := arrowEndpoint Y 1
  let Z := fixedTargetArrowFiber (edgeEndpointPoint f 1)
  let T : Z ⊗ I ⟶ (ihom I).obj Y := G.hom ≫ pullback.fst p f
  let α := swapFamily (curry (T ≫ arrowEndpoint Y 0))
  have hTp : T ≫ p = snd Z I ≫ f := by
    change (G.hom ≫ pullback.fst p f) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f) G.over
  have hp := EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hCart (x : Z _⦋0⦌) : IsCartesianEdge p (intervalEdge x ≫ T) := by
    have h := (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f) _).1 (hG x)
    simpa only [T, Category.assoc] using h
  have hα : IsCartesianTransformation α := isCartesianTransformation_swapFamily T f hTp hCart
  have hαApp (x : Z _⦋0⦌) : arrowVertexEquiv Y (α.app (op ⦋0⦌) x) =
      (intervalEdge x ≫ T) ≫ arrowEndpoint Y 0 := by
    dsimp only [α]
    rw [swapFamily_app, arrowVertexEquiv_spaceVertex, comp_evalAtVertex, uncurry_curry]
    exact (Category.assoc _ _ _).symm
  have hA : Subcomplex.range α ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let k := intervalEdge x ≫ T
    have ht : k ≫ p = f := by
      dsimp only [k]
      rw [Category.assoc, hTp, intervalEdge, lift_snd_assoc, Category.id_comp]
    have hLimit : IsLimitDiagram (arrowCoherentSquare (arrowTranspose k)) :=
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
        ((isCartesianEdge_arrowTranspose_iff k).2 (hCart x))
    have hl := (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
      (arrowTranspose k) hLimit ((arrowVertexEquiv_δ_zero_arrowTranspose k).trans ht ▸ hf)
    change arrowVertexEquiv Y (α.app (op ⦋0⦌) x) ∈ L
    rw [hαApp x, ← arrowVertexEquiv_δ_one_arrowTranspose k]
    exact hl
  let m₀ := Subcomplex.lift α hA
  have hm₀ : m₀ ≫ A.ι = α := Subcomplex.lift_ι _ _
  have hB : Subcomplex.range m₀ ≤ B := by
    intro d s hs
    obtain ⟨x, rfl⟩ := hs
    change ∀ a : I ⟶ stdSimplex.obj d.unop,
      IsCartesianEdge (arrowClassTarget L) (a ≫ SSet.yonedaEquiv.symm (m₀.app d x))
    intro a
    apply (isCartesianEdge_arrowClassTarget_iff
      (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp) _).2
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc, hm₀]
    have hh := hα (a ≫ SSet.yonedaEquiv.symm x)
    exact (congrArg (fun k ↦ IsLimitDiagram (arrowCoherentSquare k))
      (Category.assoc a (SSet.yonedaEquiv.symm x) α)).mp hh
  let m := Subcomplex.lift m₀ hB
  have hm : m ≫ B.ι ≫ A.ι = α := by
    rw [← Category.assoc, Subcomplex.lift_ι]
    exact hm₀
  have hSide (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p f i).inv ≫
        pullback.fst (pullback.snd p f) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst p f ≫ arrowEndpoint Y 0 = fixedTargetSource (edgeEndpointPoint f i) := by
    let e := SimplicialCorrespondence.edgeEndpointFiberIso p f i
    have h := congrArg (fun k ↦ e.inv ≫ k ≫ arrowEndpoint Y 0)
      (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p f i)
    simpa only [e, Category.assoc, Iso.inv_hom_id_assoc] using h.symm
  have hInclusion (i : Fin 2) :
      (if i = 0 then g ≫ (arrowPullbackCorrespondence f).sourceInclusion
        else (arrowPullbackCorrespondence f).targetInclusion) ≫ pullback.fst p f ≫ arrowEndpoint Y 0 =
      if i = 0 then g ≫ fixedTargetSource (edgeEndpointPoint f 0)
        else fixedTargetSource (edgeEndpointPoint f 1) := by
    fin_cases i
    · change (g ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p f 0).inv ≫ pullback.fst _ _)) ≫
          pullback.fst p f ≫ arrowEndpoint Y 0 = g ≫ fixedTargetSource (edgeEndpointPoint f 0)
      simpa only [Category.assoc] using congrArg (g ≫ ·) (hSide 0)
    · change ((SimplicialCorrespondence.edgeEndpointFiberIso p f 1).inv ≫ pullback.fst _ _) ≫
          pullback.fst p f ≫ arrowEndpoint Y 0 = fixedTargetSource (edgeEndpointPoint f 1)
      simpa only [Category.assoc] using hSide 1
  have hEnd (i : Fin 2) : α ≫ arrowEndpoint Y i =
      if i = 0 then g ≫ fixedTargetSource (edgeEndpointPoint f 0)
        else fixedTargetSource (edgeEndpointPoint f 1) := by
    dsimp only [α]
    rw [swapFamily_arrowEndpoint, uncurry_curry, ← Category.assoc]
    change intervalFace Z i ≫ T ≫ arrowEndpoint Y 0 = _
    have hh : intervalFace Z i ≫ G.hom =
        if i = 0 then g ≫ (arrowPullbackCorrespondence f).sourceInclusion
        else (arrowPullbackCorrespondence f).targetInclusion := by
      fin_cases i
      · exact G.atSource
      · exact G.atTarget
    calc
      _ = (intervalFace Z i ≫ G.hom) ≫ pullback.fst p f ≫ arrowEndpoint Y 0 := by
        dsimp only [T]
        simp only [Category.assoc]
      _ = _ := by rw [hh, hInclusion]
  have hmEnd (i : Fin 2) : m ≫ B.ι ≫ A.ι ≫ arrowEndpoint Y i = α ≫ arrowEndpoint Y i := by
    simpa only [Category.assoc] using congrArg (· ≫ arrowEndpoint Y i) hm
  refine ⟨m, (hmEnd 1).trans (hEnd 1), (hmEnd 0).trans (hEnd 0), ?_⟩
  intro x
  change arrowVertexEquiv Y ((m ≫ B.ι ≫ A.ι).app (op ⦋0⦌) x) = _
  rw [hm]
  exact hαApp x


/-- The concrete pullback along the universal compact arrow gives a pointwise equivalence over
the whole parameter category. Its source functor is the actual universal pullback followed
by the slice projection. -/
theorem exists_equivalent_compactClassifierPullbackFamily
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (hf : ClassifiesArrowClass (etaleLocallyConstantCompactArrows Y) f) :
    ∃ (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 0))
      (_ : (arrowPullbackCorrespondence f).IsAssociatedRight g)
      (m : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
        (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).toSSet)
      (hm : m ≫ arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y) =
        fixedTargetSource (edgeEndpointPoint f 1)),
      RightFibrationPointwiseEquivalence (Over.homMk m hm :
        Over.mk (fixedTargetSource (edgeEndpointPoint f 1)) ⟶
          Over.mk (arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y))) ∧
        m ≫ compactArrowClassifierSource = g ≫ fixedTargetSource (edgeEndpointPoint f 0) := by
  let L := etaleLocallyConstantCompactArrows Y
  let A := (arrowClassPullbackSubcategory L).toSSet
  let p : A ⟶ Y := arrowClassPullbackTarget L
  let Z := fixedTargetArrowFiber (edgeEndpointPoint f 1)
  let q : Z ⟶ Y := fixedTargetSource (edgeEndpointPoint f 1)
  let b := edgeVertex f 1
  let a := arrowClassPullbackVertex hf.mem
  let av := a.1.1
  let af := (SSet.const (X := (Δ[1] : SSet.{u + 1})) av)
  let e := arrowTranspose af
  have he : e ≫ arrowEndpoint Y 1 = f := by
    rw [show e = arrowTranspose af from rfl, arrowTranspose_comp_arrowEndpoint_one]
    change arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.const av)) = f
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
    exact arrowVertexEquiv_arrowClassPullbackVertex hf.mem
  have hCart := EtaleSliceFibration.isCartesianFibration_targetEval hY
  let : InnerFibration (arrowEndpoint Y 1) := hCart.innerFibration
  have hec : IsCartesianEdge (arrowEndpoint Y 1) e :=
    (isCartesianEdge_arrowTranspose_iff af).2 (isPCartesianEdge_const _ _)
  obtain ⟨g, G, x, hG, hComp⟩ := exists_arrowPullbackFunctor_with_component hCart e he hec
  obtain ⟨m, hm, hg, hApp⟩ := exists_compactClassifierFamily_of_pullbackCylinder hY f hf.mem g G hG
  have hv : arrowVertexEquiv Y ((m ≫ (arrowClassPullbackSubcategory L).ι ≫
      (arrowClassFullSubcategory L).ι).app (op ⦋0⦌) x) = f := by
    rw [hApp x, hComp]
    have h := arrowVertexEquiv_δ_one_arrowTranspose e
    rw [show arrowTranspose e = af from arrowTranspose_involutive af] at h
    rw [show af = SSet.const av from rfl, SSet.comp_const, SSet.yonedaEquiv_const] at h
    exact h.symm.trans (arrowVertexEquiv_arrowClassPullbackVertex hf.mem)
  have hx : m.app (op ⦋0⦌) x = a := by
    apply eq_arrowClassPullbackVertex (m.app (op ⦋0⦌) x) hf.mem
    exact hv
  have hLeft : (pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1)).app (op ⦋0⦌) x =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) := by
    have h := calc
      stdSimplex.δ (0 : Fin 2) ≫ e =
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f := by
            have h := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hComp.symm
            simpa only [← Category.assoc, ← edgeEndpointPoint_one (intervalEdge x),
              intervalEdge_endpoint] using h
      _ = SSet.const x ≫ pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1) := by
        have h := congrArg (fun k ↦ SSet.const (X := Δ[0]) x ≫ k ≫ pullback.fst (arrowEndpoint Y 1) f)
          G.atTarget
        exact (by simpa only [Category.assoc] using h :
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f =
            SSet.const x ≫ (arrowPullbackCorrespondence f).targetInclusion ≫
              pullback.fst (arrowEndpoint Y 1) f).trans
          (congrArg (SSet.const (X := Δ[0]) x ≫ ·) (arrowPullback_target_fst f))
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let u := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
  let x0 := u.app (op ⦋0⦌) (SliceClassification.sliceOne b)
  have hb : (arrowEndpoint Y 1).app (op ⦋0⦌) av = b := by
    dsimp only [b]
    have hf' : SSet.yonedaEquiv f = (arrowVertexEdge av).edge :=
      (congrArg SSet.yonedaEquiv (arrowVertexEquiv_arrowClassPullbackVertex hf.mem)).symm.trans
        (arrowVertexEdge_edge_eq av).symm
    rw [← edge_δ_zero, hf']
    exact (arrowVertexEdge av).tgt_eq.symm
  have hx0 : x = x0 := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · simp only [SSet.yonedaEquiv_symm_comp, hLeft, Equiv.symm_apply_apply]
      have h₀ : arrowVertexEquiv Y
          ((pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1)).app (op ⦋0⦌) x0) =
          (SSet.const (X := (Δ[1] : SSet.{u + 1})) b) := by
        change arrowVertexEquiv Y ((overcategoryArrow (SSet.const b)).app
          (op ⦋0⦌) (SliceClassification.sliceOne b)) = _
        apply SSet.yonedaEquiv.injective
        rw [← arrowVertexEdge_edge_eq, arrowVertexEdge_overcategoryArrow,
          overVertexEdgeStruct_overcategoryVertex, Edge.id_edge,
          ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) b,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      have h₁ := arrowVertexEquiv_δ_zero_arrowTranspose af
      rw [SSet.const_comp, hb] at h₁
      exact congrArg SSet.yonedaEquiv.symm ((arrowVertexEquiv Y).injective (h₁.trans h₀.symm))
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hq := isRightFibration_fixedTargetSource (edgeEndpointPoint f 1)
  let : InnerFibration q := hq.innerFibration
  let : Z.Quasicategory := quasicategory_of_innerFibration q
  have hFinZ : IsFinal Z x := by
    rw [hx0]
    exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) _).1
        (isFinal_overcategoryVertex_id b)
  have hp := isRightFibration_arrowClassPullbackTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hCart)
  let : InnerFibration p := hp.innerFibration
  let : A.Quasicategory := quasicategory_of_innerFibration p
  have hFinA : IsFinal A a :=
    (SimplicialMap.isHFinal_iff_isFinal _).1 ((classifiesArrowClass_iff hf.mem).1 hf)
  let qR := (isRightFibration_iff_rightFibrations q).1 hq
  let pR := (isRightFibration_iff_rightFibrations p).1 hp
  let mO : Over.mk q ⟶ Over.mk p := Over.homMk m hm
  have hConst : (SSet.const (X := (Δ[0] : SSet.{u + 1})) x) ≫ q = SSet.const a ≫ p := by
    calc
      _ = SSet.const x ≫ m ≫ p := congrArg (SSet.const x ≫ ·) hm.symm
      _ = _ := by rw [← Category.assoc, SSet.const_comp, hx]
  let i : Over.mk (SSet.const x ≫ q) ≅ Over.mk (SSet.const a ≫ p) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 (Δ[0] : SSet.{u + 1}) ≫ SSet.const a ≫ p = SSet.const x ≫ q
      rw [Category.id_comp]
      exact hConst.symm)
  have hO : rightFibrationPointInclusion q x ≫ mO =
      i.hom ≫ rightFibrationPointInclusion p a := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, rightFibrationPointInclusion]
    have hi : i.hom.left = 𝟙 (Δ[0] : SSet.{u + 1}) := rfl
    change (SSet.const (X := Δ[0]) x) ≫ m = i.hom.left ≫ SSet.const a
    have hr : i.hom.left ≫ (SSet.const (X := Δ[0]) a) = SSet.const a :=
      (congrArg (· ≫ (SSet.const (X := (Δ[0] : SSet.{u + 1})) a)) hi).trans
        (Category.id_comp _)
    exact ((SSet.const_comp x m).trans (congrArg SSet.const hx)).trans hr.symm
  have hi : IsIso i.hom.left := ((Over.forget Y).mapIso i).isIso_hom
  have hiEquiv : contravariantHEquivalences Y i.hom :=
    contravariantHEquivalences_of_rlp_monomorphisms i.hom (MorphismProperty.rlp_of_isIso _ _)
  have hE₁ := (isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion q qR x).1
    ((SimplicialMap.isHFinal_iff_isFinal x).2 hFinZ)
  have hE₂ := (isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion p pR a).1
    ((SimplicialMap.isHFinal_iff_isFinal a).2 hFinA)
  have hEq := contravariantHEquivalences_of_precomp hE₁
    (hO.symm ▸ contravariantHEquivalences_of_comp hiEquiv hE₂)
  refine ⟨g, ⟨G, hG⟩, m, hm, ?_, hg⟩
  exact rightFibrationPointwiseEquivalence_of_contravariantHEquivalences mO qR pR hEq


private theorem exists_final_compactCommaCore_of_sourceAdjoint
    {Y Z : SSet.{u + 1}} [Y.Quasicategory] [Z.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌)
    (m : Z ⟶ (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).toSSet)
    (hm : categoricalEquivalences m)
    (G : Y ⟶ Z) (hG : IsQuasicategoryLeftAdjoint (m ≫ compactArrowClassifierSource) G) :
    ∃ z : compactArrowCommaCore F _⦋0⦌, IsFinal (compactArrowCommaCore F) z ∧
      (compactArrowCommaCoreBase F).app (op ⦋0⦌) z =
        (m ≫ arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y)).app
          (op ⦋0⦌) (G.app (op ⦋0⦌) F) := by
  let L := etaleLocallyConstantCompactArrows Y
  let A := (arrowClassPullbackSubcategory L).toSSet
  let p : A ⟶ Y := arrowClassPullbackTarget L
  let a : A ⟶ Y := compactArrowClassifierSource
  let s : SliceClassification.sliceOver F ⟶ Y := SliceClassification.sliceProj F
  let f := m ≫ a
  let l := leftJoinExtensionsProjection (SSet.const (X := (Δ[0] : SSet.{u + 1})) F)
  let e := simplicialOvercategoryIsoShared (SSet.const (X := (Δ[0] : SSet.{u + 1})) F)
  let Q := pullback a s
  let R := arrowsInto f F
  let q : Q ⟶ A := pullback.fst a s
  let t := arrowsIntoProjection f F
  have he : e.hom ≫ l = s := simplicialOvercategoryIsoShared_projection _
  have hs : e.inv ≫ s = l := by
    rw [← he, Iso.inv_hom_id_assoc]
  let r : R ⟶ Q :=
    pullback.lift (t ≫ m) (pullback.fst l f ≫ e.inv) (by
      rw [Category.assoc, Category.assoc, hs]
      exact pullback.condition.symm)
  have hp := isRightFibration_arrowClassPullbackTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 (EtaleSliceFibration.isCartesianFibration_targetEval hY))
  let : InnerFibration p := hp.innerFibration
  let : A.Quasicategory := quasicategory_of_innerFibration p
  have hlR := (isRightFibration_iff_rightFibrations l).2 (rightFibrations_leftJoinExtensionsProjection _)
  have hsR : IsRightFibration s := isRightFibration_simplicialOvercategoryProjection _
  have hr : categoricalEquivalences r :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback l f).flip
      (IsPullback.of_hasPullback a s) (quasicategoryIsofibrations_of_isRightFibration hlR)
      (quasicategoryIsofibrations_of_isRightFibration hsR)
      (Category.comp_id f) ((Category.comp_id l).trans hs.symm)
      hm (categoricalEquivalences.id_mem _) (categoricalEquivalences.of_isIso _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨i, hi⟩ := exists_compactArrowCommaCoreClassifierPullbackIso hY F
  let j := r ≫ i.inv
  have hj : categoricalEquivalences j :=
    categoricalEquivalences.comp_mem _ _ hr (categoricalEquivalences.of_isIso _)
  let : R.Quasicategory := quasicategory_arrowsInto f F
  let : InnerFibration (compactArrowCommaCoreBase F) :=
    (isRightFibration_compactArrowCommaCoreBase hY F).innerFibration
  let : (compactArrowCommaCore F).Quasicategory := quasicategory_of_innerFibration (compactArrowCommaCoreBase F)
  obtain ⟨ε, hε⟩ := hG.exists_isUniversalArrowTo
  let εF := SliceClassification.homEdge ε F
  let zR := arrowsIntoVertex f εF
  have hzR : IsFinal R zR := (isUniversalArrowTo_iff_isFinal f εF).1 (hε F)
  have hZj := (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hj zR).1 hzR
  refine ⟨j.app (op ⦋0⦌) zR, hZj, ?_⟩
  have hi' : i.inv ≫ compactArrowCommaCoreBase F = q ≫ p := by
    rw [← hi, Iso.inv_hom_id_assoc]
  have hOver : j ≫ compactArrowCommaCoreBase F = t ≫ m ≫ p := by
    change (r ≫ i.inv) ≫ compactArrowCommaCoreBase F = _
    rw [Category.assoc, hi', ← Category.assoc]
    exact congrArg (· ≫ p) (pullback.lift_fst _ _ _)
  have hzOver := congrArg (fun q' ↦ q'.app (op ⦋0⦌) zR) hOver
  exact hzOver.trans (congrArg ((m ≫ p).app (op ⦋0⦌) ·) (arrowsIntoVertex_projection f εF))

/-- The explicit object of objects is the domain of the dependent product, along the universal
compact arrow, of the fixed target pulled back to its domain. The final object of the actual
compact comma core lies over that very value and gives a natural section equivalence
for all probes over the parameter category. -/
theorem exists_compactArrowCommaCore_dependentProductRepresentative
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ (e : (Δ[1] : SSet.{u + 1}) ⟶ Y)
      (_ : ClassifiesArrowClass (etaleLocallyConstantCompactArrows Y) e)
      (g : fixedTargetArrowFiber (edgeEndpointPoint e 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 0))
      (_ : (arrowPullbackCorrespondence e).IsAssociatedRight g)
      (R : Y ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 0))
      (_ : IsQuasicategoryLeftAdjoint (fixedTargetSource (edgeEndpointPoint e 0)) R)
      (P : fixedTargetArrowFiber (edgeEndpointPoint e 0) ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 1))
      (_ : IsQuasicategoryLeftAdjoint g P)
      (z : compactArrowCommaCore F _⦋0⦌), IsFinal (compactArrowCommaCore F) z ∧
        (compactArrowCommaCoreBase F).app (op ⦋0⦌) z =
          (fixedTargetSource (edgeEndpointPoint e 1)).app (op ⦋0⦌) ((R ≫ P).app (op ⦋0⦌) F) ∧
        let q := compactArrowCommaCoreBase F
        let representative := rightFibrationSliceRepresentative q
          ((isRightFibration_iff_rightFibrations q).1 (isRightFibration_compactArrowCommaCoreBase hY F)) z
        ∀ A : (Over Y)ᵒᵖ, HasSimplicialHomotopyInverse
          ((sectionSpacePostcomposeNatTrans _ _ representative.left representative.w).app A) := by
  obtain ⟨B, e, _, he⟩ := exists_classifyingObject_etaleLocallyConstantCompactArrows hY
  obtain ⟨g, hg, m, hm, hmEquiv, hms⟩ := exists_equivalent_compactClassifierPullbackFamily hY e he
  let E := edgeVertex e 0
  let U := fixedTargetArrowFiber (edgeEndpointPoint e 0)
  let V := fixedTargetArrowFiber (edgeEndpointPoint e 1)
  let s : U ⟶ Y := fixedTargetSource (edgeEndpointPoint e 0)
  let t : V ⟶ Y := fixedTargetSource (edgeEndpointPoint e 1)
  let sπ : SliceClassification.sliceOver E ⟶ Y := SliceClassification.sliceProj E
  let u : SliceClassification.sliceOver E ⟶ U := overcategoryToFixedTargetArrowFiber _
  obtain ⟨π, hπ, _⟩ := hY.exists_geometricMorphism_slice E
  let : (SliceClassification.sliceOver E).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨φ, hφ, _⟩ := EtaleSliceFibration.exists_etaleGeometricMorphism_arrowPullback hY e hg
  let : U.Quasicategory := φ.sourceTopos.quasicategory_ambient
  let : V.Quasicategory := φ.targetTopos.quasicategory_ambient
  obtain ⟨v, hv₁, hv₂⟩ := (categoricalEquivalences_iff_exists_inverse u).1
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
  have huv := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁
  have hvu := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₂
  have hs : u ≫ s = sπ := overcategoryToFixedTargetArrowFiber_source _
  have hvs : AreHomotopic (v ≫ sπ) s := by
    rw [← hs, ← Category.assoc]
    simpa only [Category.id_comp] using hvu.comp_right s
  let R := π.inverseImage ≫ u
  have hR : IsQuasicategoryLeftAdjoint s R :=
    (isQuasicategoryLeftAdjoint_comp v sπ u π.inverseImage
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hvu huv) hπ).of_areHomotopic_left hvs
  have hPush : IsQuasicategoryLeftAdjoint g φ.pushforward := hφ ▸ φ.adjunction
  have hCompose : IsQuasicategoryLeftAdjoint (m ≫ compactArrowClassifierSource) (R ≫ φ.pushforward) := by
    rw [hms]
    exact isQuasicategoryLeftAdjoint_comp g s φ.pushforward R hPush hR
  have hq := isRightFibration_fixedTargetSource (edgeEndpointPoint e 1)
  have hp := isRightFibration_arrowClassPullbackTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1
      (EtaleSliceFibration.isCartesianFibration_targetEval hY))
  let mO : Over.mk t ⟶ Over.mk (arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y)) :=
    Over.homMk m hm
  have hM : categoricalEquivalences m :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence mO
      ((isRightFibration_iff_rightFibrations _).1 hq)
      ((isRightFibration_iff_rightFibrations _).1 hp)).1 hmEquiv).categoricalEquivalences
  obtain ⟨z, hz, hzBase⟩ := exists_final_compactCommaCore_of_sourceAdjoint hY F m hM _ hCompose
  refine ⟨e, he, g, hg, R, hR, φ.pushforward, hPush, z, hz,
    hzBase.trans (congrArg (fun k ↦ k.app (op ⦋0⦌) ((R ≫ φ.pushforward).app (op ⦋0⦌) F)) hm), ?_⟩
  let q := compactArrowCommaCoreBase F
  let hq := isRightFibration_compactArrowCommaCoreBase hY F
  let hqR := (isRightFibration_iff_rightFibrations q).1 hq
  let : InnerFibration q := hq.innerFibration
  let : (compactArrowCommaCore F).Quasicategory := quasicategory_of_innerFibration q
  let representative := rightFibrationSliceRepresentative q hqR z
  have hRep := (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative q hqR z).1 hz
  have hSections := ((rightFibrationPointwiseEquivalence_tfae representative
    (rightFibrations_leftJoinExtensionsProjection _) hqR).out 1 3).1 hRep
  exact fun A ↦ (hSections A.unop).2.2

end HigherToposTheory
