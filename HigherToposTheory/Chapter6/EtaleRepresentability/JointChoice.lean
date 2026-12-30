module

import all HigherToposTheory.Chapter6.EtaleRepresentability.SliceLegs
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.IdentityMark
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricAction
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.EtaleSliceFibration
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter5.AccKappaSubcategory
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.LTopRepresentableSheaves

section
/-!
# Geometric leg compatibility for the fixed slice cone (HTT Lemma 6.3.5.25)

Proves for an ∞-topos `X`, a fixed terminal object `T` of `X`, and a single source
identification `iX : X ≅ slice(X, T)` in `ho LTop`:
1. The exact `FixedCone.exists_fixedSliceCone` slice-projection property for every `U : X _⦋0⦌`.
2. For every geometric morphism `f : Y ⟶ X` and its actual `f.lTopEdge`, existence of
   `iY : slice(Y, f^* T) ≅ Y` in `ho LTop` such that
   `iX.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e`.

The key geometric input is rigidity of `targetEval X : Fun(Δ¹, X) ⟶ X`: every Cartesian
autoequivalence of `targetEval X` strictly over `X` also preserves coCartesian edges (via its
strong inverse over `X` and `isCartesianEdge_comp_of_coherentInverse`) and therefore preserves
source evaluation `arrowEndpoint X 0 : Fun(Δ¹, X) ⟶ X` up to homotopy.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.GeometricLeg

open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

/-! ### Simultaneous fixed slice cone and geometric leg theorem -/

section MainTheorem

open HigherToposTheory.EtaleGroupoidResolution (sliceProjection sliceProjection_spec lTopVertex_eq_lTopVertexOf)

/-- Naturality with the two endpoint identifications on the specified edge. -/
private theorem alongEdge {E S : SSet.{u+1}} {p : E ⟶ S}
    {χ : (L.{u}.obj S).op ⟶ (LTop.{u} : SSet.{u+2})}
    (w : ClassifierWitness p χ) (α : (Δ[1] : SSet.{u+1}) ⟶ S)
    {U T : S _⦋0⦌} (h0 : edgeVertex α 0 = U) (h1 : edgeVertex α 1 = T)
    {g : pullback p (edgeEndpointPoint α 1) ⟶ pullback p (edgeEndpointPoint α 0)}
    (hg : (IntervalCorrespondence.ofEdge p α).IsAssociatedRight g)
    {x y : (largeCatInfinity.{u}) _⦋0⦌} (a : Edge x y)
    (ha : SSet.yonedaEquiv (opEdgeMap ((uliftStdIso.{u+1,u+2} ⦋1⦌).inv ≫ L.{u}.map α) ≫
      χ ≫ LTop.{u}.ι) = a.edge)
    (hx : x = (χ ≫ LTop.{u}.ι).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up T)))
    (hy : y = (χ ≫ LTop.{u}.ι).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U))) :
    AreHomotopic
      (catInfinity.edgeFunctor (a.ofEq hx hy) ≫ fibEquiv w U)
      (fibEquiv w T ≫ eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const h1.symm)) ≫
        g ≫ eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const h0))) := by
  let k := opEdgeMap ((uliftStdIso.{u+1,u+2} ⦋1⦌).inv ≫ L.{u}.map α) ≫ χ ≫ LTop.{u}.ι
  let b := Edge.mk' (SSet.yonedaEquiv k)
  have hs := (congrArg ((largeCatInfinity.{u}).δ 1) ha).trans (a.src_eq.trans hx)
  have ht := (congrArg ((largeCatInfinity.{u}).δ 0) ha).trans (a.tgt_eq.trans hy)
  have he : a.ofEq hx hy = b.ofEq hs ht := Edge.ext ha.symm
  rw [he, catInfinity.edgeFunctor_ofEq, Category.assoc, Category.assoc]
  exact fibEquiv_naturality w α h0 h1 hg
    (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hs)
    (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) ht)

private theorem lowerEdge {X : SSet.{u+1}} {T U : X _⦋0⦌}
    (a : (sliceBase X).op.Edge (sliceBaseOpVertex T) (sliceBaseOpVertex U)) :
    ∃ α : (Δ[1] : SSet.{u+1}) ⟶ X, edgeVertex α 0 = U ∧ edgeVertex α 1 = T ∧
      opEdgeMap ((uliftStdIso.{u+1,u+2} ⦋1⦌).inv ≫ L.{u}.map α) = SSet.yonedaEquiv.symm a.edge := by
  let αOp : (Δ[1] : SSet.{u + 2}) ⟶ (L.{u}.obj X).op := SSet.yonedaEquiv.symm a.edge
  let αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj X :=
    SSet.yonedaEquiv.symm (opObjEquiv a.edge)
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    fullyFaithfulSSetULift.{u + 1, u + 2}.preimage ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ≫ αL)
  have hαL_eq : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.{u}.map α = αL := by
    dsimp only [α]
    rw [fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage, Iso.inv_hom_id_assoc]
  have hOp_eq : opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.{u}.map α) = αOp := by
    rw [hαL_eq]
    apply SSet.yonedaEquiv.injective
    dsimp only [αOp, αL]
    rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_symm_app]
    have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u+2} ⦋1⦌).inv) =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      fin_cases i <;> rfl
    rw [h, Equiv.apply_symm_apply, op_id]
    simp
  have hα0 : edgeVertex α 0 = U := by
    have h0 : (L.{u}.obj X).op.δ 0 (SSet.yonedaEquiv αOp) = sliceBaseOpVertex U := by
      dsimp only [αOp]; rw [Equiv.apply_symm_apply]; exact a.tgt_eq
    rw [← hOp_eq, delta_yonedaEquiv_local, opEdgeMap_δ_zero, edgeVertex_ulift_zero] at h0
    exact congrArg ULift.down (opObjEquiv.symm.injective h0)
  have hα1 : edgeVertex α 1 = T := by
    have h1 : (L.{u}.obj X).op.δ 1 (SSet.yonedaEquiv αOp) = sliceBaseOpVertex T := by
      dsimp only [αOp]; rw [Equiv.apply_symm_apply]; exact a.src_eq
    rw [← hOp_eq, delta_yonedaEquiv_local, opEdgeMap_δ_one, edgeVertex_ulift_one] at h1
    exact congrArg ULift.down (opObjEquiv.symm.injective h1)
  exact ⟨α, hα0, hα1, hOp_eq⟩

private theorem transportComparison {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
    {T U : X _⦋0⦌} (ht : IsFinal X T)
    (uU_inv : fixedTargetArrowFiber (SSet.const U) ⟶ simplicialOvercategory (SSet.const U))
    (hUU1 : AreHomotopic (overcategoryToFixedTargetArrowFiber (SSet.const U) ≫ uU_inv) (𝟙 _)) :
    ∀ (p0 p1 : (Δ[0] : SSet.{u + 1}) ⟶ X) (hp0 : p0 = SSet.const U)
      (hp1 : p1 = SSet.const T)
      (gS : simplicialOvercategory p1 ⟶ simplicialOvercategory p0)
      (gA : fixedTargetArrowFiber p1 ⟶ fixedTargetArrowFiber p0)
      (_hAS : AreHomotopic (gS ≫ overcategoryToFixedTargetArrowFiber p0)
        (overcategoryToFixedTargetArrowFiber p1 ≫ gA))
      (_hSP' : AreHomotopic ((sliceProjection hX T).inverseImage ≫
        eqToHom (congrArg (fun q ↦ simplicialOvercategory q) hp1.symm) ≫ gS ≫
          eqToHom (congrArg (fun q ↦ simplicialOvercategory q) hp0))
        (sliceProjection hX U).inverseImage),
      AreHomotopic
        (eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) hp1.symm) ≫ gA ≫
          eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) hp0) ≫ uU_inv)
        (fiberSourceProj T ≫ (sliceProjection hX U).inverseImage) := by
  have := hX.quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX T).quasicategory_ambient
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rintro _ _ rfl rfl gS gA hAS hSP'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hSP' ⊢
  obtain ⟨uT_inv, huT_inv, hUT1, hUT2⟩ :=
    exists_homotopyInverse' (categoricalEquivalences_targetEvalFiber_comparison hX T)
  have h1 : AreHomotopic (uT_inv ≫ overcategoryToFixedTargetArrowFiber (SSet.const T) ≫ gA ≫ uU_inv)
      (gA ≫ uU_inv) := by
    simpa only [Category.assoc, Category.id_comp] using hUT2.comp_right (gA ≫ uU_inv)
  have h2 : AreHomotopic (uT_inv ≫ (gS ≫ overcategoryToFixedTargetArrowFiber (SSet.const U)) ≫ uU_inv)
      (uT_inv ≫ gS) := by
    simpa only [Category.assoc, Category.comp_id] using (hUU1.comp_left gS).comp_left uT_inv
  have hGA : AreHomotopic (gA ≫ uU_inv) (uT_inv ≫ gS) :=
    h1.symm.trans (((hAS.symm.comp_right uU_inv).comp_left uT_inv).trans h2)
  have hFin : AreHomotopic
      (simplicialOvercategoryProjection (SSet.const T) ≫ (sliceProjection hX T).inverseImage)
      (𝟙 _) := by
    obtain ⟨q, -, hq1, hq2⟩ := exists_homotopyInverse'
      (categoricalEquivalence_of_rlp_monomorphisms
        (by rw [SSet.rlp_monomorphisms]; exact
          (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection T).1 ht))
    exact (((sliceProjection_spec hX T).1.areHomotopic_rightAdjoint
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hq1 hq2)).comp_left _).trans hq1
  have hUT : AreHomotopic uT_inv (fiberSourceProj T ≫ (sliceProjection hX T).inverseImage) := by
    have ha : AreHomotopic (uT_inv ≫ simplicialOvercategoryProjection (SSet.const T) ≫
        (sliceProjection hX T).inverseImage) uT_inv := by
      simpa only [Category.comp_id] using hFin.comp_left uT_inv
    have hb : AreHomotopic ((uT_inv ≫ overcategoryToFixedTargetArrowFiber (SSet.const T)) ≫
        fiberSourceProj T ≫ (sliceProjection hX T).inverseImage)
        (fiberSourceProj T ≫ (sliceProjection hX T).inverseImage) := by
      simpa only [Category.id_comp] using hUT2.comp_right _
    rw [← overcategoryToFixedTargetArrowFiber_source (SSet.const T)] at ha
    simpa only [Category.assoc] using ha.symm.trans (by simpa only [Category.assoc] using hb)
  exact hGA.trans ((hUT.comp_right gS).trans (by
    simpa only [Category.assoc] using hSP'.comp_left (fiberSourceProj T)))

private theorem sliceTransport {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
    {T U : X _⦋0⦌} (ht : IsFinal X T) (α : (Δ[1] : SSet.{u+1}) ⟶ X)
    (hα0 : edgeVertex α 0 = U) (hα1 : edgeVertex α 1 = T)
    {gArr : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint α 0)}
    (hgArr : (arrowPullbackCorrespondence α).IsAssociatedRight gArr)
    (uU_inv : fixedTargetArrowFiber (SSet.const U) ⟶ simplicialOvercategory (SSet.const U))
    (hUU1 : AreHomotopic (overcategoryToFixedTargetArrowFiber (SSet.const U) ≫ uU_inv) (𝟙 _)) :
    AreHomotopic
      (eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) (congrArg SSet.const hα1.symm)) ≫ gArr ≫
        eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) (congrArg SSet.const hα0)) ≫ uU_inv)
      (fiberSourceProj T ≫ (sliceProjection hX U).inverseImage) := by
  have := hX.quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX T).quasicategory_ambient
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨gSl, hgSl⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hX) α
  have hArrSl := areHomotopic_slicePullback_arrowPullback (isCartesianFibration_targetEval hX)
    α gSl hgSl gArr hgArr
  have hSP : AreHomotopic
      ((sliceProjection hX T).inverseImage ≫
        eqToHom (congrArg (fun q ↦ simplicialOvercategory q) (congrArg SSet.const hα1.symm)) ≫ gSl ≫
        eqToHom (congrArg (fun q ↦ simplicialOvercategory q) (congrArg SSet.const hα0)))
      (sliceProjection hX U).inverseImage := by
    have aux : ∀ {U' T' : X _⦋0⦌} (β : (Δ[1] : SSet.{u + 1}) ⟶ X)
        (h0 : edgeVertex β 0 = U') (h1 : edgeVertex β 1 = T')
        (gS : simplicialOvercategory (edgeEndpointPoint β 1) ⟶
          simplicialOvercategory (edgeEndpointPoint β 0)),
        (slicePullbackCorrespondence β).IsAssociatedRight gS →
        AreHomotopic
          ((sliceProjection hX T').inverseImage ≫
            eqToHom (congrArg (fun q ↦ simplicialOvercategory q) (congrArg SSet.const h1.symm)) ≫ gS ≫
            eqToHom (congrArg (fun q ↦ simplicialOvercategory q) (congrArg SSet.const h0)))
          (sliceProjection hX U').inverseImage := by
      rintro U' T' β rfl rfl gS hgS
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact areHomotopic_slicePullback_comp_sliceInverseImage hX β hgS
        (sliceProjection hX _) (sliceProjection_spec hX _).1
        (sliceProjection hX _) (sliceProjection_spec hX _).1
    exact aux α hα0 hα1 gSl hgSl
  have hPt0 : edgeEndpointPoint α 0 = SSet.const U := congrArg SSet.const hα0
  have hPt1 : edgeEndpointPoint α 1 = SSet.const T := congrArg SSet.const hα1
  exact transportComparison hX ht uU_inv hUU1 _ _ hPt0 hPt1 gSl gArr hArrSl hSP

/-- Property 1 (fixed slice cone) for the canonical source identification `iX` from a witness `wX`. -/
private theorem fixedSliceCone_of_witness {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌) (ht : IsFinal X T)
    (wX : ClassifierWitness (targetEval X) (etaleSliceFamily.{u} ⟨X, hX⟩))
    (iX : mk₀ (lTopVertex (LTopStrict.of hX)) ≅
      mk₀ ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex T)))
    (eX : Edge (lTopVertex (LTopStrict.of hX))
      ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex T)))
    (heX : homMk eX = iX.hom)
    (heX_pT : AreHomotopic
      (lTopBaseIso hX ≫ catInfinity.edgeFunctor (eX.map LTop.{u}.ι) ≫
        fibEquiv wX T ≫ fiberSourceProj T) (𝟙 X)) :
    let C := etaleSliceFamily.{u} ⟨X, hX⟩
    ∀ U : X _⦋0⦌,
      ∃ (j : mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex U)) ≅
          mk₀ (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos)))
        (p : Edge (lTopVertex (LTopStrict.of hX))
          (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos))),
        p.edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge ∧
        ∀ a : (sliceBase X).op.Edge (sliceBaseOpVertex T) (sliceBaseOpVertex U),
          iX.hom ≫ (mapHomotopyCategory C).map (homMk a) ≫ j.hom = homMk p := by
  intro C U
  have := hX.quasicategory_ambient
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let pT : (chiObj C T).1 ⟶ X := fibEquiv wX T ≫ fiberSourceProj T
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX T).quasicategory_ambient
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨uU_inv, huU_inv, hUU1, hUU2⟩ :=
    exists_homotopyInverse' (categoricalEquivalences_targetEvalFiber_comparison hX U)
  let dU := fibEquiv wX U ≫ uU_inv
  have hdU : categoricalEquivalences dU :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fibEquiv wX U) huU_inv
  obtain ⟨eU, heUIso, heUFun⟩ := exists_lTopIso_of_categoricalEquivalences
    (x := C.app (op ⦋0⦌) (sliceBaseOpVertex U))
    (y := lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos))
    (dU ≫ lTopBaseIso (sliceProjection hX U).sourceTopos)
    (categoricalEquivalences.comp_mem _ _ hdU (categoricalEquivalences.of_isIso _))
  refine ⟨asIso (homMk eU), leg (sliceProjection hX U), leg_simplex _, fun a ↦ ?_⟩
  rw [mapHomotopyCategory_map_homMk, ← heX]
  change homMk eX ≫ homMk (a.map C) ≫ homMk eU = homMk (leg (sliceProjection hX U))
  apply lTop_triple_eq_of_areHomotopic
  obtain ⟨α, hα0, hα1, hOp_eq⟩ := lowerEdge a
  obtain ⟨gArr, hgArr⟩ := (arrowPullbackCorrespondence α).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval X) α)
      (isCartesianFibration_targetEval hX))
  have hNat := alongEdge wX α hα0 hα1 hgArr ((a.map C).map LTop.{u}.ι)
    (by rw [hOp_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl) rfl rfl
  have hSlInv := sliceTransport hX ht α hα0 hα1 hgArr uU_inv hUU1
  have hRHS : catInfinity.edgeFunctor ((leg (sliceProjection hX U)).map LTop.{u}.ι) =
      eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))) ≫
        (sliceProjection hX U).inverseImage ≫ lTopBaseIso (sliceProjection hX U).sourceTopos :=
    edgeFunctorLTop (.of_geometricMorphism (sliceProjection hX U))
  rw [heUFun, hRHS]
  have hMid : AreHomotopic
      (catInfinity.edgeFunctor (eX.map LTop.{u}.ι) ≫
        catInfinity.edgeFunctor ((a.map C).map LTop.{u}.ι) ≫ dU)
      (eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))) ≫
        (sliceProjection hX U).inverseImage) := by
    have h1 : AreHomotopic
        (catInfinity.edgeFunctor ((a.map C).map LTop.{u}.ι) ≫ dU)
        (fibEquiv wX T ≫ fiberSourceProj T ≫ (sliceProjection hX U).inverseImage) := by
      have hN := hNat.comp_right uU_inv
      dsimp only [dU]
      simpa only [Category.assoc] using! hN.trans (by
        simpa only [Category.assoc] using hSlInv.comp_left (fibEquiv wX T))
    have h2 := h1.comp_left (catInfinity.edgeFunctor (eX.map LTop.{u}.ι))
    have h3 := (heX_pT.comp_right (sliceProjection hX U).inverseImage).comp_left
      (eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))))
    simp only [lTopBaseIso, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h3
    exact h2.trans h3
  simpa only [Category.assoc] using hMid.comp_right (lTopBaseIso (sliceProjection hX U).sourceTopos)

section Restrict
variable {E S D B : SSet.{u+1}} {qRel : E ⟶ S} {p : D ⟶ B}
  {χRel : (L.{u}.obj S).op ⟶ (LTop.{u} : SSet.{u+2})}
  {C : (L.{u}.obj B).op ⟶ (LTop.{u} : SSet.{u+2})}

/-- Restrict the given classifying equivalence. Retain its equation over the
original total space so that the fiber comparison uses the same witness. -/
private theorem restrictMap (wRel : ClassifierWitness qRel χRel)
    (hp : IsCartesianFibration p) (i : B ⟶ S)
    (j : pullback qRel i ≅ D) (hj : j.hom ≫ p = pullback.snd qRel i)
    (hpAmb₁ : L.{u}.map i ≫ pAmb χRel = pAmb C) :
    ∃ w : ClassifierWitness p C,
      w.m ≫ L.{u}.map (j.inv ≫ pullback.fst qRel i) =
      (eqToIso (congrArg (fun q ↦ pullback ambientUniversalProjection.{u+1}.hom q) hpAmb₁.symm) ≪≫
        pullbackCompIso _ (pAmb χRel) (L.{u}.map i)).hom ≫
      pullback.fst _ _ ≫ wRel.m := by
  have hqRel := wRel.hp
  let qAmb := ambientUniversalProjection.{u + 1}.hom
  let eLeft : pullback qAmb (pAmb C) ≅
      pullback (pullback.snd qAmb (pAmb χRel)) (L.{u}.map i) :=
    eqToIso (congrArg (fun q ↦ pullback qAmb q) hpAmb₁.symm) ≪≫
      pullbackCompIso qAmb (pAmb χRel) (L.{u}.map i)
  have heLeft_snd : eLeft.hom ≫
      pullback.snd (pullback.snd qAmb (pAmb χRel)) (L.{u}.map i) =
      pullback.snd qAmb (pAmb C) := by
    dsimp only [eLeft]
    rw [Iso.trans_hom, Category.assoc, pullbackCompIso_hom_snd]
    exact eqToIso_pullback_hom_snd qAmb hpAmb₁.symm
  let eRight : pullback (L.{u}.map qRel) (L.{u}.map i) ≅
      L.{u}.obj D :=
    ((IsPullback.of_hasPullback qRel i).map L.{u}).isoPullback.symm ≪≫
      L.{u}.mapIso j
  have heRight_snd : eRight.hom ≫ L.{u}.map p =
      pullback.snd (L.{u}.map qRel) (L.{u}.map i) := by
    dsimp only [eRight]
    rw [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, ← L.{u}.map_comp,
      hj, Iso.symm_hom, IsPullback.isoPullback_inv_snd]
  let mRel₁ : pullback qAmb (pAmb C) ⟶ L.{u}.obj D :=
    eLeft.hom ≫ baseChangeMap wRel.over (L.{u}.map i) ≫ eRight.hom
  have hmRel₁_over : mRel₁ ≫ L.{u}.map p = pullback.snd qAmb (pAmb C) := by
    dsimp only [mRel₁]
    rw [Category.assoc, Category.assoc, heRight_snd, baseChangeMap_snd, heLeft_snd]
  have hqAmbRel : IsCartesianFibration (pullback.snd qAmb (pAmb χRel)) :=
    isCartesianFibration_ambientPullback (pAmb χRel)
  have hmRel₁_cart : ∀ k, IsCartesianEdge (pullback.snd qAmb (pAmb C)) k →
      IsCartesianEdge (L.{u}.map p) (k ≫ mRel₁) := by
    intro k hk
    have h1 : IsCartesianEdge
        (pullback.snd (pullback.snd qAmb (pAmb χRel)) (L.{u}.map i))
        (k ≫ eLeft.hom) :=
      MarkedSSet.isCartesianEdge_iso_hom (Over.isoMk eLeft heLeft_snd) k hk
    have h2 := hqAmbRel.isCartesianEdge_comp_baseChangeMap wRel.over
      (L.{u}.map i) wRel.cart (k ≫ eLeft.hom) h1
    have h3 := MarkedSSet.isCartesianEdge_iso_hom (Over.isoMk eRight heRight_snd) _ h2
    simpa only [mRel₁, Category.assoc] using! h3
  have hmRel₁_eq : SimplicialMap.IsCategoricalEquivalence mRel₁ := by
    have hB : categoricalEquivalences (baseChangeMap wRel.over (L.{u}.map i)) :=
      categoricalEquivalences_baseChangeMap_of_categoricalFibrations
        hqAmbRel.categoricalFibrations_of_arbitrary_base
        (isCartesianFibration_ulift hqRel).categoricalFibrations_of_arbitrary_base
        wRel.over wRel.equiv.categoricalEquivalences _
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences mRel₁).2
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eLeft.hom)
        (categoricalEquivalences.comp_mem _ _ hB (categoricalEquivalences.of_isIso eRight.hom)))
  let wRel₁ : ClassifierWitness p C :=
    ⟨hp, mRel₁, hmRel₁_over, hmRel₁_cart, hmRel₁_eq⟩

  refine ⟨wRel₁, ?_⟩
  change mRel₁ ≫ _ = eLeft.hom ≫ _ ≫ wRel.m
  have hr : eRight.hom ≫ L.{u}.map (j.inv ≫ pullback.fst qRel i) =
      pullback.fst (L.{u}.map qRel) (L.{u}.map i) := by
    dsimp only [eRight]
    rw [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, ← L.{u}.map_comp,
      Iso.hom_inv_id_assoc, Iso.symm_hom, IsPullback.isoPullback_inv_fst]
  dsimp only [mRel₁]
  rw [Category.assoc, Category.assoc, hr, baseChangeMap_fst]
private abbrev Q := ambientUniversalProjection.{u+1}.hom

private def entry (χ : (L.{u}.obj S).op ⟶ (LTop.{u} : SSet.{u+2})) (s : S _⦋0⦌) :
    L.{u}.obj (chiObj χ s).1 ⟶ pullback Q.{u} (pAmb χ) :=
  eqToHom (by rw [← ambVertex_eq χ s]; rfl) ≫
    ambientUniversalFiberComparison.{u+1} (sPt s ≫ pAmb χ) ≫
      (wFiberToAmb χ s).inv ≫ pullback.fst _ _

private theorem fiberFst (w : ClassifierWitness qRel χRel) (s : S _⦋0⦌) :
    L.{u}.map (fibEquiv w s ≫ pullback.fst qRel (SSet.const s)) = entry χRel s ≫ w.m := by
  have hz : (zFiberIso qRel s).inv ≫ L.{u}.map (pullback.fst qRel (SSet.const s)) =
      pullback.fst (L.{u}.map qRel) (sPt s) := by
    rw [← (hPbZ_gen qRel s).isoPullback_hom_fst]
    exact Iso.inv_hom_id_assoc _ _
  rw [L.{u}.map_comp, map_fibEquiv]
  simp only [fibEquivL, entry, Category.assoc, hz, baseChangeMap_fst]

private theorem entryFst (χ : (L.{u}.obj S).op ⟶ (LTop.{u} : SSet.{u+2})) (s : S _⦋0⦌) :
    entry χ s ≫ pullback.fst Q.{u} (pAmb χ) =
      eqToHom (by rw [← ambVertex_eq χ s]; rfl) ≫
        ambientUniversalFiberComparison.{u+1} (sPt s ≫ pAmb χ) ≫ pullback.fst _ _ := by
  have hh : (wFiberToAmb χ s).hom ≫ pullback.fst Q.{u} (sPt s ≫ pAmb χ) =
      pullback.fst (pullback.snd Q.{u} (pAmb χ)) (sPt s) ≫ pullback.fst Q.{u} (pAmb χ) :=
    IsPullback.isoPullback_hom_fst _
  simp only [entry, Category.assoc, ← hh, Iso.inv_hom_id_assoc]

private theorem entrySnd (χ : (L.{u}.obj S).op ⟶ (LTop.{u} : SSet.{u+2})) (s : S _⦋0⦌) :
    entry χ s ≫ pullback.snd Q.{u} (pAmb χ) = SSet.const (ULift.up s) := by
  simp only [entry, Category.assoc, pullback.condition, sPt, SSet.comp_const]

private theorem entryChange (i : B ⟶ S) (T : B _⦋0⦌) (s : S _⦋0⦌)
    (hs : s = i.app (op ⦋0⦌) T) (h : L.{u}.map i ≫ pAmb χRel = pAmb C)
    (e : (chiObj χRel s).1 = (chiObj C T).1) :
    entry χRel s = L.{u}.map (eqToHom e) ≫ entry C T ≫
      (eqToIso (congrArg (fun q ↦ pullback Q.{u} q) h.symm) ≪≫
        pullbackCompIso _ (pAmb χRel) (L.{u}.map i)).hom ≫ pullback.fst _ _ := by
  have ha : sPt s ≫ pAmb χRel = sPt T ≫ pAmb C := by
    rw [← h, ← Category.assoc, show sPt T ≫ L.{u}.map i = sPt s by rw [hs]; exact SSet.const_comp _ _]
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, Category.assoc, pullbackCompIso_hom_fst_fst,
      eqToIso_pullback_hom_fst Q.{u} h.symm, entryFst, eqToHom_map]
    have aux {A B : SSet.{u+2}} (a b : (Δ[0] : SSet.{u+2}) ⟶ ambientOppositeCatInfinity.{u+1})
        (hab : a = b) (e : A = B)
        (ha : A = (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u+1}
          (SSet.yonedaEquiv a))).obj)
        (hb : B = (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u+1}
          (SSet.yonedaEquiv b))).obj) :
        eqToHom ha ≫ ambientUniversalFiberComparison a ≫ pullback.fst _ _ =
          eqToHom e ≫ eqToHom hb ≫ ambientUniversalFiberComparison b ≫ pullback.fst _ _ := by
      subst b B
      rw [eqToHom_refl, Category.id_comp]
    apply aux _ _ ha
  · simp only [Iso.trans_hom, Category.assoc, pullback.condition, entrySnd]
    rw [← Category.assoc (pullbackCompIso _ _ _).hom, pullbackCompIso_hom_snd,
      ← Category.assoc (eqToIso _).hom, eqToIso_pullback_hom_snd Q.{u} h.symm,
      ← Category.assoc (entry _ _), entrySnd, SSet.const_comp, SSet.comp_const, hs]
    rfl

private theorem restrictFiber (wRel : ClassifierWitness qRel χRel)
    (hp : IsCartesianFibration p) (i : B ⟶ S) [Mono i]
    (j : pullback qRel i ≅ D) (hj : j.hom ≫ p = pullback.snd qRel i)
    (hχ : opFunctor.map (L.{u}.map i) ≫ χRel = C)
    (T : B _⦋0⦌) (s : S _⦋0⦌) (hs : s = i.app (op ⦋0⦌) T)
    (φ : pullback qRel (SSet.const s : Δ[0] ⟶ _) ≅ pullback p (SSet.const T : Δ[0] ⟶ _))
    (hφ : φ.hom ≫ pullback.fst p (SSet.const T) ≫ j.inv ≫ pullback.fst qRel i =
      pullback.fst qRel (SSet.const s))
    (e : (chiObj χRel s).1 = (chiObj C T).1) :
    ∃ w : ClassifierWitness p C, fibEquiv wRel s ≫ φ.hom = eqToHom e ≫ fibEquiv w T := by
  have h : L.{u}.map i ≫ pAmb χRel = pAmb C := by
    subst C
    dsimp only [pAmb, oppositeOfClassifier]
    rw [Category.assoc (opFunctor.map _), opFunctor.map_comp (opFunctor.map _)]
    erw [← Category.assoc, opFunctorCompOpFunctorIso.inv.naturality]
  obtain ⟨w, hw⟩ := restrictMap wRel hp i j hj h
  refine ⟨w, ?_⟩
  have : Mono (SSet.const T : Δ[0] ⟶ B) := stdSimplex.isTerminalObj₀.mono_from _
  apply (cancel_mono (pullback.fst p (SSet.const T) ≫ j.inv ≫ pullback.fst qRel i)).1
  rw [Category.assoc, hφ, Category.assoc, ← Category.assoc (fibEquiv w T)]
  apply fullyFaithfulSSetULift.{u+1,u+2}.map_injective
  erw [fiberFst, L.{u}.map_comp, L.{u}.map_comp, fiberFst, Category.assoc (entry C T), hw,
    entryChange i T s hs h e]
  simp only [Category.assoc]
end Restrict

private theorem verticalEdge {X Y : SSet.{u+1}} (T : X _⦋0⦌)
    (f : GeometricMorphism.{u,u+1} Y X) :
    let eT := lift (SSet.const T) (𝟙 (Δ[1] : SSet.{u+1}))
    opEdgeMap ((uliftStdIso.{u+1,u+2} ⦋1⦌).inv ≫ L.{u}.map eT) ≫
        (flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h =
      SSet.yonedaEquiv.symm (MarkDirect.sliceEdge T f).edge := by
  intro eT
  rw [MarkDirect.sliceEdge, SliceClassification.homEdge_yoneda, ← Category.assoc]
  congr 1
  apply (Iso.comp_inv_eq _).2
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply opObjEquiv.injective
  apply ULift.ext
  apply Prod.ext
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    rfl

/-- Changing the classification witness preserves source evaluation at T. -/
private theorem rigidAt {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X) (T : X _⦋0⦌)
    (wX wRel₁ : ClassifierWitness (targetEval X) (etaleSliceFamily.{u} ⟨X,hX⟩)) :
    AreHomotopic (fibEquiv wX T ≫ fiberSourceProj T) (fibEquiv wRel₁ T ≫ fiberSourceProj T) := by
  have := hX.quasicategory_ambient
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) X
  obtain ⟨α, hα, hαCart, hαEq, hαFib⟩ := fibEquiv_comparison wX wRel₁
  have hRig : AreHomotopic (α ≫ arrowEndpoint X 0) (arrowEndpoint X 0) :=
    rigidity_targetEval (isCartesianFibration_targetEval hX) hα hαCart hαEq
  have h1 : AreHomotopic (fibEquiv wX T ≫ baseChangeMap hα (SSet.const T) ≫ fiberSourceProj T)
      (fibEquiv wRel₁ T ≫ fiberSourceProj T) := by
    simpa only [Category.assoc] using (hαFib T).comp_right (fiberSourceProj T)
  have h2 : baseChangeMap hα (SSet.const T) ≫ fiberSourceProj T =
      pullback.fst (targetEval X) (SSet.const T) ≫ α ≫ arrowEndpoint X 0 := by
    dsimp only [fiberSourceProj]
    rw [← Category.assoc, baseChangeMap_fst, Category.assoc]
  have h3 : AreHomotopic (baseChangeMap hα (SSet.const T) ≫ fiberSourceProj T)
      (fiberSourceProj T) := by
    rw [h2]
    exact hRig.comp_left (pullback.fst (targetEval X) (SSet.const T))
  exact (h3.comp_left (fibEquiv wX T)).symm.trans h1

private theorem sourceOfRelativeMap {X Y : SSet.{u+1}} (T : X _⦋0⦌) (f : GeometricMorphism.{u,u+1} Y X) :
    let p₀ := pullback.snd (targetEval Y) f.inverseImage
    let Φ := relSlicePhi f
    let hΦ : Φ ≫ p₀ = targetEval X := relSlicePhi_snd f
    pullback.lift (pullback.fst (targetEval X) (SSet.const T) ≫ Φ)
      (pullback.snd (targetEval X) (SSet.const T)) (by rw [Category.assoc, hΦ, pullback.condition]) ≫
      (pullbackCompIso (targetEval Y) f.inverseImage (SSet.const T)).inv ≫
      eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) (SSet.const_comp T f.inverseImage)) ≫
      fiberSourceProj (f.inverseImage.app (op ⦋0⦌) T) =
      fiberSourceProj T ≫ f.inverseImage := by
    intro p₀ Φ hΦ
    dsimp only [fiberSourceProj]
    have hFst : eqToHom (congrArg (fun q ↦ fixedTargetArrowFiber q) (SSet.const_comp T f.inverseImage)) ≫
        pullback.fst (targetEval Y) (SSet.const (f.inverseImage.app (op ⦋0⦌) T)) =
        pullback.fst (targetEval Y) (SSet.const T ≫ f.inverseImage) :=
      eqToIso_pullback_hom_fst (targetEval Y) (SSet.const_comp T f.inverseImage)
    rw [← Category.assoc (eqToHom _) (pullback.fst (targetEval Y) _) (arrowEndpoint Y 0), hFst,
      ← Category.assoc (pullbackCompIso (targetEval Y) f.inverseImage (SSet.const T)).inv,
      pullbackCompIso_inv_fst, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst_assoc,
      Category.assoc (pullback.fst (targetEval X) _) Φ,
      show Φ ≫ pullback.fst (targetEval Y) f.inverseImage =
        (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage from pullback.lift_fst _ _ _,
      Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp (0 : Fin 2) f.inverseImage,
      Category.assoc]

private theorem mixedEq {X Y : SSet.{u+1}} (T : X _⦋0⦌) (f : GeometricMorphism.{u,u+1} Y X) :
    let p₀ := pullback.snd (targetEval Y) f.inverseImage
    let Φ := relSlicePhi f
    let qRel := relCorrProj p₀ Φ
    let sT0 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    let sT1 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    let hsT1 : SSet.const sT1 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₁ := (SSet.const_comp T SSet.ι₁).symm
    let hsT0 : SSet.const sT0 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₀ := (SSet.const_comp T SSet.ι₀).symm
    let hΦ : Φ ≫ p₀ = targetEval X := relSlicePhi_snd f
    ∀ (q1 q0 : (Δ[0] : SSet.{u + 1}) ⟶ X)
      (hq1 : q1 = SSet.const T) (hq0 : q0 = SSet.const T)
      (p1 p0 : (Δ[0] : SSet.{u + 1}) ⟶ X ⊗ Δ[1])
      (hp1 : p1 = q1 ≫ SSet.ι₁) (hp0 : p0 = q0 ≫ SSet.ι₀)
      (hs1 : p1 = SSet.const sT1) (hs0 : p0 = SSet.const sT0),
      (eqToHom (congrArg (fun q ↦ pullback qRel q) hs1.symm) ≫
        ((eqToIso (congrArg (fun q ↦ pullback qRel q) hp1) ≪≫ relCorrVertexFiberOneIso p₀ Φ hΦ q1).hom ≫
          pullback.lift (pullback.fst (targetEval X) q1 ≫ Φ) (pullback.snd (targetEval X) q1)
            (by rw [Category.assoc, hΦ, pullback.condition]) ≫
          eqToHom (congrArg (fun q ↦ pullback p₀ q) (hq1.trans hq0.symm)) ≫
          (eqToIso (congrArg (fun q ↦ pullback qRel q) hp0) ≪≫ relCorrVertexFiberZeroIso p₀ Φ q0).inv) ≫
        eqToHom (congrArg (fun q ↦ pullback qRel q) hs0)) ≫
      (eqToIso (congrArg (fun q ↦ pullback qRel q) hsT0) ≪≫ relCorrVertexFiberZeroIso p₀ Φ (SSet.const T) ≪≫
        (pullbackCompIso (targetEval Y) f.inverseImage (SSet.const T)).symm ≪≫
        eqToIso (congrArg (fun q ↦ fixedTargetArrowFiber q) (SSet.const_comp T f.inverseImage))).hom ≫
      fiberSourceProj (f.inverseImage.app (op ⦋0⦌) T) =
      eqToHom (congrArg (fun q ↦ pullback qRel q) hsT1) ≫
        (relCorrVertexFiberOneIso p₀ Φ hΦ (SSet.const T)).hom ≫ fiberSourceProj T ≫ f.inverseImage := by
    intro p₀ Φ qRel sT0 sT1 hsT1 hsT0 hΦ
    rintro _ _ rfl rfl _ _ rfl rfl hs1 hs0
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_assoc]
    rw [sourceOfRelativeMap T f, fiberSourceProj, Category.assoc]

private theorem verticalFaces {X : SSet.{u+1}} (T : X _⦋0⦌) :
    let eT := lift (SSet.const T) (𝟙 (Δ[1] : SSet.{u+1}))
    let sT0 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    let sT1 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    edgeVertex eT 0 = sT0 ∧ edgeVertex eT 1 = sT1 := by
  intro eT sT0 sT1
  have heT0 : edgeVertex eT 0 = sT0 := by
    rw [edgeVertex_zero_eq, ← SSet.yonedaEquiv_const sT0]
    apply congrArg SSet.yonedaEquiv
    rw [show SSet.const sT0 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₀ from (SSet.const_comp _ _).symm]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [eT, Category.assoc, lift_fst, lift_snd, SSet.ι₀_fst, SSet.ι₀_snd,
        Category.comp_id, SSet.comp_const, stdSimplex.δ_one_eq_const]
  have heT1 : edgeVertex eT 1 = sT1 := by
    rw [edgeVertex_one_eq, ← SSet.yonedaEquiv_const sT1]
    apply congrArg SSet.yonedaEquiv
    rw [show SSet.const sT1 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₁ from (SSet.const_comp _ _).symm]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [eT, Category.assoc, lift_fst, lift_snd,
        SSet.ι₁_fst, SSet.ι₁_snd, Category.comp_id, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  exact ⟨heT0, heT1⟩

private theorem constantTransport {X E : SSet.{u+1}} {p : E ⟶ X}
    (hp : IsCartesianFibration p) (T : X _⦋0⦌) (k : Δ[1] ⟶ X) (hk : k = SSet.const T) :
    (IntervalCorrespondence.ofEdge p k).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback p q) (by rw [hk]; rfl))) := by
  subst k
  exact isAssociatedRight_const_edge hp T

/-- Transport along the vertical edge over T. The base edge is constant,
and the source projection of the resulting mixed map is given by f*. -/
private theorem mixed {X Y : SSet.{u+1}} (T : X _⦋0⦌) (ht : IsFinal X T) (f : GeometricMorphism.{u,u+1} Y X) :
    let p₀ := pullback.snd (targetEval Y) f.inverseImage
    let Φ := relSlicePhi f
    let qRel := relCorrProj p₀ Φ
    let eT := lift (SSet.const T) (𝟙 (Δ[1] : SSet.{u+1}))
    let sT0 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    let sT1 : (X ⊗ (Δ[1] : SSet.{u+1})) _⦋0⦌ := (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋0⦌) T
    let hsT1 : SSet.const sT1 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₁ := (SSet.const_comp T SSet.ι₁).symm
    ∃ (h0 : edgeVertex eT 0 = sT0) (h1 : edgeVertex eT 1 = sT1)
      (g : pullback qRel (edgeEndpointPoint eT 1) ⟶ pullback qRel (edgeEndpointPoint eT 0)),
      (IntervalCorrespondence.ofEdge qRel eT).IsAssociatedRight g ∧
      ∃ z : pullback qRel (SSet.const sT0 : Δ[0] ⟶ _) ⟶ Y, categoricalEquivalences z ∧
        eqToHom (congrArg (fun q ↦ pullback qRel q) (congrArg SSet.const h1.symm)) ≫ g ≫
        eqToHom (congrArg (fun q ↦ pullback qRel q) (congrArg SSet.const h0)) ≫ z =
        eqToHom (congrArg (fun q ↦ pullback qRel q) hsT1) ≫
        (relCorrVertexFiberOneIso p₀ Φ (relSlicePhi_snd f) (SSet.const T)).hom ≫
          fiberSourceProj T ≫ f.inverseImage := by
  intro p₀ Φ qRel eT sT0 sT1 hsT1
  have hΦ : Φ ≫ p₀ = targetEval X := relSlicePhi_snd f
  have hY := f.sourceTopos
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Y) f.inverseImage)
      (isCartesianFibration_targetEval hY)
  obtain ⟨heT0, heT1⟩ := verticalFaces T
  have heTSnd : eT ≫ snd X Δ[1] = 𝟙 Δ[1] := lift_snd _ _
  have heTFst : eT ≫ fst X Δ[1] = SSet.const T := lift_fst _ _
  have hg₀ := constantTransport hp₀ T _ heTFst
  have hgMix := relCorrProj_associatedRight_mixed Φ hΦ hp₀ eT heTSnd hg₀
  refine ⟨heT0, heT1, _, hgMix, ?_⟩
  have hsT0 : SSet.const sT0 = (SSet.const T : Δ[0] ⟶ X) ≫ SSet.ι₀ := (SSet.const_comp T SSet.ι₀).symm
  let φ0_sT0 : pullback qRel (SSet.const sT0) ≅
      fixedTargetArrowFiber (SSet.const (f.inverseImage.app (op ⦋0⦌) T)) :=
    eqToIso (congrArg (fun q ↦ pullback qRel q) hsT0) ≪≫ relCorrVertexFiberZeroIso p₀ Φ (SSet.const T) ≪≫
      (pullbackCompIso (targetEval Y) f.inverseImage (SSet.const T)).symm ≪≫
      eqToIso (congrArg (fun q ↦ fixedTargetArrowFiber q) (SSet.const_comp T f.inverseImage))
  refine ⟨φ0_sT0.hom ≫ fiberSourceProj _, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences_fiberSourceProj_of_isFinal hY
      (f.leftExact.isFinal_image ht)), ?_⟩
  let eS := eT ≫ fst X (Δ[1] : SSet.{u + 1})
  have heS1 : edgeEndpointPoint eS 1 = SSet.const T := by
    dsimp only [eS]; rw [heTFst, edgeEndpointPoint_one, SSet.comp_const]
  have heS0 : edgeEndpointPoint eS 0 = SSet.const T := by
    dsimp only [eS]; rw [heTFst, edgeEndpointPoint_zero, SSet.comp_const]
  have h1eq := (congrArg SSet.const heT1).trans (hsT1.trans (congrArg (· ≫ SSet.ι₁) heS1.symm))
  have h0eq := (congrArg SSet.const heT0).trans (hsT0.trans (congrArg (· ≫ SSet.ι₀) heS0.symm))
  have hm := mixedEq T f _ _ heS1 heS0 _ _ h1eq h0eq (congrArg SSet.const heT1) (congrArg SSet.const heT0)
  rw [Category.assoc, Category.assoc] at hm
  exact hm

private theorem restrictAtT {X Y : SSet.{u+1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (wRel : ClassifierWitness (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f))
        ((flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h)) :
    let C := etaleSliceFamily.{u} ⟨X,hX⟩
    let χRel := (flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h
    let i := (SSet.ι₁ : X ⟶ X ⊗ Δ[1])
    let s := i.app (op ⦋0⦌) T
    let hs : SSet.const s = (SSet.const T : Δ[0] ⟶ X) ≫ i := (SSet.const_comp T i).symm
    ∃ (hx : (C.app (op ⦋0⦌) (EtaleRepresentabilityTransport.etaleSliceVertex T)).val =
        (χRel.app (op ⦋0⦌) (EtaleRepresentabilityTransport.etaleSliceVertex s)).val)
      (w : ClassifierWitness (targetEval X) C),
      fibEquiv wRel s ≫ (eqToIso (congrArg (fun q ↦ pullback
        (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)) q) hs) ≪≫
          relCorrVertexFiberOneIso _ _ (relSlicePhi_snd f) (SSet.const T)).hom =
        eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hx.symm) ≫ fibEquiv w T := by
  intro C χRel i s hs
  let p₀ := pullback.snd (targetEval Y) f.inverseImage
  let Φ := relSlicePhi f
  have hΦ : Φ ≫ p₀ = targetEval X := relSlicePhi_snd f
  let qRel := relCorrProj p₀ Φ
  have hχ : opFunctor.map (L.{u}.map i) ≫ χRel = C := by
    dsimp only [χRel, i]
    rw [← Category.assoc, (Iso.comp_inv_eq _).2 (ι₀_comp_flipTensorOpIso_hom X).symm]
    exact (etaleSliceComparison f).h₀
  have hx := congrArg (fun k ↦ (k.app (op ⦋0⦌) (EtaleRepresentabilityTransport.etaleSliceVertex T)).val) hχ.symm
  let j := relCorrPullbackOneIso p₀ Φ hΦ
  let φ := eqToIso (congrArg (fun q ↦ pullback qRel q) hs) ≪≫
    relCorrVertexFiberOneIso p₀ Φ hΦ (SSet.const T)
  have hφ : φ.hom ≫ pullback.fst (targetEval X) (SSet.const T) ≫ j.inv ≫ pullback.fst qRel i =
      pullback.fst qRel (SSet.const s) := by
    dsimp only [φ, relCorrVertexFiberOneIso, j, i]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
      ← Category.assoc (pullbackIsoOfIsoOver _ _ _).hom, pullbackIsoOfIsoOver_hom_fst,
      Category.assoc, Iso.hom_inv_id_assoc, pullbackCompIso_hom_fst_fst]
    exact eqToIso_pullback_hom_fst qRel hs
  have : Mono i := @IsSplitMono.mono _ _ _ _ _ ⟨⟨fst X (Δ[1] : SSet.{u+1}), SSet.ι₁_fst X⟩⟩
  obtain ⟨w, hw⟩ := restrictFiber wRel (isCartesianFibration_targetEval hX) i j
    (relCorrPullbackOneIso_hom_p₁ p₀ Φ hΦ) hχ T s rfl φ hφ
    (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hx.symm)
  exact ⟨hx, w, hw⟩

private theorem transportAtT {X Y : SSet.{u+1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌) (ht : IsFinal X T)
    (wX : ClassifierWitness (targetEval X) (etaleSliceFamily.{u} ⟨X, hX⟩))
    (f : GeometricMorphism.{u, u + 1} Y X)
    : ∃ F : (catInfinity.vertexEquiv (MarkDirect.slice f.sourceTopos
        (f.inverseImage.app (op ⦋0⦌) T)).val).1 ⟶ Y,
      categoricalEquivalences F ∧
      AreHomotopic (catInfinity.edgeFunctor ((MarkDirect.sliceEdge T f).map LTop.{u}.ι) ≫ F)
        (fibEquiv wX T ≫ fiberSourceProj T ≫ f.inverseImage) := by
  let C := etaleSliceFamily.{u} ⟨X, hX⟩
  have := hX.quasicategory_ambient
  have hY := f.sourceTopos
  have := hY.quasicategory_ambient
  let p₀ := pullback.snd (targetEval Y) f.inverseImage
  let Φ := relSlicePhi f
  have hΦ : Φ ≫ p₀ = targetEval X := relSlicePhi_snd f
  let qRel := relCorrProj p₀ Φ
  let χRel : (L.{u}.obj (X ⊗ (Δ[1] : SSet.{u + 1}))).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h
  have hqRel : IsCartesianFibration qRel :=
    isCartesianFibration_relSliceCorr f
  obtain ⟨wRel⟩ := exists_classifierWitness hqRel (classifies_etaleSliceComparison f)
  let i := (SSet.ι₁ : X ⟶ X ⊗ Δ[1])
  let i₀ := (SSet.ι₀ : X ⟶ X ⊗ Δ[1])
  let s := i.app (op ⦋0⦌) T
  let t := i₀.app (op ⦋0⦌) T
  have hχ₀ : opFunctor.map (L.{u}.map i₀) ≫ χRel =
      opFunctor.map (L.{u}.map f.inverseImage) ≫ LTopUniversalSheafMorphisms.etaleSliceFunctor hY := by
    dsimp only [χRel, i₀]
    rw [← Category.assoc, (Iso.comp_inv_eq _).2 (ι₁_comp_flipTensorOpIso_hom X).symm]
    exact (etaleSliceComparison f).h₁
  let a := (MarkDirect.sliceEdge T f).map LTop.{u}.ι
  obtain ⟨hx, w, hw⟩ := restrictAtT hX T f wRel
  have hy := congrArg (fun k ↦ (k.app (op ⦋0⦌) (EtaleRepresentabilityTransport.etaleSliceVertex T)).val) hχ₀.symm
  obtain ⟨h0, h1, g, hg, z, hz, hgz⟩ := mixed T ht f
  let eT := lift (SSet.const T) (𝟙 (Δ[1] : SSet.{u+1}))
  have hn := alongEdge wRel eT h0 h1 hg a (by
    rw [← Category.assoc, verticalEdge T f, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl) hx hy
  let F := eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hy) ≫ fibEquiv wRel t ≫ z
  refine ⟨F, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fibEquiv wRel t) hz), ?_⟩
  have hc := (hn.comp_right z).comp_left (eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hx))
  rw [catInfinity.edgeFunctor_ofEq] at hc
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  rw [hgz] at hc
  have hw' := congrArg (fun k ↦ k ≫ fiberSourceProj T ≫ f.inverseImage) hw
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc] at hw'
  erw [hw'] at hc
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  exact hc.trans (by simpa only [Category.assoc] using! (rigidAt hX T wX w).symm.comp_right f.inverseImage)

/-- Property 2 (geometric leg) for the same `iX` and witness `wX`. -/
private theorem geometricLeg_of_witness {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌) (ht : IsFinal X T)
    (wX : ClassifierWitness (targetEval X) (etaleSliceFamily.{u} ⟨X, hX⟩))
    (iX : mk₀ (lTopVertex (LTopStrict.of hX)) ≅
      mk₀ ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex T)))
    (eX : Edge (lTopVertex (LTopStrict.of hX))
      ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex T)))
    (heX : homMk eX = iX.hom)
    (heX_pT : AreHomotopic
      (lTopBaseIso hX ≫ catInfinity.edgeFunctor (eX.map LTop.{u}.ι) ≫
        fibEquiv wX T ≫ fiberSourceProj T) (𝟙 X))
    (f : GeometricMorphism.{u, u + 1} Y X)
    (e : Edge (lTopVertex (LTopStrict.of f.targetTopos))
      (lTopVertex (LTopStrict.of f.sourceTopos)))
    (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge) :
    ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅
        mk₀ (lTopVertex (LTopStrict.of f.sourceTopos)),
      iX.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e := by
  let C := etaleSliceFamily.{u} ⟨X, hX⟩
  have := hX.quasicategory_ambient
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let pT : (chiObj C T).1 ⟶ X := fibEquiv wX T ≫ fiberSourceProj T
  have hY := f.sourceTopos
  have := hY.quasicategory_ambient
  obtain ⟨eYfun, heYfun, hChain1⟩ := transportAtT hX T ht wX f
  obtain ⟨eY, heYIso, heYFunEq⟩ := exists_lTopIso_of_categoricalEquivalences
    (x := MarkDirect.slice hY (f.inverseImage.app (op ⦋0⦌) T))
    (y := lTopVertex (LTopStrict.of hY))
    (eYfun ≫ lTopBaseIso hY)
    (categoricalEquivalences.comp_mem _ _ heYfun (categoricalEquivalences.of_isIso _))
  refine ⟨asIso (homMk eY), ?_⟩
  rw [← heX]
  change homMk eX ≫ homMk (MarkDirect.sliceEdge T f) ≫ homMk eY = homMk e
  apply lTop_triple_eq_of_areHomotopic
  have he_eq : e = leg f := Edge.ext ((SSet.yonedaEquiv.symm_apply_eq.mp he).trans (leg_simplex f).symm)
  have hRHS : catInfinity.edgeFunctor ((leg f).map LTop.{u}.ι) =
      eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))) ≫
        f.inverseImage ≫ lTopBaseIso hY :=
    edgeFunctorLTop (.of_geometricMorphism f)
  rw [he_eq, heYFunEq, hRHS]
  have hChain2 : AreHomotopic
      (catInfinity.edgeFunctor (eX.map LTop.{u}.ι) ≫
        catInfinity.edgeFunctor ((MarkDirect.sliceEdge T f).map LTop.{u}.ι) ≫ eYfun)
      (eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))) ≫
        f.inverseImage) := by
    have ha := hChain1.comp_left (catInfinity.edgeFunctor (eX.map LTop.{u}.ι))
    have hb := (heX_pT.comp_right f.inverseImage).comp_left
      (eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))))
    simp only [lTopBaseIso, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hb
    exact ha.trans hb
  simpa only [Category.assoc] using hChain2.comp_right (lTopBaseIso hY)

/-- Construct the canonical fixed-terminal source identification `iX` directly from a chosen
classification witness `wX` of `etaleSliceFunctor hX`, and prove both properties:
1. The exact `FixedCone.exists_fixedSliceCone` slice-projection property for every `U : X _⦋0⦌`.
2. The geometric leg equation `iX.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e`
   in `ho LTop` for every geometric morphism `f : Y ⟶ X` and its actual `f.lTopEdge`. -/
theorem exists_fixedSliceCone_with_geometricLeg_at {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌) (ht : IsFinal X T) :
    let C := etaleSliceFamily.{u} ⟨X, hX⟩
    ∃ iX : mk₀ (lTopVertex (LTopStrict.of hX)) ≅
        mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex T)),
      (∀ U : X _⦋0⦌,
        ∃ (j : mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex U)) ≅
            mk₀ (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos)))
          (p : Edge (lTopVertex (LTopStrict.of hX))
            (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos))),
          p.edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge ∧
          ∀ a : (sliceBase X).op.Edge (sliceBaseOpVertex T) (sliceBaseOpVertex U),
            iX.hom ≫ (mapHomotopyCategory C).map (homMk a) ≫ j.hom = homMk p) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
          (e : Edge (lTopVertex (LTopStrict.of f.targetTopos))
            (lTopVertex (LTopStrict.of f.sourceTopos))),
        SSet.yonedaEquiv.symm e.edge = f.lTopEdge →
        ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅
            mk₀ (lTopVertex (LTopStrict.of f.sourceTopos)),
          iX.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e) := by
  intro C
  have := hX.quasicategory_ambient
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  obtain ⟨wX⟩ := exists_classifierWitness (isCartesianFibration_targetEval hX)
    (classifies_etaleSliceFunctor hX)
  let pT : (chiObj C T).1 ⟶ X := fibEquiv wX T ≫ fiberSourceProj T
  have hpT : categoricalEquivalences pT :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fibEquiv wX T)
      (categoricalEquivalences_fiberSourceProj_of_isFinal hX ht)
  obtain ⟨eXinv, heXinvIso, heXinvFun⟩ := exists_lTopIso_of_categoricalEquivalences
    (x := C.app (op ⦋0⦌) (sliceBaseOpVertex T)) (y := lTopVertex (LTopStrict.of hX))
    (pT ≫ lTopBaseIso hX)
    (categoricalEquivalences.comp_mem _ _ hpT (categoricalEquivalences.of_isIso _))
  let iX : mk₀ (lTopVertex (LTopStrict.of hX)) ≅ mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex T)) :=
    (asIso (homMk eXinv)).symm
  obtain ⟨eX, heX⟩ := exists_edge_of_homotopyCategory_hom iX.hom
  have heX_pT : AreHomotopic
      (lTopBaseIso hX ≫ catInfinity.edgeFunctor (eX.map LTop.{u}.ι) ≫ pT) (𝟙 X) := by
    have hComp : homMk (eX.map LTop.{u}.ι) ≫ homMk (eXinv.map LTop.{u}.ι) =
        homMk ((Edge.id (lTopVertex (LTopStrict.of hX))).map LTop.{u}.ι) := by
      rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
        ← mapHomotopyCategory_map_homMk, ← Functor.map_comp, heX, HomotopyCategory.homMk_id]
      change (mapHomotopyCategory LTop.{u}.ι).map (iX.hom ≫ iX.inv) = _
      rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hFun := (catInfinity.homMk_comp_eq_iff_areHomotopic
      (eX.map LTop.{u}.ι) (eXinv.map LTop.{u}.ι)
      ((Edge.id (lTopVertex (LTopStrict.of hX))).map LTop.{u}.ι)).1 hComp
    have hId : catInfinity.edgeFunctor ((Edge.id (lTopVertex (LTopStrict.of hX))).map LTop.{u}.ι) =
        𝟙 _ := by
      change catInfinity.edgeFunctor (Edge.id _) = 𝟙 _
      exact catInfinity.edgeFunctor_id _
    rw [heXinvFun, hId] at hFun
    have h2 := (hFun.symm.comp_left (lTopBaseIso hX)).comp_right
      (eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hX))))
    erw [Category.comp_id (lTopBaseIso hX)] at h2
    simpa only [lTopBaseIso, Category.assoc, Category.comp_id, eqToHom_trans_assoc, Category.id_comp, eqToHom_trans,
      eqToHom_refl, Category.comp_id] using h2
  exact ⟨iX, fixedSliceCone_of_witness hX T ht wX iX eX heX heX_pT,
    fun f e he ↦ geometricLeg_of_witness hX T ht wX iX eX heX heX_pT f e he⟩

private theorem reindexEdge {a b c d : (LTop.{u} : SSet.{u+2}) _⦋0⦌}
    (sx : a = b) (hv : c = d) (e : Edge b d) :
    homMk e = (eqToIso (congrArg mk₀ sx)).inv ≫ homMk (e.ofEq sx.symm hv.symm) ≫
      (eqToIso (congrArg mk₀ hv)).hom := by
  subst b d
  simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

/-- Consumer-indexed form matching `OuterPrecise.lean`, `Global.lean`, and `MarkDirect.lean`
with `lTopVertexOf hX` and any target vertex `v : LTop _⦋0⦌`. -/
theorem exists_fixedSliceCone_with_geometricLeg_atVertex {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (T : X _⦋0⦌) (ht : IsFinal X T) :
    let C := etaleSliceFamily.{u} ⟨X, hX⟩
    ∃ iX : mk₀ (lTopVertexOf hX) ≅ mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex T)),
      (∀ U : X _⦋0⦌,
        ∃ (j : mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex U)) ≅
            mk₀ (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos)))
          (p : Edge (lTopVertex (LTopStrict.of hX))
            (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos))),
          p.edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge ∧
          ∀ a : (sliceBase X).op.Edge (sliceBaseOpVertex T) (sliceBaseOpVertex U),
            (eqToIso (congrArg mk₀ (lTopVertex_eq_lTopVertexOf hX))).hom ≫
              iX.hom ≫ (mapHomotopyCategory C).map (homMk a) ≫ j.hom = homMk p) ∧
      (∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
          (f : GeometricMorphism.{u, u + 1} (catInfinity.vertexEquiv v.val).1 X)
          (e : Edge (lTopVertexOf hX) v),
        SSet.yonedaEquiv.symm e.edge = f.lTopEdge →
        ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
          iX.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e) := by
  intro C
  obtain ⟨iX₀, hCone, hLeg⟩ := exists_fixedSliceCone_with_geometricLeg_at hX T ht
  let sx := lTopVertex_eq_lTopVertexOf hX
  let iX : mk₀ (lTopVertexOf hX) ≅ mk₀ (C.app (op ⦋0⦌) (sliceBaseOpVertex T)) :=
    (eqToIso (congrArg mk₀ sx)).symm ≪≫ iX₀
  refine ⟨iX, ?_, ?_⟩
  · intro U
    obtain ⟨j, p, hp, hleg⟩ := hCone U
    refine ⟨j, p, hp, fun a ↦ ?_⟩
    dsimp only [iX]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, eqToIso.hom, eqToIso.inv,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hleg a
  · intro v f e he
    have hv : lTopVertex (LTopStrict.of f.sourceTopos) = v := by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.injective
      exact vertexEquiv_lTopVertex (LTopStrict.of f.sourceTopos)
    let e₀ : Edge (lTopVertex (LTopStrict.of f.targetTopos))
        (lTopVertex (LTopStrict.of f.sourceTopos)) :=
      e.ofEq sx.symm hv.symm
    obtain ⟨iY₀, hiY₀⟩ := hLeg f e₀ he
    refine ⟨iY₀ ≪≫ eqToIso (congrArg mk₀ hv), ?_⟩
    have he₀ := reindexEdge sx hv e
    rw [he₀, ← hiY₀]
    dsimp only [iX]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]


open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport

/-- Apply the fixed identification to the correction in JointCone, then use the
geometric leg for the very point chosen in IdentityComparison. The remaining
LeftInput must use this same target identification. -/
private theorem jointAtFixedPoint {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X) (T : X _⦋0⦌) (ht : IsFinal X T)
    {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}
    (g : Edge (rep hX) (edgeTgt α)) (hg : IsIso (homMk g)) :
    ∃ i : mk₀ (lTopVertexOf hX) ≅ mk₀ (MarkDirect.slice hX T), ∃ b,
      GlobalAdjustment hX ht b ∧ JointCone.IdentityMark hX T ht i b ∧
      ∀ (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌), ∀ y,
        let point := fixedTargetPoint (α := α) hX T g hg v y
        let f := point.choose
        let e := point.choose_spec.choose
        ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
          i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e := by
  obtain ⟨i, legs, geo⟩ := exists_fixedSliceCone_with_geometricLeg_atVertex hX T ht
  let j := eqToIso (congrArg mk₀ (lTopVertex_eq_lTopVertexOf hX)) ≪≫ i
  obtain ⟨b, adj, mark⟩ := JointCone.chosenIdentityMark hX T ht j (by
    intro U
    obtain ⟨k, p, hp, h⟩ := legs U
    refine ⟨k, p, hp, fun a ↦ ?_⟩
    rw [Iso.trans_hom, Category.assoc]
    exact h a)
  refine ⟨i, b, adj, ?_, ?_⟩
  · have hi : eqToIso (congrArg mk₀ (lTopVertex_eq_lTopVertexOf hX).symm) ≪≫ j = i := by
      apply Iso.ext
      simp only [j, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rwa [hi] at mark
  · intro v y point f e
    exact geo v f e point.choose_spec.choose_spec.1


end MainTheorem

end
end HigherToposTheory.GeometricLeg

end
