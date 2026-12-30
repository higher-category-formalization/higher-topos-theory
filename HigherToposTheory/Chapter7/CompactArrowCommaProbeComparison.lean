module

public import HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
public import HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
import all HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import all HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.PointedMappingFibration
import all HigherToposTheory.Chapter6.RelativePairCone
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjointFunctorCategories.ParametricOuterTriangle
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate

/-!
# Native product comparison at a compact comma probe

The actual Cartesian endpoint square supplies the source of the native
relative Hom test, with its endpoint projection and probe projection.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver sliceOne)
open HigherToposTheory.RelativeHomotopyBoundary (typedSlicePullback)
open HigherToposTheory.ElementaryToposCartesianClosed (IsProductWithFunctor)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

private theorem exists_arrowProbeNativeTestIso
    {C X : SSet.{v + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{v, v + 1} X)
    {V : (Δ[1] : SSet.{v + 1}) ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj X}
    (hV : HigherToposTheory.IsCartesianEdge (arrowEndpoint X 1) V)
    (α : (Δ[1] : SSet.{v + 1}) ⟶ X) (hα : V ≫ arrowEndpoint X 1 = α)
    {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hG : (slicePullbackCorrespondence α).IsAssociatedRight G)
    (g : C ⟶ sliceOver (edgeVertex α 1)) (w : C _⦋0⦌)
    (b : mk (overcategoryVertex (edgeOfMap α)) ≅ mk (g.app (op ⦋0⦌) w)) :
    let f := edgeOfMap α
    let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
    let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
    let hFaces := arrowSquare_target_faces f (hα.trans (Equiv.symm_apply_apply _ _).symm)
    let x := arrowVertexInSliceOfEq w₀ hFaces.1
    let a := arrowVertexInSliceOfEq w₁ hFaces.2
    ∀ {P : sliceOver (edgeVertex α 1) ⟶ sliceOver (edgeVertex α 1)}
      {test : C ⟶ sliceOver (edgeVertex α 1)},
      IsProductWithFunctor a P → AreHomotopic test (g ≫ P) →
      ∃ F : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
          simplicialOvercategory (edgeEndpointPoint α 1),
        IsQuasicategoryLeftAdjoint F G ∧
        ∃ (l : Edge (F.app (op ⦋0⦌) x) a)
          (r : Edge (F.app (op ⦋0⦌) x) (overcategoryVertex f))
          (l' : mk (test.app (op ⦋0⦌) w) ⟶ mk a)
          (r' : mk (test.app (op ⦋0⦌) w) ⟶ mk (g.app (op ⦋0⦌) w))
          (i : mk (F.app (op ⦋0⦌) x) ≅ mk (test.app (op ⦋0⦌) w)),
          (l.map (sliceProj (edgeVertex α 1))).edge =
            SSet.yonedaEquiv (V ≫ arrowEndpoint X 0) ∧
          (r.map (sliceProj (edgeVertex α 1))).edge = (arrowVertexEdge w₀).edge ∧
          i.hom ≫ l' = homMk l ∧ i.hom ≫ r' = homMk r ≫ b.hom := by
  intro f w₀ w₁ hFaces x a P test hP htest
  let : (sliceOver (edgeVertex α 1)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨F, hF, l, r, hl, hr, ⟨hProd⟩⟩ := exists_arrowProbePostcomposeProduct hX hV α hα hG
  obtain ⟨l', r', i, _, hl', hr'⟩ := exists_nativeTestIso_of_product
    (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 1)) g a hP htest w
    (homMk l) (homMk r) hProd b
  exact ⟨F, hF, l, r, l', r', i, hl, hr, hl', hr'⟩

private theorem overcategoryVertex_transport_of_edge
    {Y : SSet.{v}} {x T T' : Y _⦋0⦌} (f : Edge x T) (h : T = T') :
    (eqToHom (congrArg (@sliceOver Y) h.symm)).app (op ⦋0⦌)
        (overcategoryVertex (f.ofEq rfl h)) = overcategoryVertex f := by
  subst T'
  rfl

/-- Compare postcomposition of the actual transported compact endpoint
with the chosen native test. The probe factor comes from the actual
target counit square. Both product projections are recorded in the
target homotopy category. -/
theorem exists_actualCompactProbeNativeTestIso
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    {B : SSet.{v + 1}} (p : B ⟶ Y) (j : B ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hj : j ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = p)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ B)
    (he : HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ j))
    (hσ : HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1)
      ((e ≫ p) ≫ σ ≫ arrowPointCommaEval F)) :
    let probe := e ≫ p
    let α := probe ≫ r ≫ sliceProj F
    let V := e ≫ j ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    let R := probe ≫ σ ≫ arrowPointCommaEval F
    let a := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ R)
    let T := (arrowEndpoint Y 0).app (op ⦋0⦌) a
    let W := (arrowEndpoint Y 1).app (op ⦋0⦌) a
    let f := arrowVertexEdge a
    ∃ (hT : edgeVertex α 1 = T) (hW : edgeVertex probe 1 = W)
      (hα : V ≫ arrowEndpoint Y 1 = α),
      let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
      let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
      let k := edgeOfMap α
      let hFaces := arrowSquare_target_faces k (hα.trans (Equiv.symm_apply_apply _ _).symm)
      let x := arrowVertexInSliceOfEq w₀ hFaces.1
      let a₁ := arrowVertexInSliceOfEq w₁ hFaces.2
      let w := overcategoryVertex ((edgeOfMap probe).ofEq rfl hW)
      ∀ {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)},
        (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g →
        let g₁ : sliceOver W ⟶ sliceOver (edgeVertex α 1) :=
          typedSlicePullback f g ≫ eqToHom (congrArg (@sliceOver Y) hT.symm)
        ∀ {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
          simplicialOvercategory (edgeEndpointPoint α 0)},
          (slicePullbackCorrespondence α).IsAssociatedRight G →
          ∀ {P : sliceOver (edgeVertex α 1) ⟶ sliceOver (edgeVertex α 1)}
            {test : sliceOver W ⟶ sliceOver (edgeVertex α 1)},
            IsProductWithFunctor a₁ P → AreHomotopic test (g₁ ≫ P) →
            ∃ L : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
                simplicialOvercategory (edgeEndpointPoint α 1),
              IsQuasicategoryLeftAdjoint L G ∧
              ∃ (b : mk (overcategoryVertex k) ≅ mk (g₁.app (op ⦋0⦌) w))
                (l : Edge (L.app (op ⦋0⦌) x) a₁)
                (r' : Edge (L.app (op ⦋0⦌) x) (overcategoryVertex k))
                (l' : mk (test.app (op ⦋0⦌) w) ⟶ mk a₁)
                (r'' : mk (test.app (op ⦋0⦌) w) ⟶ mk (g₁.app (op ⦋0⦌) w))
                (i : mk (L.app (op ⦋0⦌) x) ≅ mk (test.app (op ⦋0⦌) w)),
                (l.map (sliceProj (edgeVertex α 1))).edge =
                  SSet.yonedaEquiv (V ≫ arrowEndpoint Y 0) ∧
                (r'.map (sliceProj (edgeVertex α 1))).edge = (arrowVertexEdge w₀).edge ∧
                i.hom ≫ l' = homMk l ∧ i.hom ≫ r'' = homMk r' ≫ b.hom := by
  intro probe α V R a T W f
  obtain ⟨hT, hW, hBase⟩ := targetCounitChart_probeFactor hY F r σ hs hb (e ≫ p) hσ
  obtain ⟨hα, hCart⟩ := compactEndpointChart_probeArrow hY F r p j hj e he
  refine ⟨hT, hW, hα, ?_⟩
  intro w₀ w₁ k hFaces x a₁ w g hg g₁ G hG P test hP htest
  obtain ⟨b⟩ := hBase hg
  let S : sliceOver T ⟶ sliceOver (edgeVertex α 1) := eqToHom (congrArg (@sliceOver Y) hT.symm)
  let b₀ := (mapHomotopyCategory S).mapIso b
  have hb₀ : (mapHomotopyCategory S).obj (mk (overcategoryVertex ((edgeOfMap α).ofEq rfl hT))) =
      mk (overcategoryVertex k) := congrArg mk (overcategoryVertex_transport_of_edge k hT)
  let b₁ : mk (overcategoryVertex k) ≅ mk (g₁.app (op ⦋0⦌) w) := eqToIso hb₀.symm ≪≫ b₀
  obtain ⟨L, hL, l, r', l', r'', i, hl, hr, hi₁, hi₂⟩ :=
    exists_arrowProbeNativeTestIso hY hCart α hα hG g₁ w b₁ hP htest
  exact ⟨L, hL, b₁, l, r', l', r'', i, hl, hr, hi₁, hi₂⟩

private theorem overcategoryToFixedTargetArrowFiber_readback_vertex
    {Y : SSet.{v + 1}} (T : Y _⦋0⦌)
    (v₀ : (fixedTargetArrowFiber (SSet.const (X := Δ[0]) T)) _⦋0⦌)
    (h : (pullback.fst (arrowEndpoint Y 1) (SSet.const (X := Δ[0]) T) ≫
      arrowEndpoint Y 1).app (op ⦋0⦌) v₀ = T) :
    (overcategoryToFixedTargetArrowFiber (SSet.const T)).app (op ⦋0⦌)
      (arrowVertexInSliceOfEq ((pullback.fst (arrowEndpoint Y 1) (SSet.const T)).app (op ⦋0⦌) v₀) h) = v₀ := by
  let w := (pullback.fst (arrowEndpoint Y 1) (SSet.const T)).app (op ⦋0⦌) v₀
  let e := (arrowVertexEdge w).ofEq rfl h
  have he : SSet.yonedaEquiv.symm e.edge = arrowVertexEquiv Y w := by
    change SSet.yonedaEquiv.symm (arrowVertexEdge w).edge = _
    rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (pullback.fst (arrowEndpoint Y 1) (SSet.const T)).app (op ⦋0⦌)
        ((overcategoryToFixedTargetArrowFiber (SSet.const T)).app (op ⦋0⦌) (overcategoryVertex e)) = w
    rw [overcategoryToFixedTargetArrowFiber_app_overcategoryVertex, he, Equiv.symm_apply_apply]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_fixedTargetChartWithNativeEndpoints
    {Y E : SSet.{v + 1}} [Y.Quasicategory] [E.Quasicategory]
    (hY : IsInfinityTopos.{v, v + 1} Y) (T : Y _⦋0⦌)
    (f : E ⟶ fixedTargetArrowFiber (SSet.const (X := Δ[0]) T)) (hf : SimplicialMap.IsFullyFaithful f) :
    ∃ j : E ⟶ sliceOver T, SimplicialMap.IsFullyFaithful j ∧
      ∀ (x : E _⦋0⦌)
        (h : (f ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const (X := Δ[0]) T) ≫
          arrowEndpoint Y 1).app (op ⦋0⦌) x = T),
        Nonempty (mk (j.app (op ⦋0⦌) x) ≅
          mk (arrowVertexInSliceOfEq ((f ≫ pullback.fst (arrowEndpoint Y 1)
            (SSet.const (X := Δ[0]) T)).app (op ⦋0⦌) x) h)) := by
  let b : (Δ[0] : SSet.{v + 1}) ⟶ Y := SSet.const T
  let k := overcategoryToFixedTargetArrowFiber b
  let : (fixedTargetArrowFiber b).Quasicategory :=
    (EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY T).quasicategory_ambient
  let : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
  have hk := categoricalEquivalences_overcategoryToFixedTargetArrowFiber b
  obtain ⟨r, hr, _, h₂⟩ := exists_homotopyInverse' hk
  have hrff : SimplicialMap.IsFullyFaithful r :=
    ((SimplicialMap.isGeometricEquivalence_iff r).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r).2 hr)).1
  let j := f ≫ r
  have hJ : AreHomotopic (j ≫ k) f := by
    have h₂' : AreHomotopic (r ≫ k) (𝟙 (fixedTargetArrowFiber b)) := h₂
    have h := h₂'.comp_left f
    rw [Category.comp_id] at h
    change AreHomotopic ((f ≫ r) ≫ k) f
    rw [Category.assoc]
    exact h
  refine ⟨j, AccessibleLocalization.isFullyFaithful_comp hf hrff, ?_⟩
  intro x h
  let v₀ := f.app (op ⦋0⦌) x
  let w := (pullback.fst (arrowEndpoint Y 1) b).app (op ⦋0⦌) v₀
  obtain ⟨e⟩ := hJ.nonempty_iso_app x
  have hw := overcategoryToFixedTargetArrowFiber_readback_vertex T v₀ h
  have hfK : SimplicialMap.IsFullyFaithful k :=
    ((SimplicialMap.isGeometricEquivalence_iff k).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences k).2 hk)).1
  obtain ⟨J⟩ := hfK.ordinary
  exact ⟨J.preimageIso (e ≪≫ eqToIso (congrArg mk hw.symm))⟩

/-- Read the native join-slice endpoints of the actual compact chart at
a probe. The chart into the strict arrow fibre retains the literal arrow
and the join-slice chart gives those same endpoints up to isomorphism. -/
theorem exists_compactProbeChartWithNativeEndpoints
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F U : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hFull : SimplicialMap.IsFullyFaithful (baseChangeMap hJ (SSet.const (X := Δ[0]) U))) :
    let T := (r ≫ sliceProj F).app (op ⦋0⦌) U
    let b := (SSet.const U : (Δ[0] : SSet.{v + 1}) ⟶ Y)
    let C := pullback (compactArrowPointCommaBase Y F) b
    ∃ (s : C ⟶ fixedTargetArrowFiber (SSet.const (X := Δ[0]) T)) (j : C ⟶ sliceOver T),
      s ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const T) =
        pullback.fst (compactArrowPointCommaBase Y F) b ≫ J ≫
          pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
            (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F) ∧
      SimplicialMap.IsFullyFaithful j ∧
      ∀ (x : C _⦋0⦌)
        (h : (s ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const (X := Δ[0]) T) ≫
          arrowEndpoint Y 1).app (op ⦋0⦌) x = T),
        Nonempty (mk (j.app (op ⦋0⦌) x) ≅
          mk (arrowVertexInSliceOfEq ((s ≫ pullback.fst (arrowEndpoint Y 1)
            (SSet.const (X := Δ[0]) T)).app (op ⦋0⦌) x) h)) := by
  intro T b C
  let Z := sliceOver F
  let L := sliceProj F
  let t := r.app (op ⦋0⦌) U
  let d := arrowEndpoint Z 1
  let b' : (Δ[0] : SSet.{v + 1}) ⟶ Z := SSet.const t
  let m := baseChangeMap hJ b
  let I := pullbackLeftPullbackSndIso d r b ≪≫ pullback.congrHom rfl (SSet.const_comp U r)
  let n := fixedTargetArrowFiberPostcomp L t
  let s := m ≫ I.hom ≫ n
  have hL := (isRightFibration_iff_rightFibrations L).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hN : categoricalEquivalences n := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_fixedTargetArrowFiberPostcomp L hL t
  have hNff : SimplicialMap.IsFullyFaithful n :=
    ((SimplicialMap.isGeometricEquivalence_iff n).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences n).2 hN)).1
  have hIff : SimplicialMap.IsFullyFaithful I.hom :=
    OrdinaryNerveAdjunction.isFullyFaithful_of_isIso I.hom
  have hS : SimplicialMap.IsFullyFaithful s :=
    AccessibleLocalization.isFullyFaithful_comp hFull
      (AccessibleLocalization.isFullyFaithful_comp hIff hNff)
  let : C.Quasicategory := quasicategory_compactCommaAt hY F U
  obtain ⟨j, hj, hRead⟩ := exists_fixedTargetChartWithNativeEndpoints hY T s hS
  refine ⟨s, j, ?_, hj, hRead⟩
  have hn : n ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const (X := Δ[0]) T) =
      pullback.fst d b' ≫ (ihom (Δ[1] : SSet.{v + 1})).map L := pullback.lift_fst _ _ _
  have hI : I.hom ≫ pullback.fst d b' = pullback.fst (pullback.snd d r) b ≫ pullback.fst d r := by
    have hK {c : (Δ[0] : SSet.{v + 1}) ⟶ Z} (h : b ≫ r = c) :
        (pullback.congrHom (f₁ := d) rfl h).hom ≫ pullback.fst d c =
          pullback.fst d (b ≫ r) := by
      subst c
      simp [pullback.congrHom]
    rw [Iso.trans_hom, Category.assoc, hK, pullbackLeftPullbackSndIso_hom_fst]
  change (m ≫ I.hom ≫ n) ≫ _ = _
  simp only [Category.assoc, hn]
  rw [← Category.assoc I.hom, hI, Category.assoc, ← Category.assoc m, baseChangeMap_fst hJ]
  rfl


/-- Evaluate the selected original endpoint section on the actual probe
edge to the identity. The two endpoint vertices and projection are fixed. -/
theorem exists_originalCompactEndpointProbe
    {Y : SSet.{v + 1}} [Y.Quasicategory] {F W U : Y _⦋0⦌}
    (s : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (u : Edge U W) :
    let p := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p).ι
    ∃ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      HigherToposTheory.IsCartesianEdge p e ∧ e ≫ p = SSet.yonedaEquiv.symm u.edge ∧
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const ((s.left ≫ i).app (op ⦋0⦌) (overcategoryVertex u)) ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const ((s.left ≫ i).app (op ⦋0⦌) (sliceOne W)) := by
  intro p i
  obtain ⟨γ, hγ⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId u)
  let c := SSet.yonedaEquiv.symm γ.edge
  let e := (c ≫ s.left) ≫ i
  have hs : s.left ≫ i ≫ p = sliceProj W := s.w
  have hc : c ≫ sliceProj W = SSet.yonedaEquiv.symm u.edge := by
    have hγ' : (sliceProj W).app (op ⦋1⦌) γ.edge = u.edge := hγ
    change SSet.yonedaEquiv.symm γ.edge ≫ sliceProj W = _
    rw [SSet.yonedaEquiv_symm_comp, hγ']
  refine ⟨e, isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (c ≫ s.left), ?_, ?_, ?_⟩
  · change ((c ≫ s.left) ≫ i) ≫ p = _
    rw [Category.assoc, Category.assoc, hs, hc]
  · change stdSimplex.δ (1 : Fin 2) ≫ ((c ≫ s.left) ≫ i) = _
    rw [Category.assoc c s.left i, ← Category.assoc, γ.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  · change stdSimplex.δ (0 : Fin 2) ≫ ((c ≫ s.left) ≫ i) = _
    rw [Category.assoc c s.left i, ← Category.assoc, γ.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]

private theorem actualPointOvercategoryIdentity_eq_sliceOne
    {Y : SSet.{v}} (W : Y _⦋0⦌) :
    actualPointOvercategoryIdentity W = (SSet.const (X := Δ[0]) (sliceOne W)) := by
  let I := simplicialOvercategoryIsoShared (SSet.const (X := (Δ[0] : SSet.{v})) W)
  apply (cancel_mono I.hom).1
  change (SSet.const (pointOvercategoryIdentity W) ≫ I.inv) ≫ I.hom = SSet.const (sliceOne W) ≫ I.hom
  rw [Category.assoc, I.inv_hom_id, Category.comp_id, SSet.const_comp]
  congr 1
  exact (RelativePairCone.shared_id W).symm

/-- Contract all probes to the identity in the actual slice and apply the
chosen compact endpoint section. The resulting family is over the original
probe prism and its edges are Cartesian. -/
theorem exists_originalCompactEndpointProbeCylinder
    {Y : SSet.{v + 1}} [Y.Quasicategory] {F W : Y _⦋0⦌}
    (s : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let p := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p).ι
    ∃ H : SSet.Homotopy (s.left ≫ i)
        (SSet.const ((s.left ≫ i).app (op ⦋0⦌) (sliceOne W))),
      H.h ≫ p = pointOvercategoryArrowPrism W ∧
      ∀ v : (sliceOver W) _⦋0⦌,
        HigherToposTheory.IsCartesianEdge p (IntervalCorrespondence.intervalEdge v ≫ H.h) := by
  intro p i
  let h := pointOvercategoryContraction W
  let e := h ≫ s.left ≫ i
  have h₀ : SSet.ι₀ ≫ e = s.left ≫ i := by
    rw [← Category.assoc, pointOvercategoryContraction_zero, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ e = SSet.const ((s.left ≫ i).app (op ⦋0⦌) (sliceOne W)) := by
    rw [← Category.assoc, pointOvercategoryContraction_one,
      actualPointOvercategoryIdentity_eq_sliceOne, SSet.comp_const, SSet.const_comp]
  refine ⟨simplicialHomotopyOfCylinder e h₀ h₁, ?_, ?_⟩
  · change (h ≫ s.left ≫ i) ≫ p = _
    have hs : s.left ≫ i ≫ p = sliceProj W := s.w
    rw [Category.assoc, Category.assoc, hs]
    exact pointOvercategoryContraction_projection W
  · intro v
    change HigherToposTheory.IsCartesianEdge p (IntervalCorrespondence.intervalEdge v ≫ h ≫ s.left ≫ i)
    rw [← Category.assoc (IntervalCorrespondence.intervalEdge v), ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _

/-- The literal compact endpoint chart takes the whole original probe
cylinder to a family of Cartesian squares over the target inverse image
of the same probe prism. -/
theorem exists_compactEndpointChart_probeCylinder
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCart : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      HigherToposTheory.IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let p := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p).ι
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    ∃ D : SSet.Homotopy (s.left ≫ i ≫ G)
        (SSet.const ((s.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W))),
      D.h ≫ arrowEndpoint Y 1 = pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F ∧
      ∀ v : (sliceOver W) _⦋0⦌,
        HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge v ≫ D.h) := by
  intro p i G
  obtain ⟨H, hH, hC⟩ := exists_originalCompactEndpointProbeCylinder s
  let d := pullback.fst (arrowEndpoint (sliceOver F) 1) r
  let q := pullback.snd (arrowEndpoint (sliceOver F) 1) r
  have hg : G ≫ arrowEndpoint Y 1 = p ≫ r ≫ sliceProj F := by
    simp only [G, Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
    change J ≫ d ≫ arrowEndpoint (sliceOver F) 1 ≫ sliceProj F = _
    rw [← Category.assoc d, show d ≫ arrowEndpoint (sliceOver F) 1 = q ≫ r from pullback.condition,
      Category.assoc, ← Category.assoc J, hJ]
  let D : SSet.Homotopy (s.left ≫ i ≫ G)
      (SSet.const ((s.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W))) :=
    simplicialHomotopyOfCylinder (H.h ≫ G)
      (by rw [← Category.assoc, H.h₀, Category.assoc])
      (by rw [← Category.assoc, H.h₁, SSet.const_comp]; rfl)
  refine ⟨D, ?_, fun v ↦ ?_⟩
  · change (H.h ≫ G) ≫ arrowEndpoint Y 1 = _
    rw [Category.assoc, hg, ← Category.assoc H.h, hH]
  · let e := IntervalCorrespondence.intervalEdge v ≫ H.h
    have hCJ := hCart e (hC v)
    have h := (compactEndpointChart_probeArrow hY F r p J hJ e hCJ).2
    change HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1)
      (IntervalCorrespondence.intervalEdge v ≫ H.h ≫ G)
    simpa only [e, G, Category.assoc] using h


section

open CartesianMonoidalCategory
open AdjointFunctorCategories (fillParametricFirstOuterTriangle)

private theorem probeFace_zero {K : SSet.{v}} :
    K ◁ stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem probeFace_one {K : SSet.{v}} :
    K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem probeTriangle_repeat_source :
    stdSimplex.δ.{v} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))

private theorem probeTriangle_repeat_target :
    stdSimplex.δ.{v} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))

private theorem probeTriangle_share_source :
    stdSimplex.δ.{v} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))

private theorem probeTriangle_composition_faces :
    stdSimplex.δ.{v} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] ∧
    stdSimplex.δ.{v} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] ∧
    stdSimplex.δ.{v} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
  · exact stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  · change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide :
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2))

/-- Transport a whole family of vertical arrows over the specified probe
cylinder. First compose with the target transport, then factor through
the coCartesian source transport. Both triangles retain their actual
edge families and their base simplices. -/
theorem exists_transportNativeProbeArrowFamily
    {K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B)
    (a t s : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (ha : a ≫ p = K ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) ≫ P)
    (ht : t ≫ p = P) (hs : s ≫ p = P)
    (hat : SSet.ι₁ ≫ a = SSet.ι₀ ≫ t)
    (has : K ◁ stdSimplex.δ (1 : Fin 2) ≫ s = K ◁ stdSimplex.δ (1 : Fin 2) ≫ a)
    (hCocart : ∀ x : K _⦋0⦌,
      HigherToposTheory.IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s)) :
    let P₀ := K ◁ stdSimplex.σ (0 : Fin 2) ≫ P
    let P₁ := K ◁ stdSimplex.σ (1 : Fin 2) ≫ P
    ∃ (U V : K ⊗ (Δ[2] : SSet.{v}) ⟶ E),
      U ≫ p = P₀ ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ U = a ∧
      K ◁ stdSimplex.δ (0 : Fin 3) ≫ U = t ∧
      V ≫ p = P₁ ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ V = s ∧
      K ◁ stdSimplex.δ (1 : Fin 3) ≫ V = K ◁ stdSimplex.δ (1 : Fin 3) ≫ U ∧
      (K ◁ stdSimplex.δ (0 : Fin 3) ≫ V) ≫ p =
        K ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) ≫ P := by
  dsimp only
  let P₀ := K ◁ stdSimplex.σ (0 : Fin 2) ≫ P
  let P₁ := K ◁ stdSimplex.σ (1 : Fin 2) ≫ P
  let pK := (ihom K).map p
  let : InnerFibration pK := (isCartesianFibration_ihom_map hp K).innerFibration
  let A := curry a
  let T := curry t
  let B₀ := curry P₀
  have hMeet : stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ T := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      probeFace_one, probeFace_zero, Category.assoc, Category.assoc, hat]
  have baseFace (i : Fin 3) (c : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
      (h : c ≫ p = K ◁ stdSimplex.δ i ≫ P₀) :
      stdSimplex.δ i ≫ B₀ = curry c ≫ pK := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, h]
  have hA : stdSimplex.δ (2 : Fin 3) ≫ B₀ = A ≫ pK :=
    baseFace _ a (by
      simpa only [P₀, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_repeat_source] using ha)
  have hT : stdSimplex.δ (0 : Fin 3) ≫ B₀ = T ≫ pK :=
    baseFace _ t (by
      dsimp only [P₀]
      rw [ht, ← Category.assoc, ← whiskerLeft_comp,
        probeTriangle_composition_faces.1, whiskerLeft_id, Category.id_comp])
  obtain ⟨D, hD₂, hD₀, hDP⟩ := exists_triangle_of_innerFibration pK hMeet B₀ hA hT
  let U := uncurry D
  have hU : U ≫ p = P₀ := by rw [← uncurry_natural_right, hDP, uncurry_curry]
  have hU₂ : K ◁ stdSimplex.δ (2 : Fin 3) ≫ U = a := by
    rw [← uncurry_natural_left, hD₂, uncurry_curry]
  have hU₀ : K ◁ stdSimplex.δ (0 : Fin 3) ≫ U = t := by
    rw [← uncurry_natural_left, hD₀, uncurry_curry]
  let b := K ◁ stdSimplex.δ (1 : Fin 3) ≫ U
  have hstart : K ◁ stdSimplex.δ (1 : Fin 2) ≫ s = K ◁ stdSimplex.δ (1 : Fin 2) ≫ b := by
    dsimp only [b]
    rw [has, ← hU₂, ← Category.assoc, ← Category.assoc, ← whiskerLeft_comp,
      ← whiskerLeft_comp, probeTriangle_share_source]
  have hsP : s ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ P₁ := by
    dsimp only [P₁]
    rw [hs, ← Category.assoc, ← whiskerLeft_comp,
      probeTriangle_composition_faces.2.1, whiskerLeft_id, Category.id_comp]
  have hbP : b ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ P₁ := by
    dsimp only [b]
    rw [Category.assoc, hU]
    simp only [P₀, P₁, ← Category.assoc, ← whiskerLeft_comp,
      probeTriangle_composition_faces.2.2]
  obtain ⟨V, hV, hV₂, hV₁⟩ := fillParametricFirstOuterTriangle hq s b P₁ hCocart hstart hsP hbP
  refine ⟨U, V, hU, hU₂, hU₀, hV, hV₂, hV₁, ?_⟩
  rw [Category.assoc, hV]
  dsimp only [P₁]
  rw [← Category.assoc, ← whiskerLeft_comp, probeTriangle_repeat_target]


private theorem probeVertex_two {K : SSet.{v}} :
    SSet.ι₁ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) =
      SSet.ι₁ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) := by
  have h : stdSimplex.δ.{v} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide :
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  have h' := congrArg (K ◁ ·) h
  simp only [whiskerLeft_comp, probeFace_one, Category.assoc] at h'
  have h'' := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) h'
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using h''

private theorem probeVertex_one {K : SSet.{v}} :
    SSet.ι₀ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) =
      SSet.ι₁ ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
  have h : stdSimplex.δ.{v} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide :
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
  have h' := congrArg (K ◁ ·) h
  simp only [whiskerLeft_comp, probeFace_zero, probeFace_one, Category.assoc] at h'
  have h'' := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) h'
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using h''

/-- Lift the probe cylinder from its prescribed source through a coCartesian
fibration, with the parameter as the first tensor factor. -/
theorem exists_probeCocartesianSourceCylinder
    {K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCocartesianFibration p)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (a : K ⟶ E) (ha : a ≫ p = SSet.ι₀ ≫ P) :
    ∃ s : K ⊗ (Δ[1] : SSet.{v}) ⟶ E, s ≫ p = P ∧ SSet.ι₀ ≫ s = a ∧
      ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s) := by
  let β := (β_ K (Δ[1] : SSet.{v})).hom
  let i := lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 K)
  have hi : SSet.ι₀ ≫ β = i := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_fst]
      simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · simp [β, i, Category.assoc]
  have h₀ : i ≫ (β_ (Δ[1] : SSet.{v}) K).hom = SSet.ι₀ := by
    rw [← hi, Category.assoc]
    exact Category.comp_id _
  obtain ⟨c, hci, hcp, hc⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder hp a
    ((β_ (Δ[1] : SSet.{v}) K).hom ≫ P) (by rw [ha, ← Category.assoc, h₀])
  refine ⟨β ≫ c, ?_, ?_, fun x ↦ ?_⟩
  · rw [Category.assoc, hcp, ← Category.assoc β]
    exact Category.id_comp _
  · rw [← Category.assoc, hi]
    exact hci
  · rw [← Category.assoc, IntervalCorrespondence.intervalEdge, lift_braiding_hom]
    exact hc x

/-- The vertical mate over the terminal base of a probe cylinder has the
terminal source and target of the specified transports. -/
theorem exists_probeVerticalMate
    {K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B)
    (a t s : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (ha : a ≫ p = fst K Δ[1] ≫ SSet.ι₀ ≫ P)
    (ht : t ≫ p = P) (hs : s ≫ p = P)
    (hat : SSet.ι₁ ≫ a = SSet.ι₀ ≫ t)
    (has : SSet.ι₀ ≫ s = SSet.ι₀ ≫ a)
    (hCocart : ∀ x : K _⦋0⦌,
      IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s)) :
    ∃ m : K ⊗ (Δ[1] : SSet.{v}) ⟶ E, m ≫ p = fst K Δ[1] ≫ SSet.ι₁ ≫ P ∧
      SSet.ι₀ ≫ m = SSet.ι₁ ≫ s ∧ SSet.ι₁ ≫ m = SSet.ι₁ ≫ t := by
  have hb : K ◁ stdSimplex.σ (0 : Fin 1) ≫ fst K Δ[0] = fst K Δ[1] := whiskerLeft_fst _ _
  have hbase₀ : K ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) =
      fst K Δ[1] ≫ SSet.ι₀ := by
    rw [whiskerLeft_comp, probeFace_zero, ← Category.assoc, hb]
  have hbase₁ : K ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) =
      fst K Δ[1] ≫ SSet.ι₁ := by
    rw [whiskerLeft_comp, probeFace_one, ← Category.assoc, hb]
  have hs₀ : K ◁ stdSimplex.δ (1 : Fin 2) ≫ s = K ◁ stdSimplex.δ (1 : Fin 2) ≫ a := by
    rw [probeFace_zero, Category.assoc, Category.assoc, has]
  obtain ⟨U, V, _, _, hU₀, _, hV₂, hV₁, hM⟩ :=
    exists_transportNativeProbeArrowFamily hp hq P a t s (by simpa only [hbase₀, Category.assoc] using ha)
      ht hs hat hs₀ hCocart
  let m := K ◁ stdSimplex.δ (0 : Fin 3) ≫ V
  refine ⟨m, ?_, ?_, ?_⟩
  · simpa only [m, hbase₁, Category.assoc] using hM
  · dsimp only [m]
    rw [← Category.assoc, probeVertex_one, Category.assoc, hV₂]
  · dsimp only [m]
    rw [← Category.assoc, probeVertex_two, Category.assoc, hV₁, ← Category.assoc,
      ← probeVertex_two, Category.assoc, hU₀]


private theorem intervalEdge_whiskerRight_probe {D K : SSet.{v}} (q : D ⟶ K) (x : D _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (q ▷ (Δ[1] : SSet.{v})) =
      IntervalCorrespondence.intervalEdge (q.app (op ⦋0⦌) x) := by
  rw [IntervalCorrespondence.intervalEdge, lift_whiskerRight, SSet.const_comp]

private theorem probeEndpoint_whiskerRight {D K : SSet.{v}} (q : D ⟶ K) :
    SSet.ι₀ ≫ (q ▷ (Δ[1] : SSet.{v})) = q ≫ SSet.ι₀ ∧
    SSet.ι₁ ≫ (q ▷ (Δ[1] : SSet.{v})) = q ≫ SSet.ι₁ := by
  constructor
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀]
    · simp [SSet.ι₀, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁]
    · simp [SSet.ι₁, SSet.comp_const]

/-- Pull the specified endpoint transports back along the projection of
an arrow family and take its vertical mate. The endpoint transports
are chosen on the base of that family. -/
theorem exists_probeVerticalMate_over
    {D K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (q : D ⟶ K)
    (a : D ⊗ (Δ[1] : SSet.{v}) ⟶ E) (t s : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (ha : a ≫ p = fst D Δ[1] ≫ q ≫ SSet.ι₀ ≫ P)
    (ht : t ≫ p = P) (hs : s ≫ p = P)
    (hat : SSet.ι₁ ≫ a = q ≫ SSet.ι₀ ≫ t)
    (has : SSet.ι₀ ≫ a = q ≫ SSet.ι₀ ≫ s)
    (hCocart : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s)) :
    ∃ m : D ⊗ (Δ[1] : SSet.{v}) ⟶ E, m ≫ p = fst D Δ[1] ≫ q ≫ SSet.ι₁ ≫ P ∧
      SSet.ι₀ ≫ m = q ≫ SSet.ι₁ ≫ s ∧ SSet.ι₁ ≫ m = q ≫ SSet.ι₁ ≫ t := by
  let Q := q ▷ (Δ[1] : SSet.{v})
  obtain ⟨hQ₀, hQ₁⟩ := probeEndpoint_whiskerRight q
  obtain ⟨m, hm, h₀, h₁⟩ := exists_probeVerticalMate hp hq (Q ≫ P) a (Q ≫ t) (Q ≫ s)
    (by rw [ha, ← Category.assoc SSet.ι₀, hQ₀, Category.assoc])
    (by rw [Category.assoc, ht]) (by rw [Category.assoc, hs])
    (by rw [hat, ← Category.assoc SSet.ι₀, hQ₀, Category.assoc])
    (by rw [← Category.assoc, hQ₀, Category.assoc, has])
    (by intro x; rw [← Category.assoc, intervalEdge_whiskerRight_probe]; exact hCocart _)
  refine ⟨m, ?_, ?_, ?_⟩
  · rwa [← Category.assoc SSet.ι₁, hQ₁, Category.assoc] at hm
  · rwa [← Category.assoc SSet.ι₁, hQ₁, Category.assoc] at h₀
  · rwa [← Category.assoc SSet.ι₁, hQ₁, Category.assoc] at h₁

/-- The coherent mate uses the specified coCartesian source cylinder and
the actual Cartesian target section. -/
theorem exists_compactProbeArrowMate_for_source
    {Y D : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCart : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      HigherToposTheory.IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (q : D ⟶ sliceOver W) :
    let C := (ihom (Δ[1] : SSet.{v + 1})).obj Y
    let p := arrowEndpoint Y 1
    let i := (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    ∀ (S : sliceOver W ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C),
      S ≫ p = P → SSet.ι₀ ≫ S = s.left ≫ i ≫ G →
      (∀ x : (sliceOver W) _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ S)) →
      ∀ (a : D ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C)
        (_ : a ≫ p = fst D Δ[1] ≫ q ≫ sliceProj W ≫ r ≫ sliceProj F)
        (_ : SSet.ι₀ ≫ a = q ≫ s.left ≫ i ≫ G)
        (_ : SSet.ι₁ ≫ a = q ≫ t.left ≫ i ≫ G),
        ∃ m : D ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C,
          m ≫ p = SSet.const ((r ≫ sliceProj F).app (op ⦋0⦌) W) ∧
          SSet.ι₀ ≫ m = q ≫ SSet.ι₁ ≫ S ∧
          SSet.ι₁ ≫ m = SSet.const ((t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) := by
  intro C p i G P S hS hS₀ hSCo
  have hp := EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hq := isCocartesianFibration_arrowEndpoint_one Y
  obtain ⟨K, hK, _⟩ := exists_compactEndpointChart_probeCylinder hY r J hJ hCart t
  intro a ha ha₀ ha₁
  have hP₀ : SSet.ι₀ ≫ P = sliceProj W ≫ r ≫ sliceProj F := by
    dsimp only [P]
    rw [← Category.assoc SSet.ι₀, pointOvercategoryArrowPrism_zero]
  obtain ⟨m, hm, hm₀, hm₁⟩ := exists_probeVerticalMate_over hp hq P q a K.h S
    (by rwa [hP₀]) hK hS (by rwa [K.h₀]) (by rwa [hS₀]) hSCo
  refine ⟨m, ?_, hm₀, ?_⟩
  · rw [hm]
    have hP₁ : SSet.ι₁ ≫ P = SSet.const ((r ≫ sliceProj F).app (op ⦋0⦌) W) := by
      dsimp only [P]
      rw [← Category.assoc SSet.ι₁, pointOvercategoryArrowPrism_one, SSet.const_comp]
    rw [hP₁, SSet.comp_const, SSet.comp_const]
  · rw [hm₁, K.h₁, SSet.comp_const]

/-- An arrow family in the literal compact chart admits a coherent vertical
mate at the fixed target. Its source comes from the coCartesian transport
of the chosen source section, while its target is the original terminal
endpoint. -/
theorem exists_compactProbeArrowMate
    {Y D : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCart : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      HigherToposTheory.IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (q : D ⟶ sliceOver W) :
    let C := (ihom (Δ[1] : SSet.{v + 1})).obj Y
    let p := arrowEndpoint Y 1
    let i := (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    ∃ S : sliceOver W ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C,
      S ≫ p = P ∧ SSet.ι₀ ≫ S = s.left ≫ i ≫ G ∧
      (∀ x : (sliceOver W) _⦋0⦌,
        IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ S)) ∧
      ∀ (a : D ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C)
        (_ : a ≫ p = fst D Δ[1] ≫ q ≫ sliceProj W ≫ r ≫ sliceProj F)
        (_ : SSet.ι₀ ≫ a = q ≫ s.left ≫ i ≫ G)
        (_ : SSet.ι₁ ≫ a = q ≫ t.left ≫ i ≫ G),
        ∃ m : D ⊗ (Δ[1] : SSet.{v + 1}) ⟶ C,
          m ≫ p = SSet.const ((r ≫ sliceProj F).app (op ⦋0⦌) W) ∧
          SSet.ι₀ ≫ m = q ≫ SSet.ι₁ ≫ S ∧
          SSet.ι₁ ≫ m = SSet.const ((t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) := by
  intro C p i G P
  have hq := isCocartesianFibration_arrowEndpoint_one Y
  obtain ⟨H, hH, _⟩ := exists_compactEndpointChart_probeCylinder hY r J hJ hCart s
  have hSource : (s.left ≫ i ≫ G) ≫ p = SSet.ι₀ ≫ P := by
    rw [← H.h₀, Category.assoc, hH]
  obtain ⟨S, hS, hS₀, hSCo⟩ := exists_probeCocartesianSourceCylinder hq P (s.left ≫ i ≫ G) hSource
  exact ⟨S, hS, hS₀, hSCo, exists_compactProbeArrowMate_for_source hY r J hJ hCart s t q S hS hS₀ hSCo⟩


private theorem probeEndpoint_braiding
    (D : SSet.{v}) (k : Fin 2) (i : D ⟶ D ⊗ (Δ[1] : SSet.{v}))
    (hi : i = if k = 0 then SSet.ι₀ else SSet.ι₁) :
    i ≫ (β_ D (Δ[1] : SSet.{v})).hom = leftCylinderEndpoint k D := by
  subst i
  fin_cases k
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, SSet.ι₀]
    · simp [leftCylinderEndpoint, SSet.ι₀]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, SSet.ι₁]
    · simp [leftCylinderEndpoint, SSet.ι₁]

/-- Evaluate the original compact relative cotensor in the ambient arrow
simplicial set, with the probe as the first tensor factor. -/
def compactProbeArrowOfDiagram
    {Y D : SSet.{v + 1}} [Y.Quasicategory] {F : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (d : D ⟶ leftFibrationCotensor (compactArrowPointCommaBase Y F) Δ[1]) :
    D ⊗ (Δ[1] : SSet.{v + 1}) ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj Y :=
  let I := (Δ[1] : SSet.{v + 1})
  let p := compactArrowPointCommaBase Y F
  let f := d ≫ pullback.fst ((ihom I).map p) (curry (snd I Y))
  let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
  (β_ D I).hom ≫ uncurry (f ≫ (ihom I).map G)

/-- The relative cotensor evaluation retains the original probe projection
and both actual endpoint maps. -/
theorem compactProbeArrowOfDiagram_coordinates
    {Y D : SSet.{v + 1}} [Y.Quasicategory]
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (q : D ⟶ sliceOver W) (d : D ⟶ leftFibrationCotensor (compactArrowPointCommaBase Y F) Δ[1]) :
    let E := compactArrowPointComma Y F
    let p := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p).ι
    let I := (Δ[1] : SSet.{v + 1})
    let f := d ≫ pullback.fst ((ihom I).map p) (curry (snd I Y))
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
    let a := compactProbeArrowOfDiagram r J d
    d ≫ leftFibrationCotensorProjection p I = q ≫ sliceProj W →
    f ≫ arrowEndpoint E 0 = q ≫ s.left ≫ i →
    f ≫ arrowEndpoint E 1 = q ≫ t.left ≫ i →
    a ≫ arrowEndpoint Y 1 = fst D I ≫ q ≫ sliceProj W ≫ r ≫ sliceProj F ∧
    SSet.ι₀ ≫ a = q ≫ s.left ≫ i ≫ G ∧ SSet.ι₁ ≫ a = q ≫ t.left ≫ i ≫ G := by
  intro E p i I f G a hd hd₀ hd₁
  have hg : G ≫ arrowEndpoint Y 1 = p ≫ r ≫ sliceProj F := by
    simp only [G, I, Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
    rw [← Category.assoc (pullback.fst (arrowEndpoint (sliceOver F) 1) r), pullback.condition,
      Category.assoc, ← Category.assoc J, hJ]
  have hf : f ≫ (ihom I).map p = q ≫ sliceProj W ≫ curry (snd I Y) := by
    have h : f ≫ (ihom I).map p = (d ≫ leftFibrationCotensorProjection p I) ≫ curry (snd I Y) := by
      dsimp only [f]
      rw [Category.assoc, pullback.condition, Category.assoc]
    rw [h, hd, Category.assoc]
  have ha : a ≫ arrowEndpoint Y 1 = fst D I ≫ q ≫ sliceProj W ≫ r ≫ sliceProj F := by
    change ((β_ D I).hom ≫ uncurry (f ≫ (ihom I).map G)) ≫ arrowEndpoint Y 1 = _
    rw [Category.assoc, ← uncurry_natural_right, Category.assoc, ← Functor.map_comp, hg,
      Functor.map_comp, ← Category.assoc f, hf]
    have h : uncurry (curry (snd I Y) ≫ (ihom I).map (r ≫ sliceProj F)) =
        snd I Y ≫ r ≫ sliceProj F := by rw [uncurry_natural_right, uncurry_curry]
    rw [← Category.assoc q (sliceProj W), Category.assoc (q ≫ sliceProj W),
      uncurry_natural_left, h]
    simp only [Category.assoc, whiskerLeft_snd_assoc, braiding_hom_snd_assoc]
  have face (k : Fin 2) (j : D ⟶ D ⊗ I) (hj : j = if k = 0 then SSet.ι₀ else SSet.ι₁) :
      j ≫ a = f ≫ arrowEndpoint E k ≫ G := by
    change j ≫ (β_ D I).hom ≫ uncurry (f ≫ (ihom I).map G) = _
    rw [← Category.assoc, probeEndpoint_braiding D k j hj, ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
  have ha₀ : SSet.ι₀ ≫ a = q ≫ s.left ≫ i ≫ G := by
    rw [face 0 SSet.ι₀ rfl, ← Category.assoc, hd₀]
    simp only [Category.assoc]
  have ha₁ : SSet.ι₁ ≫ a = q ≫ t.left ≫ i ≫ G := by
    rw [face 1 SSet.ι₁ rfl, ← Category.assoc, hd₁]
    simp only [Category.assoc]
  exact ⟨ha, ha₀, ha₁⟩

/-- Read the coherent mate from a diagram in the literal compact relative
cotensor. The three input coordinates are the relative diagram projection
and the two actual face maps to the endpoint sections. -/
theorem exists_compactProbeArrowMate_of_diagram
    {Y D : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCart : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      HigherToposTheory.IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (q : D ⟶ sliceOver W) (d : D ⟶ leftFibrationCotensor (compactArrowPointCommaBase Y F) Δ[1]) :
    let E := compactArrowPointComma Y F
    let p := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p).ι
    let I := (Δ[1] : SSet.{v + 1})
    let f := d ≫ pullback.fst ((ihom I).map p) (curry (snd I Y))
    let C := (ihom I).obj Y
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    d ≫ leftFibrationCotensorProjection p I = q ≫ sliceProj W →
    f ≫ arrowEndpoint E 0 = q ≫ s.left ≫ i →
    f ≫ arrowEndpoint E 1 = q ≫ t.left ≫ i →
    ∃ (S : sliceOver W ⊗ I ⟶ C) (m : D ⊗ I ⟶ C),
      S ≫ arrowEndpoint Y 1 = P ∧ SSet.ι₀ ≫ S = s.left ≫ i ≫ G ∧
      (∀ x : (sliceOver W) _⦋0⦌,
        IsCocartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ S)) ∧
      m ≫ arrowEndpoint Y 1 = SSet.const ((r ≫ sliceProj F).app (op ⦋0⦌) W) ∧
      SSet.ι₀ ≫ m = q ≫ SSet.ι₁ ≫ S ∧
      SSet.ι₁ ≫ m = SSet.const ((t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) := by
  intro E p i I f C G P hd hd₀ hd₁
  obtain ⟨ha, ha₀, ha₁⟩ := compactProbeArrowOfDiagram_coordinates r J hJ s t q d hd hd₀ hd₁
  obtain ⟨S, hS, hS₀, hSCo, hLift⟩ := exists_compactProbeArrowMate hY r J hJ hCart s t q
  obtain ⟨m, hm, hm₀, hm₁⟩ := hLift (compactProbeArrowOfDiagram r J d) ha ha₀ ha₁
  exact ⟨S, m, hS, hS₀, hSCo, hm, hm₀, hm₁⟩


abbrev probeSquareInclusion {K : SSet.{v}} (x : K _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  IntervalCorrespondence.intervalEdge x ▷ (Δ[1] : SSet.{v})

private theorem probeSquareInclusion_terminal {K : SSet.{v}} (x : K _⦋0⦌) :
    SSet.const (X := Δ[0]) (squareShapeVertex 1 1) ≫ probeSquareInclusion x =
      SSet.const (X := Δ[0]) x ≫ SSet.ι₁ ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · rfl
    · rfl
  · rfl

/-- Lift a family of pullback squares with fixed terminal corner to the
slice over that corner. Each lifted span is a product cone and every
ambient coordinate is the one prescribed by the original square family. -/
theorem exists_probeProductSquareInTargetSlice
    {K Y : SSet.{v}} [Y.Quasicategory] (T : Y _⦋0⦌)
    (P : (K ⊗ (Δ[1] : SSet.{v})) ⊗ Δ[1] ⟶ Y)
    (ht : SSet.ι₁ ≫ SSet.ι₁ ≫ P = SSet.const T)
    (hp : ∀ x : K _⦋0⦌, IsPullbackSquare (probeSquareInclusion x ≫ P)) :
    ∃ Q : (K ⊗ (Δ[1] : SSet.{v})) ⊗ Δ[1] ⟶ sliceOver T,
      Q ≫ sliceProj T = P ∧ SSet.ι₁ ≫ SSet.ι₁ ≫ Q = SSet.const (sliceOne T) ∧
      ∀ x : K _⦋0⦌, IsLimitDiagram (productSpanOfSquare (probeSquareInclusion x ≫ Q)) := by
  let L := sliceProj T
  let a : K ⟶ sliceOver T := SSet.const (sliceOne T)
  let : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
  have hL := isRightFibration_simplicialOvercategoryProjection (SSet.const (X := Δ[0]) T)
  have hLR := (isRightFibration_iff_rightFibrations L).1 hL
  have ha : a ≫ L = SSet.const T := by
    rw [SSet.const_comp]
    exact congrArg (SSet.const (X := K)) (simplicialOvercategoryProjection_overcategoryVertex (Edge.id T))
  let sq₁ : CommSq a SSet.ι₁ L (SSet.ι₁ ≫ P) := ⟨ha.trans ht.symm⟩
  obtain ⟨b⟩ := ((rightAnodyneExtensions_terminalCylinderEndpoint K _ hLR).sq_hasLift sq₁).exists_lift
  let sq₂ : CommSq b.l SSet.ι₁ L P := ⟨b.fac_right⟩
  obtain ⟨c⟩ := ((rightAnodyneExtensions_terminalCylinderEndpoint (K ⊗ (Δ[1] : SSet.{v}))
    _ hLR).sq_hasLift sq₂).exists_lift
  have hc : SSet.ι₁ ≫ SSet.ι₁ ≫ c.l = SSet.const (sliceOne T) := by
    rw [c.fac_left, b.fac_left]
  refine ⟨c.l, c.fac_right, hc, fun x ↦ ?_⟩
  let Q := probeSquareInclusion x ≫ c.l
  have hQ : Q ≫ L = probeSquareInclusion x ≫ P := by rw [Category.assoc, c.fac_right]
  have hQt : Q.app (op ⦋0⦌) (squareShapeVertex 1 1) = sliceOne T := by
    have h : SSet.const (X := Δ[0]) (squareShapeVertex 1 1) ≫ Q = SSet.const (sliceOne T) := by
      rw [← Category.assoc, probeSquareInclusion_terminal, Category.assoc, Category.assoc, hc,
        SSet.comp_const]
    apply_fun SSet.yonedaEquiv at h
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  have hQt' : IsFinal (sliceOver T) (Q.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [hQt]
    exact isFinal_overcategoryVertex_id T
  apply (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal Q hQt').1
  exact (SliceClassification.isPullbackSquare_iff_comp_rightFibration hL Q).2 (hQ.symm ▸ hp x)


section

open GiraudDisjointness


private abbrev initialCorner (K : SSet.{v}) : K ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] := SSet.ι₀ ≫ SSet.ι₀

abbrev diagonalSquareFamily (K : SSet.{v}) : K ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (𝟙 (K ⊗ Δ[1])) (snd K Δ[1])

/-- The square endomorphism `(t, a) ↦ (min t a, a)` used to turn the source
of a Cartesian endpoint square into its literal postcomposite. -/
private def probeSourceSquareCollapse (K : SSet.{v}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst (K ⊗ Δ[1]) Δ[1] ≫ fst K Δ[1])
    (lift (fst (K ⊗ Δ[1]) Δ[1] ≫ snd K Δ[1]) (snd (K ⊗ Δ[1]) Δ[1]) ≫ intervalMin)) (snd (K ⊗ Δ[1]) Δ[1])

private theorem probeSourceSquareCollapse_faces (K : SSet.{v}) :
    SSet.ι₀ ≫ probeSourceSquareCollapse K = fst K Δ[1] ≫ initialCorner K ∧
    SSet.ι₁ ≫ probeSourceSquareCollapse K = SSet.ι₁ ∧
    (SSet.ι₀ ▷ Δ[1]) ≫ probeSourceSquareCollapse K = (SSet.ι₀ ▷ Δ[1]) ∧
    (SSet.ι₁ ▷ Δ[1]) ≫ probeSourceSquareCollapse K = diagonalSquareFamily K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [probeSourceSquareCollapse, Category.assoc]
      · simp [probeSourceSquareCollapse, comp_lift_assoc, SSet.ι₀, SSet.comp_const]
        exact lift_intervalMin_const_zero _
    · simp [probeSourceSquareCollapse, Category.assoc, SSet.ι₀, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [probeSourceSquareCollapse]
      · simp [probeSourceSquareCollapse, comp_lift_assoc, SSet.ι₁]
        exact lift_intervalMin_const_one _
    · simp [probeSourceSquareCollapse]
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [probeSourceSquareCollapse, SSet.ι₀]
      · simp [probeSourceSquareCollapse, comp_lift_assoc, SSet.ι₀, SSet.comp_const]
        exact lift_const_zero_intervalMin _
    · simp [probeSourceSquareCollapse]
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [probeSourceSquareCollapse, SSet.ι₁]
      · simp [probeSourceSquareCollapse, comp_lift_assoc, SSet.ι₁, SSet.comp_const]
        exact lift_const_one_intervalMin _
    · simp [probeSourceSquareCollapse, diagonalSquareFamily]

abbrev probeArrowSquare {D Y : SSet.{v}}
    (H : D ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) : D ⊗ Δ[1] ⟶ Y :=
  (β_ D Δ[1]).hom ≫ uncurry H

private theorem probeArrowSquare_faces {D Y : SSet.{v}}
    (H : D ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) :
    SSet.ι₀ ≫ probeArrowSquare H = H ≫ arrowEndpoint Y 0 ∧
    SSet.ι₁ ≫ probeArrowSquare H = H ≫ arrowEndpoint Y 1 := by
  constructor
  · rw [probeArrowSquare, ← Category.assoc, probeEndpoint_braiding _ 0 SSet.ι₀ rfl,
      ← curry_arrowEndpoint, curry_uncurry]
  · rw [probeArrowSquare, ← Category.assoc, probeEndpoint_braiding _ 1 SSet.ι₁ rfl,
      ← curry_arrowEndpoint, curry_uncurry]

/-- The coCartesian source cylinder starts at the actual source of the
Cartesian square and ends at its diagonal. The source projection is
constant in the probe direction. -/
theorem exists_canonicalProbeSourceCylinder {K Y : SSet.{v}} [Y.Quasicategory]
    (H : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) :
    ∃ S : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{v})).obj Y,
      S ≫ arrowEndpoint Y 1 = H ≫ arrowEndpoint Y 1 ∧
      SSet.ι₀ ≫ S = SSet.ι₀ ≫ H ∧
      probeArrowSquare (SSet.ι₁ ≫ S) = diagonalSquareFamily K ≫ probeArrowSquare H ∧
      ∀ x : K _⦋0⦌, IsCocartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ S) := by
  let P := probeArrowSquare H
  let C := probeSourceSquareCollapse K
  let S := curry ((β_ Δ[1] (K ⊗ Δ[1])).hom ≫ C ≫ P)
  have hCo : probeArrowSquare S = C ≫ P := by
    simp only [probeArrowSquare, S, uncurry_curry, ← Category.assoc]
    rfl
  obtain ⟨hc₀, hc₁, hci₀, hci₁⟩ := probeSourceSquareCollapse_faces K
  have hRestr {D : SSet.{v}} (d : D ⟶ K ⊗ Δ[1]) :
      probeArrowSquare (d ≫ S) = (d ▷ Δ[1]) ≫ C ≫ P := by
    simp only [probeArrowSquare, uncurry_natural_left]
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
    have h := congrArg ((d ▷ Δ[1]) ≫ ·) hCo
    simpa only [probeArrowSquare, Category.assoc] using h
  refine ⟨S, ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [← (probeArrowSquare_faces S).2, hCo, ← Category.assoc, hc₁]
    exact (probeArrowSquare_faces H).2
  · apply uncurry_injective
    have h := hRestr (SSet.ι₀ : K ⟶ K ⊗ Δ[1])
    rw [← Category.assoc, hci₀] at h
    have hH : probeArrowSquare (SSet.ι₀ ≫ H) = (SSet.ι₀ ▷ Δ[1]) ≫ P := by
      simp only [probeArrowSquare, P, uncurry_natural_left]
      rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
    exact (cancel_epi (β_ K Δ[1]).hom).1 (h.trans hH.symm)
  · rw [hRestr, ← Category.assoc, hci₁]
  · have hi : (IntervalCorrespondence.intervalEdge x ≫ S) ≫ arrowEndpoint Y 0 =
        SSet.const ((initialCorner K ≫ P).app (op ⦋0⦌) x) := by
      rw [Category.assoc, ← (probeArrowSquare_faces S).1, hCo, ← Category.assoc SSet.ι₀, hc₀,
        Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalEdge x),
        IntervalCorrespondence.intervalEdge, lift_fst, Category.assoc, SSet.const_comp]
    exact isCocartesianEdge_arrowTarget_of_source_const _ _ hi


end

theorem probeArrowSquare_naturality {D K Y : SSet.{v}}
    (d : D ⟶ K) (H : K ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) :
    probeArrowSquare (d ≫ H) = (d ▷ (Δ[1] : SSet.{v})) ≫ probeArrowSquare H := by
  simp only [probeArrowSquare, uncurry_natural_left]
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]

/-- The actual Cartesian endpoint cylinder gives one family of product
cones in the terminal target slice. The adjusted coCartesian source is
its projected diagonal, with the original probe as the second leg. -/
theorem exists_actualProbeProductSquare {K Y : SSet.{v}} [Y.Quasicategory]
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj Y)
    (hCart : ∀ x : K _⦋0⦌,
      IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ H))
    (T : Y _⦋0⦌) (hT : SSet.ι₁ ≫ H ≫ arrowEndpoint Y 1 = SSet.const T) :
    let P := probeArrowSquare H
    ∃ (S : K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj Y)
      (Q : (K ⊗ (Δ[1] : SSet.{v})) ⊗ Δ[1] ⟶ sliceOver T),
      S ≫ arrowEndpoint Y 1 = H ≫ arrowEndpoint Y 1 ∧
      SSet.ι₀ ≫ S = SSet.ι₀ ≫ H ∧
      (∀ x : K _⦋0⦌, IsCocartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ S)) ∧
      Q ≫ sliceProj T = P ∧ SSet.ι₁ ≫ SSet.ι₁ ≫ Q = SSet.const (sliceOne T) ∧
      (∀ x : K _⦋0⦌, IsLimitDiagram (productSpanOfSquare (probeSquareInclusion x ≫ Q))) ∧
      (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ Q ≫ sliceProj T = probeArrowSquare (SSet.ι₁ ≫ H) ∧
      SSet.ι₁ ≫ Q ≫ sliceProj T = H ≫ arrowEndpoint Y 1 ∧
      diagonalSquareFamily K ≫ Q ≫ sliceProj T = probeArrowSquare (SSet.ι₁ ≫ S) := by
  intro P
  have hP₁ : SSet.ι₁ ≫ P = H ≫ arrowEndpoint Y 1 := (probeArrowSquare_faces H).2
  have hp : SSet.ι₁ ≫ SSet.ι₁ ≫ P = SSet.const T := by rw [hP₁, hT]
  have hpb (x : K _⦋0⦌) : IsPullbackSquare (probeSquareInclusion x ≫ P) := by
    change IsPullbackSquare ((IntervalCorrespondence.intervalEdge x ▷ Δ[1]) ≫ probeArrowSquare H)
    rw [← probeArrowSquare_naturality]
    exact (isPullbackSquare_swap _).2 ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 (hCart x))
  obtain ⟨Q, hQ, hQ₁, hQprod⟩ := exists_probeProductSquareInTargetSlice T P hp hpb
  obtain ⟨S, hS, hS₀, hD, hSCo⟩ := exists_canonicalProbeSourceCylinder H
  refine ⟨S, Q, hS, hS₀, hSCo, hQ, hQ₁, hQprod, ?_, ?_, ?_⟩
  · rw [hQ, probeArrowSquare_naturality]
  · rw [hQ, hP₁]
  · rw [hQ, hD]


end

end
end HigherToposTheory
