module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandingOfMarking
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SphereCotensorMaps
import HigherToposTheory.Chapter7.RelativeBandFunctor.SphereCotensorIsomorphisms
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeBandingProducts
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SliceConnectivity

/-! # Circle markings of abelian-banded one-gerbes

For HTT 7.2.2.26 (1) in degree one, the relative circle classifier remembers
a map to the coefficient object. We must restrict to the maps arising from
group isomorphisms in the slice over the total space.
-/

public section

open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.BandedGerbeFixedBandBridge
open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped MonObj Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circleTruncationAlongIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {y z : X _⦋0⦌} {e : Edge y z}
    (he : IsIso (homMk e))
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (h₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (h₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1))
    {t : (sliceAt X z) _⦋0⦌}
    (τ : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ)
      (boundaryLastVertex 1)) t)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    letI : (sliceAt X y).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ ρ : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ)
        (boundaryLastVertex 1)) (P.functor.app (op ⦋0⦌) t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm ρ.edge) ∧
      homMk ρ = P.factorOverEdge (homMk (sphereCotensorOverEdge hQ (boundaryLastVertex 1))) ≫
        homMk (τ.map P.functor) := by
  let : (sliceAt X y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X z).Quasicategory := quasicategory_simplicialOvercategory _
  let w := sphereCotensorOverEdge hQ (boundaryLastVertex 1)
  have hap := isIso_sphereCotensorApexEdge he hQ h₀ h₁
  have hw : IsIso (homMk (w.map (ArrowsOver.source e))) :=
    isIso_homMk_of_edge_eq _ _ (isSquareWithSides_sphereCotensorSquare hQ
      (boundaryLastVertex 1)).overEdge_map_source.symm hap
  obtain ⟨γ, hγ⟩ := exists_edge_of_homMk_target (P.factorOverEdge (homMk w))
  have hγ_iso : IsIso (homMk (γ.map (simplicialOvercategoryProjection _))) := by
    rw [← homotopyCategoryMap_homMk, hγ]
    have hi := isIso_edge_of_isIso he P (cotensorEvaluation (Q ≫ arrowEndpoint X 1)
      (sphereCotensorArrowCone_base_one hQ) (boundaryLastVertex 1))
    have hs := slicePullback_factorOverEdge_comp_edge P w
    have hc : IsIso ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (P.factorOverEdge (homMk w)) ≫ homMk (P.edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1)
          (sphereCotensorArrowCone_base_one hQ) (boundaryLastVertex 1)))) := by
      rw [hs]
      infer_instance
    exact IsIso.of_isIso_comp_right ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y))).map (P.factorOverEdge (homMk w))) (homMk (P.edge (cotensorEvaluation
        (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) (boundaryLastVertex 1))))
  have ht := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have hσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (τ.map (simplicialOvercategoryProjection _)) := by
    have h := hX.isNConnective_map_of_isLocalizationMorphism_zero τ
      hτ
    rwa [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast] at h
  have hPσ'_sq : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm τ.edge))
      (P.edge _)
      ((τ.map P.functor).map (simplicialOvercategoryProjection _))
      (τ.map (simplicialOvercategoryProjection _))
      (P.edge t) :=
    ⟨P.yonedaEquiv_symm_edge_source τ,
      P.yonedaEquiv_symm_map_functor τ,
      P.yonedaEquiv_symm_map_projection τ,
      P.yonedaEquiv_symm_edge_target τ⟩
  have hPσ'_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      ((τ.map P.functor).map (simplicialOvercategoryProjection _)) :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _))
      hPσ'_sq.swapSelfProduct hσ'_conn
  have hγ_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (γ.map (simplicialOvercategoryProjection _)) :=
    isNConnective_of_isIso _ hγ_iso _
  obtain ⟨ρ, hρ⟩ := exists_edge_of_homMk_target (homMk γ ≫ homMk (τ.map P.functor))
  have hρ_proj : homMk (γ.map (simplicialOvercategoryProjection _)) ≫
      homMk ((τ.map P.functor).map (simplicialOvercategoryProjection _)) =
      homMk (ρ.map (simplicialOvercategoryProjection _)) := by
    have h := congrArg (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map hρ
    rw [CategoryTheory.Functor.map_comp] at h
    exact h.symm
  have hρ_conn : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (ρ.map (simplicialOvercategoryProjection _)) := by
    rw [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, connectivityDegreeOfInt_natCast]
    exact hX.connectivityAmbient.isNConnective_comp hρ_proj hγ_conn hPσ'_conn
  have hPt' : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) :=
    isTruncatedObject_functor P ht
  have hρ_loc : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm ρ.edge) :=
    hX.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) ρ hρ_conn hPt'
  exact ⟨ρ, hρ_loc, by rw [hρ, hγ]⟩

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circleGroupAlongIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {y z : X _⦋0⦌} {e : Edge y z}
    (he : IsIso (homMk e))
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (hl : IsLimitDiagram Q)
    (h₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (h₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1))
    (b : SphereHomotopyGroupData hX 0 z) :
    letI := sliceHomotopyCart hX z
    let b' := SphereHomotopyGroupData.withProducts b (sliceHomotopyCart hX z)
    ∃ a : SphereHomotopyGroupData hX 0 y,
      IsIso (canonicalSphereHomotopyGroupMap hX a b P hQ h₀ h₁) ∧
      letI := a.cartSlice
      letI := a.grpObj
      letI := b'.grpObj
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX P
      letI : (SSet.mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI : GrpObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.t)) := (SSet.mapHomotopyCategory P.functor).grpObjObj (G := HomotopyCategory.mk b'.t)
      IsMonHom (canonicalSphereHomotopyGroupMap hX a b P hQ h₀ h₁) := by
  let := sliceHomotopyCart hX y
  let := sliceHomotopyCart hX z
  let b' := SphereHomotopyGroupData.withProducts b (sliceHomotopyCart hX z)
  let := b'.grpObj
  let F := SSet.mapHomotopyCategory P.functor
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFunctor hX P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let G : GrpObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b'.t)) := F.grpObjObj (G := HomotopyCategory.mk b'.t)
  let τ := b'.transportedTruncation (sphereCotensorArrowCone_base_one hQ) h₁
  obtain ⟨ρ, hρ, hρeq⟩ := circleTruncationAlongIso hX he P hQ h₀ h₁ τ
    (b'.isLocalizationMorphism_transportedTruncation _ _)
  let := sphereEvaluationGrpObj (sphereCotensorArrowCone_base_zero (e := e) hQ) h₀
  let := sphereEvaluationGrpObj (sphereCotensorArrowCone_base_one (e := e) hQ) h₁
  let := sphereEvaluationGrpObj b'.hq b'.hlim
  have hτ : IsMonHom (homMk τ) := by
    unfold τ
    rw [b'.homMk_transportedTruncation]
    have := BandedGerbeEMAdapter.isMonHom_cotensorComparisonIso
      (sphereCotensorArrowCone_base_one (e := e) hQ) h₁ b'.hq b'.hlim
    have := b'.isMonHom_τ
    infer_instance
  have hρmon : IsMonHom (homMk ρ) := by
    rw [hρeq]
    have hfac := isMonHom_sphereCotensorFactorOverEdge hX (n := 0) P hQ hl h₀ h₁
    let M := F.monObjObj (HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint X 1)
      (sphereCotensorArrowCone_base_one (e := e) hQ) (boundaryLastVertex 1)))
    exact @isMonHom_comp' _ _ _ _ _ _ _ M G.toMonObj _ _ hfac
      (@Functor.map.instIsMonHom _ _ _ _ _ _ F _ _ _ _ _ _ hτ)
  let a : SphereHomotopyGroupData hX 0 y :=
    ⟨_, sphereCotensorArrowCone_base_zero hQ, h₀, _, ρ, hρ, sliceHomotopyCart hX y, G, hρmon⟩
  have ha := homMk_comp_sphereGroupPresentationIso a a
  rw [sphereGroupPresentationIso_self_hom, Category.comp_id] at ha
  have hId : canonicalSphereHomotopyGroupMap hX a b P hQ h₀ h₁ = 𝟙 (HomotopyCategory.mk a.t) := by
    have hcomp := sphereHomotopyGroupMap_comp_overEdge hX P hQ (boundaryLastVertex 1)
      (a.transportedTruncation a.hq a.hlim) τ
      (a.isLocalizationMorphism_transportedTruncation _ _) b'.isTruncatedObject
    apply (((isLocalizationMorphism_zero_iff_bijective ρ).1 hρ).2 _ a.isTruncatedObject).1
    dsimp only
    rw [Category.comp_id]
    apply ((ArrowsOver.bijective_comp (P.overEdge b'.t) (P.isCartesianEdge_overEdge b'.t)
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp (ArrowsOver.bijective_map_ofSource _ _)).1
    dsimp only [Function.comp_apply]
    rw [← ha] at hcomp
    rw [homotopyCategoryMap_comp, Category.assoc]
    refine hcomp.trans ?_
    rw [hρeq, homotopyCategoryMap_comp, Category.assoc, homotopyCategoryMap_homMk (ArrowsOver.ofSource e) (τ.map P.functor),
      ← P.homMk_overEdge_naturality τ, ← Category.assoc, P.factorOverEdge_spec]
    rfl
  refine ⟨a, ?_, ?_⟩
  · rw [hId]; infer_instance
  · rw [hId]
    change IsMonHom (𝟙 (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b'.t)))
    infer_instance

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_circleBandingAlongIso {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {K' x' : X _⦋0⦌}
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
    {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx' : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x'}
    {πx₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁' : SSet.yonedaEquiv.symm πx₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂' : SSet.yonedaEquiv.symm πx₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bx' : GerbeBanding hX 0 x' A hqx' hlimx' hx₁' hx₂')
    (e : Edge K' x') (he : IsIso (homMk e)) :
    ∃ bK' : GerbeBanding hX 0 K' A hqK' hlimK' hK₁' hK₂',
      inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
        bK' bx' (homMk e) = 𝟙 _ := by
  let P := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e).some
  obtain ⟨Q, hQ, hl, h₀, h₁⟩ := exists_sphereCotensorArrowCone hX 1 e
  obtain ⟨a, hi, hm⟩ := circleGroupAlongIso hX he P hQ hl h₀ h₁ bx'.piData
  let := a.cartSlice
  let := sliceHomotopyCart hX x'
  let b := GerbeBanding.withProducts bx' (sliceHomotopyCart hX x')
  let := a.grpObj
  let := b.piData.grpObj
  let := constantSliceGrpObj hqx' hlimx' hx₁' hx₂'
  let := constantSliceGrpObj hqK' hlimK' hK₁' hK₂'
  let F := SSet.mapHomotopyCategory P.functor
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullback_functor hX P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let i := asIso (canonicalSphereHomotopyGroupMap hX a bx'.piData P hQ h₀ h₁)
  let j := pullbackConstantSliceIso hX P hqx' hlimx' hx₁' hx₂' hqK' hlimK' hK₁' hK₂'
  let φ := i ≪≫ F.mapIso b.iso ≪≫ j
  have hφ : IsMonHom φ.hom := by
    let M := F.monObjObj (HomotopyCategory.mk b.piData.t)
    let N := F.monObjObj (HomotopyCategory.mk (overcategoryVertex πx₁'))
    have hj := isMonHom_pullbackConstantSliceIso hX P hqx' hlimx' hx₁' hx₂' hqK' hlimK' hK₁' hK₂'
    exact @isMonHom_comp' _ _ _ _ _ _ _ M _ _ _ hm
      (@isMonHom_comp' _ _ _ _ _ _ M N _ _ _
        (@Functor.map.instIsMonHom _ _ _ _ _ _ F _ _ _ _ _ _ b.isMonHom) hj)
  let bK : GerbeBanding hX 0 K' A hqK' hlimK' hK₁' hK₂' := ⟨a, φ, hφ⟩
  refine ⟨bK, ?_⟩
  rw [inducedSliceEndOfBanding_eq_of_edge hX hKconn A hqK' hlimK' hK₁' hK₂'
    hqx' hlimx' hx₁' hx₂' bK bx' _ rfl P hQ hl h₀ h₁]
  exact φ.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
private theorem circleMark_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {A : X.HomotopyCategory}
    {a b : (relativeCircleMarks hX A) _⦋0⦌} (w : Edge a b) :
    let χ := relativeCircleMarkingClassifier hX
    let s := w.map (pullback.fst χ (nerveMap (Over.forget A)))
    homMk (s.map (relativeCircleApexMap hX)) ≫ relativeCircleMarkOfVertex hX A b =
      relativeCircleMarkOfVertex hX A a := by
  intro χ s
  let φ := Over.forget A
  let p := pullback.fst χ (nerveMap φ)
  let : InnerFibration (unbandedGerbesTarget X 1) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX 1)).1.innerFibration
  let : (unbandedGerbes X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X 1)
  let : InnerFibration (bandedGerbesTarget 1 χ φ) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_bandedGerbesTarget hX 1 χ φ (fiberedInGroupoids_over_forget A))).1.innerFibration
  let : (relativeCircleMarks hX A).Quasicategory :=
    quasicategory_of_innerFibration (bandedGerbesTarget 1 χ φ)
  apply (isFixedBandComponent_relativeCircle_iff hX A a b s).1
  let c := (leftMappingSpaceComponentsEquiv a b).symm (homMk w)
  have hc : (leftMappingSpaceComponentsEquiv _ _).symm (homMk s) =
      mapπ₀ (leftMappingSpaceMap p a b) c := by
    apply (leftMappingSpaceComponentsEquiv _ _).injective
    rw [Equiv.apply_symm_apply, leftMappingSpaceComponentsEquiv_naturality]
    unfold c
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hc]
  refine ⟨mapπ₀ (leftMappingSpaceMap (pullback.snd χ (nerveMap φ)) a b) c, ?_⟩
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
  exact congrArg (fun m ↦ mapπ₀ m c)
    (isPullback_leftMappingSpace (IsPullback.of_hasPullback χ (nerveMap φ)) a b).w.symm

/-- A geometric circle marking comes from a group isomorphism over the gerbe
to the constant slice group. Both product presentations are existential. -/
@[expose] def IsCircleBanding {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
    (g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    (ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) g) ⟶
      HomotopyCategory.mk A.val) : Prop :=
  let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
  let XY := sliceAt X Y
  letI : XY.Quasicategory := quasicategory_simplicialOvercategory _
  letI := sliceHomotopyCart hX Y
  let gᵧ := unbandedGerbeSliceVertex g
  ∃ (qY : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlY : IsLimitDiagram qY)
    (pY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) Y)
    (rY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) A.val)
    (hpY : SSet.yonedaEquiv.symm pY.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hrY : SSet.yonedaEquiv.symm rY.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex pY),
  letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
  ∃ (qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY)
    (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const A_Y.val))
    (hlg : IsLimitDiagram qg)
    (pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ)
    (pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) A_Y.val)
    (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
    (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
    (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0 gᵧ A_Y hqg hlg hg₁ hg₂),
    ν = circleMarkOfBanding hX g A_Y hqg hlg hg₁ hg₂ bg
      (eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex pY)) ≫
          homMk rY)

/-- The two legs of a chosen product, as used for the coefficient and
again for its pullback to the total space of a gerbe. -/
structure CircleBandingProduct {C : SSet.{u + 1}} (x y : C _⦋0⦌) where
  cone : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ C
  base : simplicialJoinInr _ _ ≫ cone = coprod.desc (SSet.const x) (SSet.const y)
  limit : IsLimitDiagram cone
  fst : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ cone)) x
  snd : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ cone)) y
  fst_eq : SSet.yonedaEquiv.symm fst.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ cone
  snd_eq : SSet.yonedaEquiv.symm snd.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ cone

/-- The edge in the source slice obtained by factoring a Cartesian
one-gerbe square through the chosen pullback of its target. -/
def circleGerbeSliceEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :=
  gerbeEdgeSliceEdge s

set_option backward.isDefEq.respectTransparency false in
/-- The triangle of HTT p. 732 for two specified bandings is exactly
preservation of their circle marks. Neither gerbe needs a section. -/
theorem circleMarkOfBanding_comp_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    ∀ [(sliceAt X S).Quasicategory] [(sliceAt X Y).Quasicategory]
      [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      (p : CircleBandingProduct S A) (r : CircleBandingProduct Y A)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌) (hb : B.val = overcategoryVertex p.fst)
      (C : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌) (hc : C.val = overcategoryVertex r.fst),
    letI : GrpObj (HomotopyCategory.mk B.val) :=
      hb.symm ▸ constantSliceGrpObj p.base p.limit p.fst_eq p.snd_eq
    letI : GrpObj (HomotopyCategory.mk C.val) :=
      hc.symm ▸ constantSliceGrpObj r.base r.limit r.fst_eq r.snd_eq
    ∀ (q : CircleBandingProduct (unbandedGerbeSliceVertex f) B.val)
      (t : CircleBandingProduct (unbandedGerbeSliceVertex g) C.val)
      (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
        (unbandedGerbeSliceVertex f) B q.base q.limit q.fst_eq q.snd_eq)
      (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        (unbandedGerbeSliceVertex g) C t.base t.limit t.fst_eq t.snd_eq)
      (d : SliceBandPullbackData (unbandedGerbeSliceVertex g) B.val (s.map (unbandedGerbesTarget X 1))),
    let markF := circleMarkOfBanding hX f B q.base q.limit q.fst_eq q.snd_eq bf
      (eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hb)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p.fst)) ≫
          homMk p.snd)
    let markG := circleMarkOfBanding hX g C t.base t.limit t.fst_eq t.snd_eq bg
      (eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hc)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex r.fst)) ≫
          homMk r.snd)
    let bp := gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
      p.base p.limit p.fst_eq p.snd_eq r.base r.limit r.fst_eq r.snd_eq B hb C hc
      (unbandedGerbeSliceVertex g) t.base t.limit t.fst_eq t.snd_eq bg
      d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)
    homMk (s.map (relativeCircleApexMap hX)) ≫ markG = markF ↔
      inducedSliceEndOfBanding d.geometricMorphism.sourceTopos B q.base q.limit q.fst_eq q.snd_eq
        d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bf bp
        (homMk (circleGerbeSliceEdge s d.pullback)) = 𝟙 _ := by
  intro S Y _ _ _ _ p r B hb C hc q t bf bg d
  exact circleClassifierMarking_iff_inducedSliceEndOfBanding_geometric hX s d.pullback
    p.base p.limit p.fst_eq p.snd_eq r.base r.limit r.fst_eq r.snd_eq B hb C hc
    q.base q.limit q.fst_eq q.snd_eq t.base t.limit t.fst_eq t.snd_eq
    d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bf bg
    d.geometricMorphism d.inverseImage_eq (cart := d.cartesianMonoidal)

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback along any Cartesian gerbe square carries a geometric marking
to a geometric marking. The target need not have a section. -/
theorem IsCircleBanding.pullback {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} [CartesianMonoidalCategory X.HomotopyCategory]
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌}
    {ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) g) ⟶ HomotopyCategory.mk A.val}
    (hν : IsCircleBanding hX A g ν) (s : Edge f g) :
    IsCircleBanding hX A f (homMk (s.map (relativeCircleApexMap hX)) ≫ ν) := by
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
  let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX Y
  obtain ⟨qY, hqY, hlY, pY, rY, hpY, hrY, A_Y, hAY, qg, hqg, hlg, pg₁, pg₂, hg₁, hg₂, bg, rfl⟩ := hν
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlS, pS, rS, hpS, hrS⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlS hpS hrS
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlS hpS hrS
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
  let hS := isInfinityTopos_simplicialOvercategory hX S
  obtain ⟨qf, hqf, hlf, pf₁, pf₂, hf₁, hf₂⟩ :=
    exists_binaryProductCone hS (unbandedGerbeSliceVertex f) A_S.val
  obtain ⟨P, φ, hφ⟩ := hX.exists_slicePullback_geometricMorphism (s.map (unbandedGerbesTarget X 1))
  let gᵧ := unbandedGerbeSliceVertex g
  let gₛ := P.functor.app (op ⦋0⦌) gᵧ
  obtain ⟨qp, hqp, hlp, pp₁, pp₂, hp₁, hp₂⟩ := exists_binaryProductCone hS gₛ A_S.val
  let d : SliceBandPullbackData gᵧ A_S.val (s.map (unbandedGerbesTarget X 1)) :=
    ⟨P, φ, hφ, qp, hqp, hlp, pp₁, pp₂, hp₁, hp₂⟩
  let bp := gerbeBanding_slicePullback hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY
    A_S hAS A_Y hAY gᵧ hqg hlg hg₁ hg₂ bg hqp hlp hp₁ hp₂ (cartSliceGS := d.cartesianMonoidal)
  obtain ⟨bf, hid⟩ := exists_circleBandingAlongIso hS
    (isGerbe_unbandedGerbeSliceVertex hX f).isNConnectiveObject A_S hqf hlf hf₁ hf₂
    hqp hlp hp₁ hp₂ bp (gerbeEdgeSliceEdge s P) (isIso_gerbeEdgeSliceEdge hX s P)
  refine ⟨qS, hqS, hlS, pS, rS, hpS, hrS, A_S, hAS, qf, hqf, hlf, pf₁, pf₂, hf₁, hf₂, bf, ?_⟩
  exact (circleMarkOfBanding_comp_iff hX s
    ⟨qS, hqS, hlS, pS, rS, hpS, hrS⟩ ⟨qY, hqY, hlY, pY, rY, hpY, hrY⟩ A_S hAS A_Y hAY
    ⟨qf, hqf, hlf, pf₁, pf₂, hf₁, hf₂⟩ ⟨qg, hqg, hlg, pg₁, pg₂, hg₁, hg₂⟩ bf bg d).2 hid

-- As in CompactSetSheafDescent.sieveInclusion_isRightFibration, the last
-- vertex is in the horn. Edges to that vertex suffice in any simplicial set.
private theorem circleSieveInclusion {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ {a b : C _⦋0⦌}, Edge a b → P (HomotopyCategory.mk b) → P (HomotopyCategory.mk a)) :
    IsRightFibration (fullSubcategory C P).ι := by
  rw [isRightFibration_iff_rightFibrations]
  rintro _ _ _ @⟨n, i, hi⟩
  constructor
  intro f b sq
  let j : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last (n + 1)))
  have hj : j ∈ (SSet.horn.{u} (n + 1) i).obj (op ⦋0⦌) := by
    apply (SSet.mem_horn_iff_notMem_range j i).2
    refine ⟨0, ne_of_lt hi, ?_⟩
    rintro ⟨k, hk⟩
    change Fin.last (n + 1) = 0 at hk
    have hh := congrArg Fin.val hk
    simp at hh
  let z : (SSet.horn.{u} (n + 1) i : SSet.{u}) _⦋0⦌ := ⟨j, hj⟩
  have he := congrArg (fun (g : (SSet.horn.{u} (n + 1) i : SSet.{u}) ⟶ C) ↦
      g.app (op ⦋0⦌) z) sq.w
  change (f.app (op ⦋0⦌) z).val = b.app (op ⦋0⦌) j at he
  have hbP : P (HomotopyCategory.mk (b.app (op ⦋0⦌) j)) := by
    rw [← he]
    exact (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) z).property
  have hmem : Subcomplex.range b ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    let e : Edge (stdSimplex.obj₀Equiv.symm l) j :=
      Edge.mk (stdSimplex.edge (n + 1) l (Fin.last _) (Fin.le_last _))
        (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
    exact hP (e.map b) hbP
  let l := Subcomplex.lift b hmem
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := Subcomplex.lift_ι _ _ }⟩⟩
  apply (cancel_mono (fullSubcategory C P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι]
  exact sq.w.symm

section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X))

/-- The full subcategory of circle markings induced by genuine bandings by
the abelian coefficient. In particular no band is assigned to an arbitrary
nonabelian one-gerbe. -/
@[expose] def circleBandedGerbes :
    (relativeCircleMarks hX (HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val)).Subcomplex :=
  let B := HomotopyCategory.objEquiv A.X
  letI := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let c := HomotopyCategory.mk B.val
  let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
  fullSubcategory (relativeCircleMarks hX c) fun v ↦
    IsCircleBanding hX B (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv v))
      (relativeCircleMarkOfVertex hX c (HomotopyCategory.objEquiv v))

/-- Forget the circle marking and evaluate the underlying gerbe at its base. -/
@[expose] def circleBandedGerbesTarget : (circleBandedGerbes hX A : SSet.{u + 1}) ⟶ X :=
  (circleBandedGerbes hX A).ι ≫ bandedGerbesTarget 1 (relativeCircleMarkingClassifier hX)
    (Over.forget (HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val))

set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.26 (1), degree one, using the circle marking model. -/
theorem isRightFibration_circleBandedGerbesTarget :
    IsRightFibration (circleBandedGerbesTarget hX A) := by
  let B := HomotopyCategory.objEquiv A.X
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let c := HomotopyCategory.mk B.val
  let χ := relativeCircleMarkingClassifier hX
  let p := pullback.fst χ (nerveMap (Over.forget c))
  have hi : IsRightFibration (circleBandedGerbes hX A).ι := by
    unfold circleBandedGerbes
    apply circleSieveInclusion
    intro a b w hb
    change IsCircleBanding hX B (p.app (op ⦋0⦌) b) (relativeCircleMarkOfVertex hX c b) at hb
    change IsCircleBanding hX B (p.app (op ⦋0⦌) a) (relativeCircleMarkOfVertex hX c a)
    rw [← circleMark_edge hX w]
    exact hb.pullback (w.map p)
  exact (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 hi)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_bandedGerbesTarget hX 1 χ (Over.forget c) (fiberedInGroupoids_over_forget c))))

set_option backward.isDefEq.respectTransparency false in
/-- Realize a specified geometric circle mark without changing either the
underlying gerbe or the coefficient map. -/
theorem exists_circleBandedGerbe_of_mark
    (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let B := HomotopyCategory.objEquiv A.X
    letI := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
    let c := HomotopyCategory.mk B.val
    let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
    ∀ (mark : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ c),
      IsCircleBanding hX B f mark →
      ∃ (a : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌)
        (hf : p.app (op ⦋0⦌) a.val = f),
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v))
          hf.symm) ≫ relativeCircleMarkOfVertex hX c a.val = mark := by
  intro B c p mark hMark
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let a := relativeCircleVertexOfApexMark hX f mark
  have hf : p.app (op ⦋0⦌) a = f := bandedGerbeVertexOfMark_fst _ f
    (eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ mark)
  have hm := relativeCircleMarkOfVertex_vertexOfApexMark hX f mark
  have liftMark {g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌}
      (ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) g) ⟶ c)
      (h : g = f) (hν : eqToHom (congrArg
        (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) h.symm) ≫ ν = mark) :
      IsCircleBanding hX B g ν := by
    subst g
    rw [eqToHom_refl, Category.id_comp] at hν
    exact hν.symm ▸ hMark
  refine ⟨⟨a, ?_⟩, hf, hm⟩
  dsimp only [circleBandedGerbes]
  rw [mem_fullSubcategory_obj_zero]
  exact liftMark (relativeCircleMarkOfVertex hX c a) hf hm

-- Left-handed counterpart of isIso_rightMappingSpaceMap_fullSubcategory_ι
-- from Chapter4.FullSubcategoryFactorization, for the comparison in 7.2.2.25.
private theorem circleFullMappingSpace {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.leftMappingSpaceMap (fullSubcategory C P).ι x y) := by
  let F := fullSubcategory C P
  let i := F.ι
  let x' := i.app (op ⦋0⦌) x
  let y' := i.app (op ⦋0⦌) y
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv T x y
  let e' := LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv T x' y'
  let m := LeanFormalizations.Quasicategories.leftMappingSpaceMap i x y
  have map_val (a : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace x y) :
      (e' (a ≫ m)).val = (e a).val ≫ i :=
    LeanFormalizations.Quasicategories.leftMappingSpaceMap_homEquiv i x y a
  constructor
  · intro a b h
    change a ≫ m = b ≫ m at h
    apply e.injective
    apply Subtype.ext
    apply (cancel_mono i).1
    rw [← map_val a, ← map_val b, h]
  · intro a
    let q := e' a
    have hRange {W : SSet.{u}} (k : W ⟶ (F : SSet.{u})) :
        Subcomplex.range (k ≫ i) ≤ F :=
      (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    have h : Subcomplex.range q.val ≤ F := by
      apply simplicialJoin_range_le_fullSubcategory P q.val
      · change Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] T ≫
          q.val) ≤ F
        rw [q.property.1, ← SSet.const_comp (X := (Δ[0] : SSet.{u})) x i]
        exact hRange (SSet.const x)
      · change Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] T ≫
          q.val) ≤ F
        rw [q.property.2, ← SSet.const_comp (X := T) y i]
        exact hRange (SSet.const y)
    let l := Subcomplex.lift q.val h
    have hl : l ≫ i = q.val := Subcomplex.lift_ι _ _
    have hx : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] T ≫ l = SSet.const x :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, q.property.1, SSet.const_comp])
    have hy : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] T ≫ l = SSet.const y :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, q.property.2, SSet.const_comp])
    refine ⟨e.symm ⟨l, hx, hy⟩, e'.injective (Subtype.ext ?_)⟩
    rw [map_val, Equiv.apply_symm_apply]
    exact hl

/-- The degree-one comparison of Lemma 7.2.2.25 computes these very mapping
spaces whenever its endpoints carry geometric marks. -/
theorem isIso_leftMappingSpaceMap_circleBandedGerbes
    (a b : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    IsIso (leftMappingSpaceMap (circleBandedGerbes hX A).ι a b) := by
  unfold circleBandedGerbes at *
  apply circleFullMappingSpace

/-- For genuine circle bandings, forgetting the banding identifies the entire
mapping space with the fixed components of the unbanded mapping space.
The equation records the map on all simplices, including over moving bases. -/
theorem exists_leftMappingSpaceCircleBandedGerbesIso
    (a b : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    let χ := relativeCircleMarkingClassifier hX
    let φ := Over.forget (HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val)
    ∃ e : leftMappingSpace a b ≅
        (LeanFormalizations.Quasicategories.componentSubcomplex
          (isFixedBandComponent 1 χ φ a.val b.val) : SSet.{u + 1}),
      e.hom ≫ (LeanFormalizations.Quasicategories.componentSubcomplex _).ι =
        leftMappingSpaceMap ((circleBandedGerbes hX A).ι ≫ pullback.fst χ (nerveMap φ)) a b := by
  intro χ φ
  let i := (circleBandedGerbes hX A).ι
  let := isIso_leftMappingSpaceMap_circleBandedGerbes hX A a b
  refine ⟨asIso (leftMappingSpaceMap i a b) ≪≫
    leftMappingSpaceBandedGerbesOverUnbandedIso 1 χ φ a.val b.val, ?_⟩
  rw [leftMappingSpaceMap_comp]
  exact (Category.assoc _ _ _).trans (congrArg (fun k ↦ leftMappingSpaceMap i a b ≫ k)
    (leftMappingSpaceBandedGerbesOverUnbandedIso_hom_ι 1 χ φ a.val b.val))

end
end
end HigherToposTheory.RelativeBandFunctor
