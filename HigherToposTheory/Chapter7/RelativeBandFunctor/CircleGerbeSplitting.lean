module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeClassifier
public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialSourceFinality
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace

/-! # Pointed circle gerbes in HTT Theorem 7.2.2.26 -/

public section

open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeMappingEquivalence
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.LowDegreeNonabelianCohomologyDim LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the given banding back at the point. Uniqueness in HTT 7.2.2.24
recovers the entire banding, including its sphere presentation. -/
private theorem exists_pointedFibre_of_banding {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ} {t K : X _⦋0⦌} (ht : IsFinal X t) (hu : IsGerbe (m + 1) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {G : GrpObj (HomotopyCategory.mk A.val)}
    (hG : grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso = G)
    (b : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    {K' : X _⦋0⦌} (e : K = K') (d : Edge t K') :
    let hq' : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K') (SSet.const A.val) :=
      by rw [← e]; exact hqK
    ∃ D : PointedSphereFibre hX m d ht (grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso),
      (gerbeBandingCastGrp hX hG
        (canonicalGerbeBandingOfPointIso hX m ht (e ▸ hu) A A_comm U_A_iso
          hq' hlimK (πK₁ := πK₁.ofEq rfl e) (by exact hK₁) hK₂ d
          D.sphere D.pullback D.iso D.isMonHom)).castBase e.symm hqK = b := by
  subst K'
  subst G
  intro hq'
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  obtain ⟨P, -, -⟩ := hX.exists_slicePullback_geometricMorphism d
  let := b.piData.cartSlice
  let := b.piData.grpObj
  let := constantSliceGrpObj hqK hlimK hK₁ hK₂
  let F := slicePullbackFibreFunctor P
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := F.monObjObj (HomotopyCategory.mk b.piData.t)
  let := F.monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁))
  let i := pullbackConstantSliceAtFinalIso ht P hqK hlimK hK₁ hK₂
  let j := F.mapIso b.iso ≪≫ i
  have hj : IsMonHom j.hom := by
    have : IsMonHom b.iso.hom := b.isMonHom
    have : IsMonHom i.hom := isMonHom_pullbackConstantSliceAtFinalIso hX ht P hqK hlimK hK₁ hK₂
    change IsMonHom (F.map b.iso.hom ≫ i.hom)
    infer_instance
  refine ⟨⟨b.piData, P, j, hj⟩, ?_⟩
  let b' := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
    d b.piData P j hj
  change b' = b
  have hpi : b.piData = b'.piData := (canonicalGerbeBandingOfPointIso_piData hX m ht hu A
    A_comm U_A_iso hqK hlimK hK₁ hK₂ d b.piData P j hj).symm
  have hi := gerbeBanding_unique_of_pointIso hX ht hu hqK hlimK hK₁ hK₂ d P b b' hpi
    (canonicalGerbeBandingOfPointIso_pullback hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
      d b.piData P j hj).symm
  clear_value b'
  cases b' with
  | mk data iso h =>
    change b.piData = data at hpi
    subst data
    change b.iso.hom = 𝟙 _ ≫ iso.hom at hi
    rw [Category.id_comp] at hi
    cases Iso.ext hi
    rfl

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.26, degree one, after obtaining a section over the source base.
The section presents the given circle marking as a pointed banding, so the
comparison of HTT 7.2.2.25 applies at the original marked endpoints. -/
theorem isWeaklyContractible_leftMappingSpace_of_circleGerbeSection
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X))
    (v w : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
    let f := p.app (op ⦋0⦌) v.val
    let g := p.app (op ⦋0⦌) w.val
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) (unbandedGerbeSliceVertex g)
    Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f) →
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) a) →
    HigherToposTheory.IsWeaklyContractible (leftMappingSpace v.val w.val) := by
  intro c p f g S Y a s ha
  let B := HomotopyCategory.objEquiv A.X
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let P := fun z : (relativeCircleMarks hX c).HomotopyCategory ↦
    IsCircleBanding hX B (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv z))
      (relativeCircleMarkOfVertex hX c (HomotopyCategory.objEquiv z))
  have hv : IsCircleBanding hX B f (relativeCircleMarkOfVertex hX c v.val) :=
    (mem_fullSubcategory_obj_zero P v.val).1 v.property
  have hw : IsCircleBanding hX B g (relativeCircleMarkOfVertex hX c w.val) :=
    (mem_fullSubcategory_obj_zero P w.val).1 w.property
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX Y
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨π, adj, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlS, pS, rS, hpS, hrS, AS, hAS,
    qf, hqf, hlf, pf, rf, hpf, hrf, bf, hμ⟩ := hv
  obtain ⟨qY, hqY, hlY, pY, rY, hpY, hrY, AY, hAY,
    qg, hqg, hlg, pg, rg, hpg, hrg, bg, hν⟩ := hw
  let α := shapeOfEdge s
  have h₀ := sourcePoint_shapeOfEdge s
  have hu : unbandedGerbeSliceVertex f = SSet.yonedaEquiv (targetPoint ≫ α) := by
    rw [show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s, SSet.yonedaEquiv_const]
  have hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) := by
    rw [sectionArrow, ← Category.assoc, show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s,
      SSet.const_comp, overcategoryArrow_unbandedGerbeSliceVertex, SSet.yonedaEquiv_const]
  have ht : IsFinal (sliceAt X S) (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [show UndercategoryMappingFiber.sourcePoint ≫ α = _ from h₀, SSet.yonedaEquiv_const]
    exact isFinal_overcategoryVertex_id S
  have hq : simplicialJoinInr _ _ ≫ qf =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const AS.val) := by
    rw [← hu]; exact hqf
  obtain ⟨D, hD⟩ := exists_pointedFibre_of_banding π.sourceTopos ht
    (isGerbe_unbandedGerbeSliceVertex hX f) AS (commGrpInverseImage π A)
    (constantSliceDiscreteIso π adj B A (Iso.refl _) hqS hlS hpS hrS AS hAS) hqf hlf hpf hrf
    (grpObjOfDiscreteIso_constantSlice_eq hX π adj B A (Iso.refl _) hqS hlS hpS hrS AS hAS)
    bf hu (edgeOfArrowShape α)
  refine isWeaklyContractible_leftMappingSpace_of_pointedCircleBanding hX f g π adj B A
    (Iso.refl _) hqS hlS hpS hrS hqY hlY hpY hrY AS hAS AY hAY α h₀ hu hf
    hq hlf (πKS₁ := pf.ofEq rfl hu) (by exact hpf) hrf D hqg hlg hpg hrg bg
    v.val w.val rfl rfl ?_ ?_ ha
  · rw [eqToHom_refl, Category.id_comp, hμ, hD]
  · rw [eqToHom_refl, Category.id_comp]
    exact hν

end HigherToposTheory.RelativeBandFunctor
