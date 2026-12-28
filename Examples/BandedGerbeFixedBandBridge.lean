module

import HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.BandedGerbeIdentityEquivalence
import all Examples.EilenbergMacLaneObjects
import all Examples.RelativeBandMappingComparison
import all Examples.BandedGerbeLemma
import all Examples.BandedGerbeMappingEquivalence
import all Examples.BandedGerbeMappingSpaces
import all Examples.CohomologyProductFunctoriality
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeLemma
import HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CastBandIdentity
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Markings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.PointedSliceFibreProducts
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic

/-!
# Coefficient transport on moving gerbes

A constant self-map of the degree-one gerbe `B(ℤ/2)` exercises the full
coefficient transport formula. The coherent gerbe square over `B(ℤ/2) ⟶ 1` also
exercises the relative circle apex classifier. A gerbe over a non-final base
also checks the marked-component agreement and the fixed-band mapping-space
equivalence.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.BandedGerbeIdentityEquivalence
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.RelativeBandMappingComparison
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.ToposCohomologyGroups
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.BandedGerbeFixedBandBridge

/-- Pull the arrow `B(ℤ/2) ⟶ 1` back to the slice over the non-final
space `B(ℤ/2)` and exhibit geometric pullback data there. -/
theorem witness_geometricPullback_B2 :
    let e := spacesEdge (toPt B2)
    ¬ IsFinal spaces.{0} xB2 ∧ ¬ IsTruncatedObject 0 xB2 ∧
      Nonempty (SliceBandPullbackData (overcategoryVertex e)
        (overcategoryVertex (Edge.id xB2)) e) := by
  exact ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2,
    ⟨sliceBandPullbackData isInfinityTopos_spaces
      (overcategoryVertex (spacesEdge (toPt B2))) (overcategoryVertex (Edge.id xB2))
      (spacesEdge (toPt B2))⟩⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the non-final degree-one gerbe `B(ℤ/2)`, the constant self-map has
nonidentity coefficient transport, computed by the sphere-cotensor map of an
edge representing that self-map. -/
theorem witness_B_Z2_nonidentity_coefficient_transport :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      hasFiniteProducts_homotopyCategory spacesTopos
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    ∃ (K : spaces.{0} _⦋0⦌) (A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌)
      (_ : GrpObj (HomotopyCategory.mk A.val))
      (q : simplicialJoin (Δ[0] : SSet.{1}) twoPoints ⟶ spaces.{0})
      (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const K) (SSet.const A.val))
      (hl : IsLimitDiagram q)
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) K)
      (p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val)
      (hp₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ q)
      (hp₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ q)
      (band : GerbeBanding spacesTopos 0 K A hq hl hp₁ hp₂)
      (e : Edge K K)
      (Q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[2] : SSet.{1}) ⟶
        (ihom (Δ[1] : SSet.{1})).obj spaces.{0})
      (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
      (hl₀ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 0))
      (hl₁ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 1))
      (hK : IsGerbe 1 K),
      let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      let β := J.map band.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
      let a := constantSliceHomEquiv spacesTopos (isNConnectiveObject_one_of_isGerbe_succ hK)
        (isTruncatedObject_zero_val A) hq hl hp₁ hp₂ hq hl hp₁ hp₂
        (inducedSliceEndOfBanding spacesTopos A hq hl hp₁ hp₂ hq hl hp₁ hp₂ band band (homMk e))
      ¬ IsFinal spaces.{0} K ∧ ¬ IsIso (homMk e) ∧ a ≠ 𝟙 _ ∧ β ≫ a =
        canonicalSphereHomotopyGroupTotalMap spacesTopos band.piData band.piData hQ hl₀ hl₁ ≫ β := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := CohomologyProductFunctoriality.discCartesianMonoidal
  let := CohomologyProductFunctoriality.discBraided
  let A_comm := CohomologyProductFunctoriality.discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  obtain ⟨u, ht, hu, q, hq, hl, p₁, p₂, hp₁, hp₂, piK, P_u, iso_u, hiso_u, hNotFinal,
    _, _, c, hc, hNotId, _⟩ := witness_spaces_B_Z2_degreeOne
  let K := SSet.yonedaEquiv (targetPoint ≫ u)
  let band := canonicalGerbeBandingOfPointIso spacesTopos 0 ht hu A A_comm U_A_iso
    hq hl hp₁ hp₂ (edgeOfArrowShape u) piK P_u iso_u hiso_u
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom c
  obtain ⟨P⟩ := nonempty_slicePullback spacesTopos.connectivityAmbient.isCartesianFibration e
  obtain ⟨Q, hQ, hlQ, hl₀, hl₁⟩ := exists_sphereCotensorArrowCone spacesTopos 1 e
  have hConn := isNConnectiveObject_one_of_isGerbe_succ hu
  refine ⟨K, A, inferInstance, q, hq, hl, p₁, p₂, hp₁, hp₂, band, e, Q, hQ, hl₀, hl₁,
    hu, hNotFinal, hc, fun h ↦ hNotId ((constantSliceEnd_eq_id_iff spacesTopos hConn
      (isTruncatedObject_zero_val A) hq hl hp₁ hp₂ _).2 h), ?_⟩
  dsimp only
  rw [Category.assoc]
  exact inducedSliceEndOfBanding_coefficient_formula spacesTopos hConn A hq hl hp₁ hp₂
    hq hl hp₁ hp₂ band band (homMk e) rfl P hQ hlQ hl₀ hl₁

/-- The relative circle classifier acts on the degree-one gerbe square over
`B(ℤ/2) ⟶ 1`, with its original coherent edge in the formula. -/
theorem witness_relativeCircleClassifier_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    let p := unbandedGerbesTarget spaces.{0} 1
    let F := functorOfMapToNerve (relativeCircleMarkingClassifier hX)
    ∃ (f g : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌) (s : Edge f g),
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) g) ∧
      eqToHom (relativeCircleMarkingClassifier_obj hX f).symm ≫ F.map (homMk s) ≫
        eqToHom (relativeCircleMarkingClassifier_obj hX g) =
          homMk (s.map (relativeCircleApexMap hX)) := by
  intro hX p F
  let gFull : (arrowClassFullSubcategory (relativeNGerbeArrows spaces.{0} 1) : SSet.{1}) _⦋0⦌ :=
    ⟨gerbeArrowB2, (mem_fullSubcategory_obj_zero _ _).2 isRelativeNGerbe_gerbeArrowB2⟩
  let g : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
    ⟨gFull, mem_unbandedGerbes_zero 1 gFull⟩
  have hg : p.app (op ⦋0⦌) g = ptVert :=
    overcategoryArrow_app_arrowEndpoint_one ptVert gerbeSliceB2
  have hp := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    (isRightFibration_unbandedGerbesTarget hX 1)).1
  obtain ⟨f, s, hf, hs, -⟩ := hp.exists_cartesian_edge
    ((spacesEdge (toPt B2)).ofEq rfl hg.symm)
  exact ⟨f, g, s, hs, hf.symm ▸ not_isFinal_xB2, hg.symm ▸ isFinal_pt,
    relativeCircleMarkingClassifier_map_edge hX s⟩

/-- On the moving gerbe square over `B(ℤ/2) ⟶ 1`, the coherent circle
limit restricts to the ambient cones of the actual limits in both slices. -/
theorem witness_relativeCircleLimitCone_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    let p := unbandedGerbesTarget spaces.{0} 1
    ∃ (f g : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌) (s : Edge f g),
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) g) ∧
      ∃ (qf : simplicialLeftCone (∂Δ[2] : SSet.{1}) ⟶ sliceAt spaces.{0} (p.app (op ⦋0⦌) f))
        (qg : simplicialLeftCone (∂Δ[2] : SSet.{1}) ⟶ sliceAt spaces.{0} (p.app (op ⦋0⦌) g)),
      IsLimitDiagram qf ∧ IsLimitDiagram qg ∧
      relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint spaces.{0} 0 =
        overcategoryAmbientCone (SSet.const (p.app (op ⦋0⦌) f)) qf ∧
      relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint spaces.{0} 1 =
        overcategoryAmbientCone (SSet.const (p.app (op ⦋0⦌) g)) qg := by
  intro hX p
  obtain ⟨f, g, s, hs, hf, hg, _⟩ := witness_relativeCircleClassifier_over_B2
  obtain ⟨qf, _, hfCone, hfLim⟩ := exists_relativeCircleLimitCone_in_slice hX f
  obtain ⟨qg, _, hgCone, hgLim⟩ := exists_relativeCircleLimitCone_in_slice hX g
  have h := relativeCircleLimitCone_onEdge_endpoints hX s
  exact ⟨f, g, s, hs, hf, hg, qf, qg, hfLim, hgLim, h.1.trans hfCone.symm, h.2.trans hgCone.symm⟩

end HigherToposTheory.Examples.BandedGerbeFixedBandBridge

/-! ## Mapping out of the non-final degree-one source -/

section

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.Examples.BandedGerbeFixedBandBridge
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.RelativeBandMappingComparison
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.BandedGerbeFixedBandBridge

private theorem witness_relativeCircleApexFactorization_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    let p := unbandedGerbesTarget spaces.{0} 1
    ∃ (f g : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌) (s : Edge f g),
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) g) ∧
      ∃ P : SlicePullback (SSet.const (p.app (op ⦋0⦌) f)) (SSet.const (p.app (op ⦋0⦌) g))
        (SSet.yonedaEquiv.symm (s.map p).edge), RelativeCircleApexFactorization hX s P := by
  intro hX p
  obtain ⟨f, g, s, hs, hf, hg, _⟩ := witness_relativeCircleLimitCone_over_B2
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (s.map p)
  exact ⟨f, g, s, hs, hf, hg, P, relativeCircleApexFactorization hX s P⟩


end HigherToposTheory.Examples.BandedGerbeFixedBandBridge

end

section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option autoImplicit false in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCircleFixedBandMappingSpaceComparison_over
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    ∀ {S Y : X _⦋0⦌} (hS : (unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀ = S)
      (hY : (unbandedGerbesTarget X 1).app (op ⦋0⦌) g₀ = Y)
      (g_slice : (sliceAt X Y) _⦋0⦌) (_ : hY ▸ unbandedGerbeSliceVertex g₀ = g_slice),
    ∀ [cartS : CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [cartY : CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu : hS ▸ unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α))
    (hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos 0 (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_pointedSliceFibreFunctor πS.sourceTopos α hα₀ Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    have hu_α : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)) := by
      subst S
      exact hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0 ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    have hqK' : simplicialJoinInr _ _ ≫ qKS =
        coprod.desc (SSet.const ((hS ▸ unbandedGerbeSliceVertex f₀))) (SSet.const A_S.val) := by
      rw [hu]; exact hqKS
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let _bK := bandK_S.castBase hu.symm hqK'
    let _p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫ sliceCoefficientProjection πS₁ πS₂
    let _p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫ sliceCoefficientProjection πY₁ πY₂
    let μ : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f₀) ⟶
        HomotopyCategory.mk A.val := by
      subst S
      exact @relativeCircleApexMarkOfBanding X _ hX f₀ _ (quasicategory_simplicialOvercategory _) cartS
        A_S _ qKS hqK' hlimKS (πKS₁.ofEq rfl hu.symm) πKS₂ (by exact hKS₁) hKS₂ _bK _p₀
    let ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) g₀) ⟶
        HomotopyCategory.mk A.val := by
      subst Y
      subst g_slice
      exact @relativeCircleApexMarkOfBanding X _ hX g₀ _ (quasicategory_simplicialOvercategory _) cartY
        A_Y _ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg _p₁
    let χ := relativeCircleMarkingClassifier hX
    let f_A := relativeCircleVertexOfApexMark hX f₀ μ
    let g_A := relativeCircleVertexOfApexMark hX g₀ ν
    let hf_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
      (bandedGerbeVertexOfMark_fst χ f₀ (eqToHom (relativeCircleMarkingClassifier_obj hX f₀) ≫ μ))).trans hf
    let hg_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
      (bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν))).trans (show (unbandedGerbesIncl X 1).app (op ⦋0⦌) g₀ =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice from by
      subst Y
      subst g_slice
      exact (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  intro S Y hS hY g_slice hg
  subst S
  subst Y
  subst g_slice
  exact canonicalCircleFixedBandMappingSpaceComparison hX f₀ g₀

end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.BandedGerbeArrowInvariance
  HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility
  HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
  HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeSliceDescent HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.ToposCohomologyGroups HigherToposTheory.UndercategoryMappingFiber
  Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint boundaryLastVertex
    exists_edge_of_homotopyCategory_hom
    isIso_toKanHomotopyCategory_map_iff_of_kan leftMappingSpace)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.BandedGerbeLemma
open HigherToposTheory.Examples.CohomologyProductFunctoriality
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Obj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples.BandedGerbeMappingEquivalence

noncomputable section

private theorem cast_overcategoryVertex_of_edge_eq {X : SSet.{u}} {a b c d : X _⦋0⦌}
    (e : Edge a b) (f : Edge c d) (h : e.edge = f.edge) (hy : b = d) :
    hy ▸ overcategoryVertex e = overcategoryVertex f := by
  have hx : a = c := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans f.src_eq)
  subst c d
  rw [Edge.ext h]

private theorem isRelativeNGerbe_of_slice_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsGerbe n (overcategoryVertex e)) :
    IsRelativeNGerbe n (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨v, rfl, rfl⟩ := e
  apply (isRelativeNGerbe_iff_isGerbe_overcategoryVertex hX n _).2
  rw [Equiv.apply_symm_apply]
  exact he

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem witness_spaces_relativeCircleFixedBandMapping :
    let hX := isInfinityTopos_spaces.{0}
    ∃ (S : spaces.{0} _⦋0⦌) (v : (sliceAt spaces.{0} S) _⦋0⦌)
      (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} S)
      (A : spaces.{0}.HomotopyCategory) (a b : (relativeCircleMarks hX A) _⦋0⦌),
      ¬ IsFinal spaces.{0} S ∧
      let χ := relativeCircleMarkingClassifier hX
      let g := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v
      ∃ (q : arrowMappingAmbient α g ⟶ leftMappingSpace
          ((bandedGerbesIncl 1 χ (Over.forget A)).app (op ⦋0⦌) a)
          ((bandedGerbesIncl 1 χ (Over.forget A)).app (op ⦋0⦌) b))
        (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
          HomotopyCategory.mk g) → Prop),
      (∀ c, isBandedPullbackSquareComponent 1 χ (Over.forget A) a b (mapπ₀ q c) ↔
        compositionSummandOfHomPred (sectionArrow α) g Q c) ∧
      HasSimplicialHomotopyInverse (bandedGerbesMappingSummandComparison hX 1 χ (Over.forget A) a b q) ∧
      ∃ e : leftMappingSpace a b ⟶ leftMappingSpace S ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) g),
        HasSimplicialHomotopyInverse e := by
  intro hX
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := discCartesianMonoidal
  let := discBraided
  let A_comm := discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  obtain ⟨u, ht, hu, qK, hqK, hlimK, πK₁, πK₂, hK₁, hK₂, piK, Pu, iso_u, hiso_u, hNotFinalK,
    _, _⟩ := witness_spaces_K_Z2_lemma_7_2_2_24 0
  let S := SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨πS, adjS, -⟩ := spacesTopos.exists_geometricMorphism_slice S
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) : (Δ[0] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) :
      (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory πS.sourceTopos _)
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌) S) :
      (Δ[0] : SSet.{1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone_ex spacesTopos S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS : A_S.val = overcategoryVertex πS₁ :=
    constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨α, ht_α, hu_α, piK_S, Pα, iso_α, hα₀, hα₁, hiso_α⟩ :=
    exists_canonicalSliceSection_and_pointIso spacesTopos πS adjS u ht hu A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ A_S hAS piK Pu iso_u hiso_u
  let K_S := SSet.yonedaEquiv (targetPoint ≫ α)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone_ex πS.sourceTopos K_S A_S.val
  have hgrp := grpObjOfDiscreteIso_constantSlice_eq spacesTopos πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ A_S hAS
  let bandK_S := gerbeBandingCastGrp πS.sourceTopos hgrp
    (canonicalGerbeBandingOfPointIso πS.sourceTopos 0 ht_α hu_α A_S
      (commGrpInverseImage πS A_comm)
      (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
  let V := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S
  let e := overVertexEdgeStruct S K_S
  have he : IsGerbe 1 (overcategoryVertex e) := by
    rw [overcategoryVertex_overVertexEdgeStruct]
    exact hu_α
  have hgel : (arrowVertexEdge V).edge = e.edge := arrowVertexEdge_overcategoryArrow K_S
  have hV : IsRelativeNGerbe 1 (arrowVertexEquiv spaces.{0} V) := by
    have hArrow := congrArg SSet.yonedaEquiv.symm ((arrowVertexEdge_edge_eq V).symm.trans hgel)
    rw [Equiv.symm_apply_apply] at hArrow
    exact hArrow.symm ▸ isRelativeNGerbe_of_slice_edge hX e he
  let fFull : (arrowClassFullSubcategory (relativeNGerbeArrows spaces.{0} 1) : SSet.{1}) _⦋0⦌ :=
    ⟨V, (mem_fullSubcategory_obj_zero _ _).2 hV⟩
  let f : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
    ⟨fFull, mem_unbandedGerbes_zero 1 fFull⟩
  have hBase : (unbandedGerbesTarget spaces.{0} 1).app (op ⦋0⦌) f = S :=
    overcategoryArrow_app_arrowEndpoint_one S K_S
  have hSlice : hBase ▸ unbandedGerbeSliceVertex f = K_S :=
    (cast_overcategoryVertex_of_edge_eq (arrowVertexEdge V) e hgel hBase).trans
      (overcategoryVertex_overVertexEdgeStruct S K_S)
  have hArr : (unbandedGerbesIncl spaces.{0} 1).app (op ⦋0⦌) f =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) := by
    change V = _
    rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]
  have h := canonicalCircleFixedBandMappingSpaceComparison_over spacesTopos f f hBase hBase K_S hSlice
    πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqS hlimS hS₁ hS₂ A_S hAS A_S hAS α hα₀ hSlice hArr
    hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α hiso_α hqKS hlimKS hKS₁ hKS₂ bandK_S
  exact ⟨S, K_S, α, HomotopyCategory.mk A.val, _, _, hNotFinalK, _, _, h.1, h.2.1, h.2.2.2⟩


end

end HigherToposTheory.Examples.BandedGerbeMappingEquivalence

end
