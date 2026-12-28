module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandingOfMarking
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMarkFromBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficientGroup
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalSliceConstantIso
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkingGroup
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import HigherToposTheory.Chapter7.BandedGerbeLemma
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

import all HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge

import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingWithMarks
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225

/-! # Local splitting of relative banded gerbes (HTT 7.2.2.26) -/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 800000 in
private theorem diagonalSection {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (v : (sliceAt X y) _⦋0⦌) (e : Edge x y)
    (he : e.edge = (overVertexEdgeStruct y v).edge)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm e.edge)) :
    Nonempty (Edge (overcategoryVertex (Edge.id x)) (P.functor.app (op ⦋0⦌) v)) := by
  have hx := e.src_eq.symm.trans ((congrArg _ he).trans (overVertexEdgeStruct y v).src_eq)
  subst x
  obtain rfl : e = overVertexEdgeStruct y v := Edge.ext he
  obtain ⟨d, hd, _⟩ := P.exists_hom_object v (𝟙 _) (𝟙 _) rfl
  rw [← overcategoryVertex_overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) v)]
  exact
    (nonempty_edge_overcategoryVertex_iff_section
      (overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) v))).2 ⟨d, hd⟩

private theorem liftToTarget {E X : SSet.{u}} {p : E ⟶ X} (hp : IsRightFibration p)
    (g : E _⦋0⦌) {x : X _⦋0⦌} (e : Edge x (p.app (op ⦋0⦌) g)) :
    ∃ (f : E _⦋0⦌) (s : Edge f g), (s.map p).edge = e.edge := by
  obtain ⟨l, hl, h, _⟩ := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    hp).1.2 (SSet.yonedaEquiv.symm e.edge) (SSet.const g) (by
      rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp])
  refine ⟨_, (Edge.mk' (SSet.yonedaEquiv l)).ofEq rfl ?_, ?_⟩
  · change E.δ 0 (SSet.yonedaEquiv l) = g
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hl, SSet.yonedaEquiv_symm_zero]
  · change p.app (op ⦋1⦌) (SSet.yonedaEquiv l) = _
    rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The original marking lifts along the gerbe's own effective epimorphism. The
underlying slice object of the lift has the section induced by the diagonal. -/
theorem exists_bandedGerbeSelfPullbackSection
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) (m : ℕ) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let U := pullback.fst χ (nerveMap φ)
    let p := bandedGerbesTarget (m + 2) χ φ
    ∀ g : (bandedGerbesPullback (m + 2) χ φ) _⦋0⦌,
      let v := unbandedGerbeSliceVertex (U.app (op ⦋0⦌) g)
      let e := overVertexEdgeStruct (p.app (op ⦋0⦌) g) v
      IsEffectiveEpimorphism e ∧
        ∃ (f : (bandedGerbesPullback (m + 2) χ φ) _⦋0⦌) (s : Edge f g),
          (s.map p).edge = e.edge ∧
          Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) f)))
            (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) f))) := by
  intro χ φ U p g v e
  have hv : IsGerbe (m + 2) (overcategoryVertex e) := by
    unfold e
    rw [overcategoryVertex_overVertexEdgeStruct]
    exact isGerbe_unbandedGerbeSliceVertex hX _
  have hc := ((isGerbe_overcategoryVertex_iff hX e _).1 hv).2
  refine ⟨(isNConnective_zero_iff e).1 (hc.mono (by exact_mod_cast Nat.zero_le (m + 2))), ?_⟩
  obtain ⟨f, s, hs⟩ := liftToTarget (isRightFibration_bandedGerbes hX ht A m) g e
  refine ⟨f, s, hs, ?_⟩
  let a := (s.map U).map (unbandedGerbesTarget X (m + 2))
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration a
  obtain ⟨d⟩ := diagonalSection v a hs P
  let : (sliceAt X (p.app (op ⦋0⦌) f)).Quasicategory := quasicategory_simplicialOvercategory _
  have := isIso_gerbeEdgeSliceMap hX (s.map U) P
  obtain ⟨r, _⟩ := exists_edge_of_homotopyCategory_hom
    (homMk d ≫ inv (gerbeEdgeSliceMap (s.map U) P))
  exact ⟨r⟩

open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeSliceDescent
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod


set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the geometric banding needed by the product comparison from a
prescribed arrow to the fixed band. Its coefficient projection recovers the
given arrow, so the comparison can retain the original marked endpoint. -/
theorem exists_gerbeBanding_of_fixedMark
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))
    (A₀ : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) (i₀ : A.X ≅ HomotopyCategory.mk A₀)
    (m : ℕ) (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let D := gerbeBandDescentData hX m f
    let S := D.band.base
    let c := finalBandObject hX ht A
    letI : GrpObj (HomotopyCategory.mk A₀.val) := grpObjOfDiscreteIso hX A₀ A.toGrp i₀
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∀ (μ : D.band ⟶ c) {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
      {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val}
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (hTr : IsTruncatedObject 0 (overcategoryVertex pS)),
    let B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨overcategoryVertex pS, (mem_fullSubcategory_obj_zero _ _).2 hTr⟩
    letI : GrpObj (HomotopyCategory.mk B.val) := constantSliceGrpObj hqS hlS hpS hrS
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S}
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      {p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
      {r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val}
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
      ∃ (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
        (unbandedGerbeSliceVertex f) B hq hl hp hr),
        fixedBandMarkCoefficientMap hX ht A i₀ μ =
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S))
            (D.markingOfBanding hq hl hp hr bnd).hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex pS)) ≫ homMk rS := by
  intro D S c μ qS hqS hlS pS rS hpS hrS hTr B q hq hl p r hp hr
  obtain ⟨s, hs, P, hσ⟩ := μ.isGroupHom
  let η := bandToSource_finalBandIso hX ht A ≪≫ (discreteObjectsInclusion X).mapIso i₀
  obtain ⟨qt, hqt, hlt⟩ := hX.connectivityAmbient.exists_isLimitDiagram (twoPoints : SSet.{u + 1})
    (coprod.desc (SSet.const t) (SSet.const A₀.val))
  obtain ⟨pt, hpt⟩ := exists_cone_edge_leg qt hqt coprod.inl (coprod.inl_desc _ _)
  obtain ⟨rt, hrt⟩ := exists_cone_edge_leg qt hqt coprod.inr (coprod.inr_desc _ _)
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX t
  let := sliceHomotopyCart hX c.base
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj ((discreteObjectsInclusion X).obj A.X) := (discreteObjectsInclusion X).grpObjObj
  let : GrpObj (HomotopyCategory.mk A₀.val) := grpObjOfDiscreteIso hX A₀ A.toGrp i₀
  let : GrpObj (HomotopyCategory.mk B.val) := constantSliceGrpObj hqS hlS hpS hrS
  let J := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let : J.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (finalProjection_categorical ht)).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts J := inferInstance
  let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let C := HomotopyCategory.mk c.sliceVertex
  let : GrpObj C := c.sliceGrpObj
  let η' : J.obj C ≅ HomotopyCategory.mk A₀.val :=
    (eqToIso (bandToSource_obj c).symm) ≪≫ η
  have hη₀ := isMonHom_finalBandCoefficientIso hX ht A
  have hη₁ := isMonHom_grpObjOfDiscreteIso hX A₀ A.toGrp i₀
  have hη : @IsMonHom _ _ _ _ _ (J.monObjObj C) (grpObjOfDiscreteIso hX A₀ A.toGrp i₀).toMonObj η'.hom := by
    simpa only [η', η, Iso.trans_hom, eqToIso.hom, Category.assoc, Functor.mapIso_hom] using
      (@isMonHom_comp' _ _ _ _ _ _ (J.monObjObj C) _ _ _ _ hη₀ hη₁)
  obtain ⟨i, hi, hProj⟩ := exists_finalSliceConstantIso hX ht hqt hlt hpt hrt η' c.sliceGrpObj hη
  let F := SSet.mapHomotopyCategory P.functor
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFunctor hX P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let θ := pullbackConstantSliceIso hX P hqt hlt hpt hrt hqS hlS hpS hrS
  let m₀ := D.band.sliceGrpObj.toMonObj
  let m₁ := (constantSliceGrpObj hqS hlS hpS hrS).toMonObj
  let m₂ := @Functor.monObjObj _ _ _ _ _ _ F _
    (HomotopyCategory.mk (overcategoryVertex pt)) (constantSliceGrpObj hqt hlt hpt hrt).toMonObj
  let m₃ := @Functor.monObjObj _ _ _ _ _ _ F _ C c.sliceGrpObj.toMonObj
  have hθ : @IsMonHom _ _ _ _ _ m₂ m₁ θ.hom :=
    isMonHom_pullbackConstantSliceIso hX P hqt hlt hpt hrt hqS hlS hpS hrS
  have hiMap : @IsMonHom _ _ _ _ _ m₃ m₂ (F.mapIso i).hom :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ F _ _ _ c.sliceGrpObj.toMonObj
      (constantSliceGrpObj hqt hlt hpt hrt).toMonObj _ hi
  let σ := sliceMapOfEdge s P
  have hσIso : IsIso σ := isIso_sliceMapOfEdge s P
  let β := asIso σ ≪≫ F.mapIso i ≪≫ θ
  have hβ : @IsMonHom _ _ _ _ _ m₀ m₁ β.hom :=
    @isMonHom_comp' _ _ _ _ _ _ m₀ m₃ m₁ _ _ hσ
      (@isMonHom_comp' _ _ _ _ _ _ m₃ m₂ m₁ _ _ hiMap hθ)
  let G := constantSliceGrpObj hqS hlS hpS hrS
  refine ⟨D.bandingOfMarking hq hl hp hr G β hβ, ?_⟩
  rw [D.markingOfBanding_bandingOfMarking hq hl hp hr G β hβ]
  let K := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hNat : K.map (F.map i.hom) ≫ homMk (P.edge (overcategoryVertex pt)) =
      homMk (P.edge c.sliceVertex) ≫ J.map i.hom := by
    obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom i.hom
    rw [← hw]
    exact (P.homMk_edge_naturality w).symm
  have hCoef : K.map θ.hom ≫ sliceCoefficientProjection pS rS =
      homMk (P.edge (overcategoryVertex pt)) ≫ sliceCoefficientProjection pt rt :=
    sliceSourceHom_pullbackConstantSliceMap_comp P pt rt hqS hlS hpS hrS
  change eqToHom (bandToSource_obj D.band).symm ≫ (bandToSource hX).map μ ≫ η.hom =
    K.map (σ ≫ F.map i.hom ≫ θ.hom) ≫ sliceCoefficientProjection pS rS
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hCoef,
    ← Category.assoc (K.map (F.map i.hom)), hNat, Category.assoc, hProj,
    ← Category.assoc (K.map σ)]
  change _ = (homotopyCategoryMap _ (sliceMapOfEdge s P) ≫ _) ≫ _
  rw [← bandToSource_map_eq_sliceMapOfEdge μ s hs P]
  simp only [η', Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeFixedBandBridge HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

open HigherToposTheory.BandedGerbeLemma72225

private theorem exists_under_component {M : SSet.{u}} [M.Quasicategory]
    (a b : ArrowShape.{u} ⟶ M) (y : (Δ[0] : SSet.{u}) ⟶ M)
    (h : UndercategoryMappingFiber.sourcePoint ≫ b = UndercategoryMappingFiber.sourcePoint ≫ a) (hy : targetPoint ≫ b = y)
    (P : π₀ (CompositionSpace a y) → Prop)
    (hs : Function.Surjective (mapπ₀ (summandPrecompositionMap a y P))) :
    ∃ c : π₀ (leftMappingSpace (sliceArrow a a rfl) (sliceArrow a b h)), P (undercategoryComponentMap a y b h hy c) := by
  subst y
  let p := summandPrecompositionMap a (targetPoint ≫ b) P
  let v := UndercategoryMappingFiber.originalPoint a b h
  let : Fibration p := fibration_summandPrecompositionMap _ _ _
  obtain ⟨c, hc⟩ := hs (π₀.mk (SSet.yonedaEquiv v))
  obtain ⟨x, hx⟩ := exists_vertex_of_mapπ₀_eq p c hc
  let z := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 _) (by
    rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]) :
    (Δ[0] : SSet.{u}) ⟶ pullback p v)
  let w := (summandFiberIso a _ P v).hom.app (op ⦋0⦌) z
  refine ⟨mapπ₀ (precompositionFiberIso a b h).hom (π₀.mk w.val), ?_⟩
  unfold undercategoryComponentMap
  rw [eqToHom_refl, Category.comp_id, ← mapπ₀_comp_apply, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]
  exact (mem_componentSubcomplex_obj_zero (fun c ↦ P (mapπ₀ (pullback.fst
    (precompositionMap a (targetPoint ≫ b)) v) c)) w.val).1 w.property

private theorem isIso_base_of_under {M X : SSet.{u}} [M.Quasicategory] [X.Quasicategory]
    (p : M ⟶ X) (S : X _⦋0⦌) (k : (Δ[0] : SSet.{u}) ⟶ M)
    {a b : (simplicialUndercategory k) _⦋0⦌} (s : Edge a b)
    (ha : (simplicialUndercategoryVertexEquiv k a).val ≫ p = SSet.const S)
    (hb : (simplicialUndercategoryVertexEquiv k b).val ≫ p = SSet.const S) :
    IsIso (homMk ((s.map (simplicialUndercategoryProjection k)).map p)) := by
  obtain ⟨x, rfl⟩ : ∃ x, k = SSet.const x :=
    ⟨SSet.yonedaEquiv k, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  have aux (v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌)
      (hv : (simplicialUndercategoryVertexEquiv _ v).val ≫ p = SSet.const S) :
      IsIso (homMk ((edgeOfUndercategoryVertex v).map p)) := by
    refine isIso_homMk_of_edge_eq (Edge.id S) _ ?_ ?_
    · change _ = p.app _ (SSet.yonedaEquiv (arrowShapeIso.inv ≫ _))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hv, SSet.comp_const, Edge.id_edge,
        ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) S, stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
    · rw [HomotopyCategory.homMk_id]; infer_instance
  have h := congrArg (homotopyCategoryMap p) (homMk_edgeOfUndercategoryVertex_comp s)
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    homotopyCategoryMap_homMk] at h
  have := aux a ha
  have := aux b hb
  have hh := congrArg (inv (homMk ((edgeOfUndercategoryVertex a).map p)) ≫ ·) h
  rw [IsIso.inv_hom_id_assoc] at hh
  rw [hh]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem exists_component_over_iso {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (α β : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hβ : UndercategoryMappingFiber.sourcePoint ≫ β = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (hg : targetPoint ≫ sectionArrow β = SSet.const g)
    (P : π₀ (arrowMappingAmbient α g) → Prop)
    (he : HasSimplicialHomotopyInverse ((LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα g)) :
    ∃ d : π₀ (arrowMappingAmbient α g), P d ∧
      IsIso ((SSet.mapHomotopyCategory (arrowEndpoint X 1)).map
        (leftMappingSpaceComponentsEquiv _ _ (mapπ₀ (arrowMappingAmbientToLeftMapping α g) d))) := by
  have h : UndercategoryMappingFiber.sourcePoint ≫ sectionArrow β =
      UndercategoryMappingFiber.sourcePoint ≫ sectionArrow α := by
    rw [sourcePoint_sectionArrow β hβ, sourcePoint_sectionArrow α hα]
  have hsur : Function.Surjective (mapπ₀ (summandPrecompositionMap (sectionArrow α) (SSet.const g) P)) := by
    intro c
    let e := (pointFiberIso (UndercategoryMappingFiber.sourcePoint ≫ sectionArrow α) (SSet.const g))
    let r := arrowMappingBaseToSourceMapping α hα g
    obtain ⟨d, hd⟩ := (bijective_mapπ₀_of_hasSimplicialHomotopyInverse he).2
      (mapπ₀ r (mapπ₀ e.inv c))
    rw [mapπ₀_comp_apply, mapπ₀_comp_apply] at hd
    have hd' := (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_arrowMappingBaseToSourceMapping α hα g)).1 hd
    refine ⟨d, ?_⟩
    unfold summandPrecompositionMap precompositionMap
    rw [mapπ₀_comp_apply, mapπ₀_comp_apply]
    change mapπ₀ e.hom (mapπ₀ (arrowPrecompositionMap α g) _) = _
    rw [hd', ← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply]
  obtain ⟨c, hc⟩ := exists_under_component (sectionArrow α) (sectionArrow β) _ h hg P hsur
  refine ⟨_, hc, ?_⟩
  let : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ sectionArrow α)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  rw [leftMappingSpaceComponentsEquiv_arrowMappingAmbientToLeftMapping,
    leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap]
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom
    (leftMappingSpaceComponentsEquiv (sliceArrow (sectionArrow α) (sectionArrow α) rfl)
      (sliceArrow (sectionArrow α) (sectionArrow β) h) c)
  have hi := isIso_base_of_under (arrowEndpoint X 1) S _
    (a := sliceArrow (sectionArrow α) (sectionArrow α) rfl)
    (b := sliceArrow (sectionArrow α) (sectionArrow β) h) s
    (by rw [sliceArrow, Equiv.apply_symm_apply]; exact sectionArrow_arrowEndpoint_one α)
    (by rw [sliceArrow, Equiv.apply_symm_apply]; exact sectionArrow_arrowEndpoint_one β)
  rw [← hs]
  simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk]
  infer_instance

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For two sections over the same base, the marked evaluation equivalence
of Lemma 7.2.2.25 supplies an equivalence of the actual marked vertices. -/
theorem nonempty_bandedGerbeIso_of_sectionEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) (m : ℕ)
    {S : X _⦋0⦌} (α β : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hβ : UndercategoryMappingFiber.sourcePoint ≫ β = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (hg : targetPoint ≫ sectionArrow β = SSet.const g)
    (a b : (bandedGerbes hX ht A m) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let J := bandedGerbesIncl (m + 2) χ φ
    ∀ (ha : J.app (op ⦋0⦌) a = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hb : J.app (op ⦋0⦌) b = g),
    let q := arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace ha.symm hb.symm)).hom
    let P := fun c ↦ isBandedPullbackSquareComponent (m + 2) χ φ a b (mapπ₀ q c)
    HasSimplicialHomotopyInverse ((LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα g) →
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  intro χ φ J ha hb q P he
  let p := bandedGerbesTarget (m + 2) χ φ
  have hp : IsRightFibration p := isRightFibration_bandedGerbes hX ht A m
  let : InnerFibration p := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    hp).1.innerFibration
  let : (bandedGerbes hX ht A m).Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨d, hd, hi⟩ := exists_component_over_iso α β hα hβ g hg P he
  obtain ⟨v, rfl⟩ := π₀.mk_surjective d
  let w : (LeanFormalizations.Quasicategories.componentSubcomplex P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨v, (mem_componentSubcomplex_obj_zero P v).2 hd⟩
  let : φ.Faithful := by unfold φ fixedBandForget; infer_instance
  let c := mapπ₀ (bandedGerbesMappingSummandComparison hX (m + 2) χ φ a b q) (π₀.mk w)
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom (leftMappingSpaceComponentsEquiv a b c)
  have hJ : homMk (s.map J) = leftMappingSpaceComponentsEquiv _ _ (mapπ₀ q (π₀.mk v)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, hs, ← leftMappingSpaceComponentsEquiv_naturality]
    unfold c J
    rw [← mapπ₀_comp_apply, bandedGerbesMappingSummandComparison_comm, mapπ₀_comp_apply]
    rfl
  have hbase : IsIso (homMk (s.map p)) := by
    change IsIso (homMk ((s.map J).map (arrowEndpoint X 1)))
    rw [← SSet.mapHomotopyCategory_map_homMk, hJ]
    unfold q
    rw [mapπ₀_comp_apply, eqToIso.hom,
      leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom ha.symm hb.symm]
    simp only [Functor.map_comp]
    infer_instance
  have := isIso_homMk_of_isRightFibration p hp s hbase
  exact ⟨asIso (homMk s)⟩

open HigherToposTheory.AbelianSheafCohomology


private theorem overArrowOfEq {B : Type (u + 1)} [Category.{u + 1} B] {b x y : B}
    (w : Over b) (hx : x = w.left) (hy : x = y) :
    ∃ ν : y ⟶ b, w = Over.mk (eqToHom hy ≫ ν) := by
  subst y x
  exact ⟨w.hom, by rw [eqToHom_refl, Category.id_comp]; rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_markOfVertex
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {c : RelativeBand hX}
    (v : (bandedGerbesPullback (m + 2) (relativeBandFunctor hX m) (Over.forget c)) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let f := (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v
    ∃ μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      classifierVertexOfMark hX m f μ = v := by
  intro χ f
  let w := ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0
  have hx : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) = w.left := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := χ) (g := nerveMap (Over.forget c))) (op ⦋0⦌)) v
    exact congrArg (fun z ↦ z.obj 0) h
  obtain ⟨μ, hμ⟩ := overArrowOfEq w hx (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
    (functorOfMapToNerve_relativeBandFunctor hX m))
  refine ⟨μ, ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact classifierVertexOfMark_fst hX m f μ
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveEquiv.injective ((bandedGerbeVertexOfMark_snd _ _ _).trans hμ.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A section, a pointed sphere fibre and the two vertex equations identifying
the actual marking with the one classified by that fibre (HTT 7.2.2.25). -/
@[expose] def HasPointedBandPresentation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    (f_A : (bandedGerbes hX ht_X A_comm m) _⦋0⦌) : Prop :=
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht_X A_comm
    ∃ f₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌,
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀
    let c₀ := finalBandObject hX ht_X A_comm
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX S
    letI := discSliceCart hX S
    letI := discSliceBraided hX S
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    ∃
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    (πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S)
    (πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val)
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu : unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α))
    (_hf : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S)
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    (πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α)))
    (πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val)
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (D : PointedSphereFibre πS.sourceTopos (m + 1) (edgeOfArrowShape α)
      (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
      (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS))),
    have hu_α : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ α)) :=
      hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos (m + 1) ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
    have hqK' : simplicialJoinInr _ _ ≫ qKS =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
      rw [hu]; exact hqKS
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    let bK := bandK_S.castBase hu.symm hqK'
    let D_f := gerbeBandDescentData hX m f₀
    let β₀ := (D_f.markingOfBanding hqK' hlimKS (p₁ := πKS₁.ofEq rfl hu.symm)
      (by exact hKS₁) hKS₂ bK).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAS)
    ∃ μ : D_f.band ⟶ c₀,
      (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A = f₀ ∧
      ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) f_A).obj 0 =
        Over.mk (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f₀))
          (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ) ∧
      fixedBandMarkCoefficientMap hX ht_X A_comm U_A_iso μ =
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) β₀ ≫
          eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫
            homMk πS₂

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_product_of_sectionArrow
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    (S : X _⦋0⦌) (β : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hβ : UndercategoryMappingFiber.sourcePoint ≫ β = SSet.const (overcategoryVertex (Edge.id S)))
    (v : (bandedGerbes hX ht_X A_comm m) _⦋0⦌)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)))
    (hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX (m + 2) A_comm)}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (hv : targetPoint ≫ sectionArrow β = SSet.const
      ((bandedGerbesIncl (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht_X A_comm)).app
        (op ⦋0⦌) v)) :
    ∃ a : (bandedGerbes hX ht_X A_comm m) _⦋0⦌,
      (bandedGerbesIncl (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht_X A_comm)).app
        (op ⦋0⦌) a = (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      HasPointedBandPresentation hX m ht_X A A_comm U_A_iso a ∧
      Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk v) := by
  let χ := relativeBandFunctor hX m
  let φ := fixedBandForget hX ht_X A_comm
  let g₀ := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) v
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
  let g_slice := unbandedGerbeSliceVertex g₀
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  have hg : targetPoint ≫ sectionArrow β = SSet.const g :=
    hv.trans (congrArg SSet.const (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm)
  obtain ⟨ν₀, hν₀⟩ := exists_markOfVertex hX m v
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX Y
  obtain ⟨πY, adjY, -⟩ := hX.exists_geometricMorphism_slice Y
  obtain ⟨qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂⟩ := exists_binaryProductCone hX Y A.val
  have hTr : IsTruncatedObject 0 (overcategoryVertex πY₁) := by
    rw [← constantSliceTruncatedVertex_val πY adjY A hqY hlimY hY₁ hY₂]
    exact (mem_fullSubcategory_obj_zero _ _).1 (constantSliceTruncatedVertex πY adjY A hqY hlimY hY₁ hY₂).property
  let A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨overcategoryVertex πY₁, (mem_fullSubcategory_obj_zero _ _).2 hTr⟩
  have hAY : A_Y.val = overcategoryVertex πY₁ := rfl
  obtain ⟨qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂⟩ :=
    exists_binaryProductCone πY.sourceTopos g_slice A_Y.val
  obtain ⟨bandg, hνg⟩ := exists_gerbeBanding_of_fixedMark hX ht_X A_comm A U_A_iso m g₀ ν₀
    hqY hlimY hY₁ hY₂ hTr hqgY hlimgY hgY₁ hgY₂
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨f₀, hS, α, hα₀, hα₁, hu, hf, ⟨D⟩⟩ :=
    exists_trivialGerbeProductBanding hX m S A A_comm U_A_iso πS adjS hqS hlimS hS₁ hS₂ A_S hAS hqK hlimK h₁ h₂
  subst S
  let : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ α)) A_S.val
  obtain ⟨μ, ν, hμ, hν, -, -, heval, -⟩ :=
    exists_canonicalFixedBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
      D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  let f_A := classifierVertexOfMark hX m f₀ μ
  let g_A := classifierVertexOfMark hX m g₀ ν
  let hf_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m f₀ μ)).trans hf
  let hg_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m g₀ ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  have hmark : ν = ν₀ := by
    apply (exists_canonicalFixedMark_forBanding hX ht_X A_comm A U_A_iso m g₀
      hqY hlimY hY₁ hY₂ A_Y hAY hqgY hlimgY hgY₁ hgY₂ bandg).unique hν
    simpa only [hAY, eqToHom_refl, Category.comp_id] using! hνg
  have hgv : g_A = v := (congrArg (classifierVertexOfMark hX m g₀) hmark).trans hν₀
  refine ⟨f_A, hf_A.trans ?_, ?_, ?_⟩
  · rw [sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · exact ⟨f₀, πS, adjS, qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂, A_S, hAS, α, hα₀, hu, hf,
      qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂, D, μ, classifierVertexOfMark_fst hX m f₀ μ,
      bandedGerbeVertexOfMark_snd _ _ _, hμ⟩
  · rw [← hgv]
    exact nonempty_bandedGerbeIso_of_sectionEvaluation hX ht_X A_comm m α β hα₀ hβ g hg
      f_A g_A hf_A hg_A heval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A section over the source base identifies the given marked gerbe with a
marked product for any chosen product cone. The pointed presentation includes
the source marking equations for the fixed-band mapping-space comparison. -/
theorem exists_markedTrivialProduct_of_section
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    (v : (bandedGerbes hX ht_X A_comm m) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht_X A_comm
    let v₀ := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) v
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) v₀
    ∀ (_s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex v₀))
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)))
    (_hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX (m + 2) A_comm)}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK),
    ∃ a : (bandedGerbes hX ht_X A_comm m) _⦋0⦌,
      (bandedGerbesIncl (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht_X A_comm)).app
        (op ⦋0⦌) a = (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      HasPointedBandPresentation hX m ht_X A A_comm U_A_iso a ∧
      Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk v) := by
  intro χ φ v₀ S s qK hqK hlimK p₁ p₂ h₁ h₂
  apply exists_product_of_sectionArrow hX m ht_X A A_comm U_A_iso S (shapeOfEdge s)
    (sourcePoint_shapeOfEdge s) v hqK hlimK h₁ h₂
  rw [sectionArrow, ← Category.assoc, targetPoint_shapeOfEdge, SSet.const_comp,
    overcategoryArrow_unbandedGerbeSliceVertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Local splitting in HTT Theorem 7.2.2.26 for degrees at least two.
The cover is the original gerbe. The edge above it retains the marking, and
the product is equivalent to its source in the banded category itself. -/
theorem exists_localGerbeSplitting
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A_comm : CommGrp (discreteObjectsCategory X))
    (g : (bandedGerbes hX ht_X A_comm m) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht_X A_comm
    let U := pullback.fst χ (nerveMap φ)
    let p := bandedGerbesTarget (m + 2) χ φ
    let e := overVertexEdgeStruct (p.app (op ⦋0⦌) g) (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) g))
    IsEffectiveEpimorphism e ∧
    ∃ (v : (bandedGerbes hX ht_X A_comm m) _⦋0⦌) (s : Edge v g),
      (s.map p).edge = e.edge ∧
      let S := p.app (op ⦋0⦌) v
      ∃ (qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
        (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S)
        (a : (bandedGerbes hX ht_X A_comm m) _⦋0⦌),
        simplicialJoinInr _ _ ≫ qK =
          coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)) ∧
        IsLimitDiagram qK ∧
        SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK ∧
        (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) a =
          (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
        HasPointedBandPresentation hX m ht_X (HomotopyCategory.objEquiv A_comm.X) A_comm (Iso.refl _) a ∧
        Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk v) := by
  intro χ φ U p e
  obtain ⟨he, v, s, hs, ⟨d⟩⟩ := exists_bandedGerbeSelfPullbackSection hX ht_X A_comm m g
  refine ⟨he, v, s, hs, ?_⟩
  let S := p.app (op ⦋0⦌) v
  obtain ⟨q, hq, hl, p₁, p₂, h₁, h₂⟩ :=
    exists_binaryProductCone hX S (abelianEMTarget hX (m + 2) A_comm)
  obtain ⟨a, ha, hm, hi⟩ := exists_markedTrivialProduct_of_section hX m ht_X
    (HomotopyCategory.objEquiv A_comm.X) A_comm (Iso.refl _) v d hq hl h₁ h₂
  exact ⟨q, p₁, a, hq, hl, h₁, ha, hm, hi⟩

end HigherToposTheory.RelativeBandFunctor
