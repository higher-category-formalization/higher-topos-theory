module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMarkFromBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource

import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection

/-! # The universal higher gerbe of HTT 7.2.2.26, printed pp. 734–735

The native relative band uses a pullback over the final object. The fixed-band classifier
uses two successive slice products. Compare their represented groups before marking the arrow.
-/

open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

set_option backward.isDefEq.respectTransparency false in
/-- Apply the loop comparison to the specified pointed object, retaining its arrow. -/
private theorem universalRelativeBand [(discreteObjectsInclusion X).Monoidal] :
    Nonempty (BandedRelativeGerbe hX ht m A (abelianEMTarget hX (m + 3) A)
      (overcategoryVertex (evaluatedEdge (abelianEMObject hX (m + 3) A).val))) := by
  let p := abelianEMObject hX (m + 3) A
  obtain ⟨C, ⟨B⟩⟩ := exists_native_bandedRelativeGerbe_of_isEilenbergMacLaneObject hX ht m p.val
    (isEilenbergMacLaneObject_abelianEMObject hX (m + 3) A)
  obtain ⟨i⟩ := nonempty_iso_band_eilenbergMacLane hX ht m p C B
  obtain ⟨e⟩ := (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX (m + 1)).nonempty_iso_app
    (nerveVertex A)
  let F := (nerveAdjunction.counit.app (Cat.of (CommGrp (discreteObjectsCategory X)))).toFunctor
  have h (v : (nerve (CommGrp (discreteObjectsCategory X))) _⦋0⦌) :
      F.obj (HomotopyCategory.mk v) = nerveEquiv v := by
    exact (congrArg (fun w ↦ F.obj (HomotopyCategory.mk w))
      (nerveEquiv.symm_apply_apply v).symm).trans (counit_obj_nerveVertex _)
  exact ⟨B.mapIso (i.symm ≪≫ (eqToIso (h _)).symm ≪≫ F.mapIso e ≪≫ eqToIso (counit_obj_nerveVertex A))⟩

section

open scoped MonObj

private theorem isoOfProjections {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) {U V : C} {Z : D} [GrpObj U] [GrpObj V] [GrpObj Z]
    (p : F.obj U ⟶ Z) (q : F.obj V ⟶ Z)
    (hp : ∀ W, Function.Bijective fun a : W ⟶ U ↦ F.map a ≫ p)
    (hq : ∀ W, Function.Bijective fun a : W ⟶ V ↦ F.map a ≫ q)
    (mp : ∀ W (a b : W ⟶ U), F.map (a * b) ≫ p = (F.map a ≫ p) * (F.map b ≫ p))
    (mq : ∀ W (a b : W ⟶ V), F.map (a * b) ≫ q = (F.map a ≫ q) * (F.map b ≫ q)) :
    ∃ e : U ≅ V, IsMonHom e.hom ∧ F.map e.hom ≫ q = p := by
  obtain ⟨f, hf⟩ := (hq U).2 p
  obtain ⟨g, hg⟩ := (hp V).2 q
  change F.map f ≫ q = p at hf
  change F.map g ≫ p = q at hg
  let e : U ≅ V :=
    ⟨f, g, (hp U).1 (by simp only [F.map_comp, Category.assoc, hg, hf, F.map_id, Category.id_comp]),
      (hq V).1 (by simp only [F.map_comp, Category.assoc, hf, hg, F.map_id, Category.id_comp])⟩
  refine ⟨e, isMonHom_of_comp_mul e fun {W} a b ↦ (hq W).1 ?_, hf⟩
  change F.map ((a * b) ≫ f) ≫ q = F.map ((a ≫ f) * (b ≫ f)) ≫ q
  rw [mq, F.map_comp, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
    Category.assoc, hf, mp]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare a sphere presentation in any positive degree with the iterated constant
group, using its represented coefficient maps on the total space. -/
private theorem geometricBanding {S : X _⦋0⦌} {g : (sliceAt X S) _⦋0⦌} :
    let A₀ := HomotopyCategory.objEquiv A.X
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let H := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)) ⋙
      SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))
    ∀ (D : SphereHomotopyGroupData (isInfinityTopos_simplicialOvercategory hX S) m g)
      (ρ : H.obj (HomotopyCategory.mk D.t) ⟶ HomotopyCategory.mk A₀.val)
      (_bij : ∀ W, Function.Bijective fun a : W ⟶ HomotopyCategory.mk D.t ↦ H.map a ≫ ρ)
      (_mul : letI := D.cartSlice
              letI := D.grpObj
              ∀ W (a b : W ⟶ HomotopyCategory.mk D.t),
                H.map (a * b) ≫ ρ = (H.map a ≫ ρ) * (H.map b ≫ ρ)),
    ∀ {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
      {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val}
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S}
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const g) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      {p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) g}
      {r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val}
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
      ∃ bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m g B hq hl hp hr,
        ∃ hd : D = bnd.piData,
          H.map (eqToHom (congrArg (fun d => HomotopyCategory.mk d.t) hd) ≫ bnd.iso.hom) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
              (sliceCoefficientProjection p r ≫ eqToHom (congrArg HomotopyCategory.mk hB)) ≫
              sliceCoefficientProjection pS rS = ρ := by
  intro A₀ H D ρ bij mul qS hqS hlS pS rS hpS hrS B hB
  rcases B with ⟨v, hv⟩
  change v = _ at hB
  subst v
  intro q hq hl p r hp hr
  let := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
  let := sliceHomotopyCart hX S
  let := constantSliceGrpObj hqS hlS hpS hrS
  let := D.cartSlice
  let := D.grpObj
  let := constantSliceGrpObj hq hl hp hr
  let π := simplicialOvercategoryProjection (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)
  let σ := simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let F := SSet.mapHomotopyCategory π
  let G := SSet.mapHomotopyCategory σ
  let P := sliceCoefficientProjection p r
  let Q := sliceCoefficientProjection pS rS
  obtain ⟨e, he, hc⟩ := isoOfProjections (F ⋙ G) (U := HomotopyCategory.mk D.t)
    (V := HomotopyCategory.mk (overcategoryVertex p)) ρ (G.map P ≫ Q) bij
    (by
      intro W
      simp only [Functor.comp_map, ← Category.assoc, ← G.map_comp]
      exact (constantSliceRepresentableEquiv hqS hlS hpS hrS (F.obj W)).bijective.comp
        (constantSliceRepresentableEquiv hq hl hp hr W).bijective)
    mul
    (by
      intro W a b
      simp only [Functor.comp_map, ← Category.assoc, ← G.map_comp]
      have h : F.map (a * b) ≫ P = (F.map a ≫ P) * (F.map b ≫ P) :=
        constantSliceGrpObj_mul_comp hq hl hp hr a b
      rw [h]
      exact constantSliceGrpObj_mul_comp hqS hlS hpS hrS _ _)
  refine ⟨⟨D,e,he⟩,rfl,?_⟩
  erw [eqToHom_refl,Category.id_comp,eqToHom_refl,Category.comp_id]
  exact hc

private def nativeSphere [(discreteObjectsInclusion X).Monoidal]
    {S : X _⦋0⦌} {g : (sliceAt X S) _⦋0⦌} (R : BandedRelativeGerbe hX ht m A S g) :
    SphereHomotopyGroupData (isInfinityTopos_simplicialOvercategory hX S) (m + 1) g :=
  letI := sliceHomotopyCart (isInfinityTopos_simplicialOvercategory hX S) g
  ⟨R.q, R.hq, R.hlim, R.t_g, R.τ, R.hτ, inferInstance, R.grpObj, R.isMonHom_τ⟩

end

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Keep the sphere and coefficient equation for the supplied relative band in 7.2.2.27. -/
private theorem markFromBand :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    ∀
    (R : BandedRelativeGerbe hX ht m A (abelianEMTarget hX (m+3) A)
      (overcategoryVertex (evaluatedEdge (abelianEMObject hX (m+3) A).val))),
    let A₀ := HomotopyCategory.objEquiv A.X
    let χ := relativeBandFunctor hX m
    let c := finalBandObject hX ht A
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌),
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      (pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S)
      (rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val)
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S)
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const g) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      (p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) g)
      (r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val)
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
      (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
        g B hq hl hp hr)
      (v : (bandedGerbesPullback (m + 2) χ (Over.forget c)) _⦋0⦌)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c),
    let D := gerbeBandDescentData hX m f
    let β := (D.markingOfBanding hq hl hp hr bnd).hom ≫ eqToHom (congrArg HomotopyCategory.mk hB)
    let coeff := homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) β ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex pS)) ≫
      homMk rS
    let μ' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ
    (bandedGerbesIncl (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      (abelianEMObject hX (m + 3) A).val ∧
    (bandedGerbesTarget (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      abelianEMTarget hX (m + 3) A ∧
    (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v = f ∧
    ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 = Over.mk μ' ∧
    fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ = coeff ∧
    (∃ (r₀ : BandedRelativeGerbe hX ht m A S g) (_ : HEq r₀ R)
        (hd : nativeSphere hX ht m A r₀ = bnd.piData),
      let H := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)) ⋙
        SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))
      H.map (eqToHom (congrArg (fun d => HomotopyCategory.mk d.t) hd) ≫ bnd.iso.hom) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (sliceCoefficientProjection p r ≫ eqToHom (congrArg HomotopyCategory.mk hB)) ≫
          sliceCoefficientProjection pS rS = homMk r₀.pA) ∧
    ∀ ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      fixedBandMarkCoefficientMap hX ht A (Iso.refl _) ν = coeff → ν = μ := by
  intro R A₀ χ c
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  obtain ⟨f, hS, hg, hf⟩ := exists_unbandedGerbeOfSlice hX R.isGerbe
  have hArrow : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f =
      (abelianEMObject hX (m + 3) A).val := by
    rw [hf]
    apply arrowVertex_ext
    rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex,
      ArrowHomotopyComparison.evaluatedEdge_edge_uncurry, arrowVertexEdge_edge_eq]
    rfl
  refine ⟨f, ?_⟩
  intro S g
  have hR : ∃ r : BandedRelativeGerbe hX ht m A S g, HEq r R := by
    have aux {Y : X _⦋0⦌} (e : S = Y) (y : (sliceAt X Y) _⦋0⦌)
        (hy : (e ▸ g : (sliceAt X Y) _⦋0⦌) = y)
        (r : BandedRelativeGerbe hX ht m A Y y) :
        ∃ r₁ : BandedRelativeGerbe hX ht m A S g, HEq r₁ r := by
      subst Y y
      exact ⟨r,HEq.rfl⟩
    exact aux hS _ hg R
  obtain ⟨r₀,hr₀⟩ := hR
  let := sliceHomotopyCart hX S
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
  obtain ⟨π, adj, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlS, pS, rS, hpS, hrS⟩ := exists_binaryProductCone hX S A₀.val
  let B := constantSliceTruncatedVertex π adj A₀ hqS hlS hpS hrS
  have hB := constantSliceTruncatedVertex_val π adj A₀ hqS hlS hpS hrS
  obtain ⟨q, hq, hl, p, r, hp, hr⟩ := exists_binaryProductCone π.sourceTopos g B.val
  let π := simplicialOvercategoryProjection (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)
  let σ := simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let := sliceHomotopyCart (isInfinityTopos_simplicialOvercategory hX S) g
  have law {U V : (sliceAt (sliceAt X S) g).HomotopyCategory} (a : U ⟶ V) :
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const g))).map a) =
        (SSet.mapHomotopyCategory (π ≫ σ)).map a := homotopyCategoryMap_comp_law π σ a
  obtain ⟨bnd,hd,he⟩ := geometricBanding hX (m + 1) A (nativeSphere hX ht m A r₀) (homMk r₀.pA)
    (by
      intro W
      simp only [Functor.comp_map, law]
      exact bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht r₀.hsA r₀.hSqA W)
    (by
      intro W a b
      simp only [Functor.comp_map, law]
      exact r₀.grpObj_mul_comp W a b) hqS hlS hpS hrS B hB hq hl hp hr
  obtain ⟨μ, hμ, unique⟩ := exists_canonicalFixedMark_forBanding hX ht A A₀ (Iso.refl _) m f
    hqS hlS hpS hrS B hB hq hl hp hr bnd
  have hv := classifierVertexOfMark_fst hX m f μ
  exact ⟨qS, hqS, hlS, pS, rS, hpS, hrS, B, hB, q, hq, hl, p, r, hp, hr, bnd,
    classifierVertexOfMark hX m f μ, μ,
    (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·) hv).trans hArrow,
    (congrArg ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) ·) hv).trans hS,
    hv, bandedGerbeVertexOfMark_snd _ _ _, hμ, ⟨r₀,hr₀,hd,he⟩, unique⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.26 (2), construction of the candidate final object for `n = m + 2`.
The marked vertex projects to the original pointed EM arrow. The two product cones and
the geometric banding are retained for Lemma 7.2.2.25. The coefficient equation uniquely
determines the marking for this presentation. -/
public theorem exists_universalGerbeMark :
    let A₀ := HomotopyCategory.objEquiv A.X
    let χ := relativeBandFunctor hX m
    let c := finalBandObject hX ht A
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌),
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      (pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S)
      (rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val)
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S)
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const g) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      (p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) g)
      (r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val)
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
      (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
        g B hq hl hp hr)
      (v : (bandedGerbesPullback (m + 2) χ (Over.forget c)) _⦋0⦌)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c),
    let D := gerbeBandDescentData hX m f
    let β := (D.markingOfBanding hq hl hp hr bnd).hom ≫ eqToHom (congrArg HomotopyCategory.mk hB)
    let coeff := homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) β ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex pS)) ≫
      homMk rS
    let μ' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ
    (bandedGerbesIncl (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      (abelianEMObject hX (m + 3) A).val ∧
    (bandedGerbesTarget (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      abelianEMTarget hX (m + 3) A ∧
    (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v = f ∧
    ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 = Over.mk μ' ∧
    fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ = coeff ∧
    ∀ ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      fixedBandMarkCoefficientMap hX ht A (Iso.refl _) ν = coeff → ν = μ := by
  intro A₀ χ c
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  obtain ⟨R⟩ := universalRelativeBand hX ht m A
  obtain ⟨f, qS, hqS, hlS, pS, rS, hpS, hrS, B, hB, q, hq, hl, p, r, hp, hr, bnd,
    v, μ, hArrow, hTarget, hv, hsnd, hμ, _, unique⟩ := markFromBand hX ht m A R
  exact ⟨f, qS, hqS, hlS, pS, rS, hpS, hrS, B, hB, q, hq, hl, p, r, hp, hr, bnd,
    v, μ, hArrow, hTarget, hv, hsnd, hμ, unique⟩

end

end HigherToposTheory.RelativeBandFunctor
