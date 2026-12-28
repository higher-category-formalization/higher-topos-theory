module

public import HigherToposTheory.Chapter5.CompactPushouts
public import HigherToposTheory.Chapter7.EtaleLocallyConstantMaps
public import HigherToposTheory.Chapter7.CompactArrowChartLocality
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.PresheafRecognition

/-!
# Pushouts on an étale chart

A pair of commuting squares on the two edges of a span, sharing its source comparison, gives
a coherent comparison of the span. The colimit of the image of a compact span of spaces is
the image of its compact pushout under the same constant-object functor.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

local instance {Z : SSet.{u + 1}} [Z.Quasicategory] (U : Z _⦋0⦌) :
    (SliceClassification.sliceOver U).Quasicategory :=
  quasicategory_simplicialOvercategory (SSet.const U)

private abbrev SpanShape : SSet.{v} := Λ[2, 0]

private def spanLeg (i : Fin 2) : (Δ[1] : SSet.{v}) ⟶ SpanShape :=
  if i = 0 then horn₂₀.ι₀₁ else horn₂₀.ι₀₂

private abbrev spanRoot : SpanShape.{v} _⦋0⦌ :=
  horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

private abbrev spanTip (i : Fin 2) : SpanShape.{v} _⦋0⦌ :=
  (spanLeg i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private theorem spanLeg_zero (i : Fin 2) :
    (spanLeg.{v} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = spanRoot := by
  fin_cases i
  · rfl
  · apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl

private theorem const_spanLeg (i j : Fin 2) :
    SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm j) ≫ spanLeg i =
      SSet.const (if j = 0 then spanRoot else spanTip i) := by
  rw [SSet.const_comp]
  fin_cases j
  · change SSet.const ((spanLeg i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = SSet.const spanRoot
    rw [spanLeg_zero]
  · rfl

private def spanArrow (i : Fin 2) : Edge (spanRoot : SpanShape.{v} _⦋0⦌) (spanTip i) :=
  Edge.mk (SSet.yonedaEquiv (spanLeg i)) (by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, const_spanLeg, SSet.yonedaEquiv_symm_zero]
    rfl) (by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, const_spanLeg, SSet.yonedaEquiv_symm_zero]
    rfl)

private theorem spanArrow_map_yoneda {Z : SSet.{v}} (d : SpanShape.{v} ⟶ Z) (i : Fin 2) :
    SSet.yonedaEquiv.symm ((spanArrow i).map d).edge = spanLeg i ≫ d := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  simp [spanArrow]

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_span_of_equivalent_edges {Z : SSet.{v}} [Z.Quasicategory]
    {f g : SpanShape.{v} ⟶ Z}
    (e : ∀ k : SpanShape.{v} _⦋0⦌, Edge (f.app (op ⦋0⦌) k) (g.app (op ⦋0⦌) k))
    (he : ∀ k, IsIso (homMk (e k)))
    (hcomm : ∀ i : Fin 2, homMk ((spanArrow i).map f) ≫ homMk (e (spanTip i)) =
      homMk (e spanRoot) ≫ homMk ((spanArrow i).map g)) :
    AreHomotopic f g := by
  choose squares sides using fun i : Fin 2 ↦
    SliceClassification.exists_square_of_comp_eq ((spanArrow i).map f) (e spanRoot)
      (e (spanTip i)) ((spanArrow i).map g) (hcomm i)
  let I : SSet.{v} := Δ[1]
  have hstart : ((stdSimplex.δ (1 : Fin 2)) ▷ I) =
      snd (Δ[0] : SSet.{v}) I ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  let P := horn₂₀.isPushout.map (tensorRight I)
  have hw : ((stdSimplex.δ (1 : Fin 2)) ▷ I) ≫ squares 0 =
      ((stdSimplex.δ (1 : Fin 2)) ▷ I) ≫ squares 1 := by
    rw [hstart, Category.assoc, Category.assoc, ← (sides 0).top, ← (sides 1).top]
  let H := P.desc (squares 0) (squares 1) hw
  have hs (i : Fin 2) : (spanLeg i ▷ I) ≫ H = squares i := by
    fin_cases i
    · exact P.inl_desc _ _ _
    · exact P.inr_desc _ _ _
  have hfirst : SSet.ι₀ ≫ H = f := by
    apply horn₂₀.isPushout.hom_ext
    · change spanLeg 0 ≫ SSet.ι₀ ≫ H = spanLeg 0 ≫ f
      rw [← SSet.ι₀_comp_assoc, hs 0]
      exact (sides 0).left.symm.trans (spanArrow_map_yoneda f 0)
    · change spanLeg 1 ≫ SSet.ι₀ ≫ H = spanLeg 1 ≫ f
      rw [← SSet.ι₀_comp_assoc, hs 1]
      exact (sides 1).left.symm.trans (spanArrow_map_yoneda f 1)
  have hlast : SSet.ι₁ ≫ H = g := by
    apply horn₂₀.isPushout.hom_ext
    · change spanLeg 0 ≫ SSet.ι₁ ≫ H = spanLeg 0 ≫ g
      rw [← SSet.ι₁_comp_assoc, hs 0]
      exact (sides 0).right.symm.trans (spanArrow_map_yoneda g 0)
    · change spanLeg 1 ≫ SSet.ι₁ ≫ H = spanLeg 1 ≫ g
      rw [← SSet.ι₁_comp_assoc, hs 1]
      exact (sides 1).right.symm.trans (spanArrow_map_yoneda g 1)
  let h : SSet.Homotopy f g :=
    { h := H
      h₀ := hfirst
      h₁ := hlast
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩
        exact x.property.elim }
  refine SliceClassification.areHomotopic_of_homotopy h fun k ↦ ?_
  have atLeg (i : Fin 2) (z : Fin 2) :
      SSet.yonedaEquiv.symm
        (SliceClassification.homEdge h ((spanLeg i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm z))).edge =
        SSet.yonedaEquiv.symm (e (if z = 0 then spanRoot else spanTip i)).edge := by
    rw [SliceClassification.homEdge_yoneda]
    have hpoint : lift (SSet.const (stdSimplex.obj₀Equiv.symm z)) (𝟙 I) ≫ (spanLeg i ▷ I) =
        lift (SSet.const ((spanLeg i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm z))) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    change lift (SSet.const _) (𝟙 I) ≫ H = _
    rw [← hpoint, Category.assoc, hs]
    fin_cases z
    · exact (sides i).top.symm
    · exact (sides i).bottom.symm
  have isoLeg (i : Fin 2) (z : (Δ[1] : SSet.{v}) _⦋0⦌) :
      IsIso (homMk (SliceClassification.homEdge h ((spanLeg i).app (op ⦋0⦌) z))) := by
    let j := stdSimplex.obj₀Equiv z
    have hj : (stdSimplex.obj₀Equiv.symm j) = z := Equiv.symm_apply_apply _ _
    rw [← hj]
    have hedge := congrArg SSet.yonedaEquiv (atLeg i j)
    simp only [Equiv.apply_symm_apply] at hedge
    exact isIso_homMk_of_edge_eq _ _ hedge.symm (he (if j = 0 then spanRoot else spanTip i))
  let ev := (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)
  obtain (⟨z, rfl⟩ | ⟨z, rfl⟩) := Types.eq_or_eq_of_isPushout (horn₂₀.isPushout.map ev) k
  · exact isoLeg 0 z
  · exact isoLeg 1 z

private theorem areHomotopic_span_of_homotopyCategoryIso {Z : SSet.{v}} [Z.Quasicategory]
    {f g : SpanShape.{v} ⟶ Z} (e : mapHomotopyCategory f ≅ mapHomotopyCategory g) :
    AreHomotopic f g := by
  have h (k : SpanShape.{v} _⦋0⦌) :
      ∃ a : Edge (f.app (op ⦋0⦌) k) (g.app (op ⦋0⦌) k),
        homMk a = e.hom.app (HomotopyCategory.mk k) :=
    exists_edge_of_homotopyCategory_hom (e.hom.app (HomotopyCategory.mk k))
  choose a ha using h
  refine areHomotopic_span_of_equivalent_edges a (fun k ↦ ?_) fun i ↦ ?_
  · rw [ha]
    exact (e.app (HomotopyCategory.mk k)).isIso_hom
  · rw [ha, ha, ← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk]
    exact e.hom.naturality (homMk (spanArrow i))

private theorem exists_compact_constant_pushout_of_span_equivalence {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z) (hc : IsColimitDiagram c)
    (d : (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u})
    (hcompact : ∀ k, IsCompactObject.{u + 1, u} (d.app (op ⦋0⦌) k))
    (hcomp : AreHomotopic (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c)
      (d ≫ q.inverseImage)) :
    ∃ (C : spaces.{u} _⦋0⦌), IsCompactObject.{u + 1, u} C ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
        (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) := by
  let K : SSet.{u + 1} := Λ[2, 0]
  let : Z.Quasicategory := q.sourceTopos.quasicategory_ambient
  let : FunctorToTypes.Small.{u} K := fun o ↦
    small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app o) Subtype.val_injective
  obtain ⟨b, hb, hcol⟩ := exists_colimitDiagram_spaces d
  have hFiltered : HasSmallKappaFilteredColimits.{u + 1, 0, u} spaces.{u} Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ exists_colimitDiagram_spaces p⟩
  have hB : IsCompactObject.{u + 1, u} (colimitConeApex b) := by
    apply (isCompactObject_iff_isKappaCompactObject _).2
    refine hcol.isKappaCompactObject_pushout hFiltered fun k ↦ ?_
    rw [hb]
    exact (isCompactObject_iff_isKappaCompactObject _).1 (hcompact k)
  have hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ c)
      (simplicialRightConeDiagram.app K ≫ (b ≫ q.inverseImage)) := by
    rw [← Category.assoc, hb]
    exact hcomp
  have hcomparison := areHomotopic_of_isColimitDiagram_of_areHomotopic_base
    hc (q.adjunction.isColimitDiagram_comp b hcol) hbase
  refine ⟨colimitConeApex b, hB, ?_⟩
  rw [colimitConeApex_eq_app_coneApex, colimitConeApex_eq_app_coneApex, mapHomotopyCategory_obj_mk]
  exact hcomparison.nonempty_iso_app (FunctorFilteredColimits.coneApex K)

/-- On the same chart, a pushout of a span equivalent to the constant image of compact spaces
is the constant image of a compact space. The comparison is formed on the original span. -/
theorem exists_compact_constant_pushout_of_span_comparison {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z) (hc : IsColimitDiagram c)
    (d : (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u})
    (hcompact : ∀ k, IsCompactObject.{u + 1, u} (d.app (op ⦋0⦌) k))
    (hcomp : Nonempty
      (mapHomotopyCategory (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c) ≅
        mapHomotopyCategory (d ≫ q.inverseImage))) :
    ∃ (C : spaces.{u} _⦋0⦌), IsCompactObject.{u + 1, u} C ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
        (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) :=
  exists_compact_constant_pushout_of_span_equivalence q c hc d hcompact
    (let _ := q.sourceTopos.quasicategory_ambient
     areHomotopic_span_of_homotopyCategoryIso hcomp.some)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_constant_paired_edge {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u}) {x y z : spaces.{u} _⦋0⦌}
    (f : Edge (q.inverseImage.app (op ⦋0⦌) x) (q.inverseImage.app (op ⦋0⦌) y))
    (g : Edge (q.inverseImage.app (op ⦋0⦌) x) (q.inverseImage.app (op ⦋0⦌) z)) :
    ∃ (B : spaces.{u} _⦋0⦌) (p : HomotopyCategory.mk B ⟶ HomotopyCategory.mk y)
      (r : HomotopyCategory.mk B ⟶ HomotopyCategory.mk z)
      (a : Edge (q.inverseImage.app (op ⦋0⦌) x) (q.inverseImage.app (op ⦋0⦌) B)),
      homMk a ≫ (mapHomotopyCategory q.inverseImage).map p = homMk f ∧
      homMk a ≫ (mapHomotopyCategory q.inverseImage).map r = homMk g := by
  let : Z.Quasicategory := q.sourceTopos.quasicategory_ambient
  let F := mapHomotopyCategory q.inverseImage
  have : HasFiniteProducts spaces.{u}.HomotopyCategory := q.targetTopos.hasFiniteProducts_homotopyCategory
  have : HasFiniteProducts Z.HomotopyCategory := q.sourceTopos.hasFiniteProducts_homotopyCategory
  have : PreservesFiniteProducts F := by
    refine preservesFiniteProducts_mapHomotopyCategory _ fun J _ diagram ↦ ?_
    have : (nerve (Discrete J)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm
    obtain ⟨c, hc, hcol⟩ := q.targetTopos.connectivityAmbient.exists_isLimitDiagram _ diagram
    exact ⟨c, hc, hcol,
      (isLeftExact_iff_preservesFiniteLimitDiagrams q.targetTopos.admitsFiniteColimits_op _).1
        q.leftExact _ c hcol⟩
  let Y := HomotopyCategory.mk y
  let W := HomotopyCategory.mk z
  let _ : PreservesLimit (pair Y W) F := inferInstance
  let B := HomotopyCategory.objEquiv (Y ⨯ W)
  let e : HomotopyCategory.mk B ≅ Y ⨯ W :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply (Y ⨯ W))
  let p := e.hom ≫ Limits.prod.fst
  let r := e.hom ≫ Limits.prod.snd
  let π := PreservesLimitPair.iso F Y W
  let t₀ : F.obj (HomotopyCategory.mk x) ⟶ F.obj (Y ⨯ W) :=
    Limits.prod.lift (homMk f) (homMk g) ≫ π.inv
  have h₁ : t₀ ≫ F.map Limits.prod.fst = homMk f :=
    (Category.assoc _ _ _).trans
      ((congrArg (Limits.prod.lift (homMk f) (homMk g) ≫ ·)
        (PreservesLimitPair.iso_inv_fst F Y W)).trans (Limits.prod.lift_fst (homMk f) (homMk g)))
  have h₂ : t₀ ≫ F.map Limits.prod.snd = homMk g :=
    (Category.assoc _ _ _).trans
      ((congrArg (Limits.prod.lift (homMk f) (homMk g) ≫ ·)
        (PreservesLimitPair.iso_inv_snd F Y W)).trans (Limits.prod.lift_snd (homMk f) (homMk g)))
  let t : F.obj (HomotopyCategory.mk x) ⟶ F.obj (HomotopyCategory.mk B) :=
    t₀ ≫ F.map e.inv
  have ht₁ : t ≫ F.map p = homMk f := by
    change (t₀ ≫ F.map e.inv) ≫ F.map (e.hom ≫ Limits.prod.fst) = homMk f
    rw [Category.assoc, Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      F.map_id, Category.id_comp]
    exact h₁
  have ht₂ : t ≫ F.map r = homMk g := by
    change (t₀ ≫ F.map e.inv) ≫ F.map (e.hom ≫ Limits.prod.snd) = homMk g
    rw [Category.assoc, Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      F.map_id, Category.id_comp]
    exact h₂
  have he : ∃ a : Edge (q.inverseImage.app (op ⦋0⦌) x) (q.inverseImage.app (op ⦋0⦌) B),
      homMk a = t := exists_edge_of_homotopyCategory_hom t
  obtain ⟨a, ha⟩ := he
  exact ⟨B, p, r, a, by rw [ha]; exact ht₁, by rw [ha]; exact ht₂⟩

private theorem edgeMap_at_zero {X : SSet.{v}} {x y : X _⦋0⦌} (f : Edge x y) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h := congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

private theorem edgeMap_at_one {X : SSet.{v}} {x y : X _⦋0⦌} (f : Edge x y) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h := congrArg SSet.yonedaEquiv f.δ_zero_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_span_of_edges {X : SSet.{v}} (k : SpanShape.{v} _⦋0⦌ → X _⦋0⦌)
    (a : ∀ i : Fin 2, Edge (k spanRoot) (k (spanTip i))) :
    ∃ (d : SpanShape.{v} ⟶ X) (h : ∀ j, d.app (op ⦋0⦌) j = k j),
      ∀ i, (spanArrow i).map d = (a i).ofEq (h spanRoot).symm (h (spanTip i)).symm := by
  let d := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm (a 0).edge)
    (SSet.yonedaEquiv.symm (a 1).edge)
    ((a 0).δ_one_yonedaEquiv_symm.trans (a 1).δ_one_yonedaEquiv_symm.symm)
  have hd (i : Fin 2) : spanLeg i ≫ d = SSet.yonedaEquiv.symm (a i).edge := by
    fin_cases i
    · exact horn₂₀.isPushout.inl_desc _ _ _
    · exact horn₂₀.isPushout.inr_desc _ _ _
  have hd' (i : Fin 2) (z : (Δ[1] : SSet.{v}) _⦋0⦌) :
      d.app (op ⦋0⦌) ((spanLeg i).app (op ⦋0⦌) z) = k ((spanLeg i).app (op ⦋0⦌) z) := by
    change (spanLeg i ≫ d).app (op ⦋0⦌) z = _
    rw [hd, ← Equiv.symm_apply_apply stdSimplex.obj₀Equiv z]
    generalize stdSimplex.obj₀Equiv z = j
    fin_cases j
    · change (SSet.yonedaEquiv.symm (a i).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = k ((spanLeg i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [edgeMap_at_zero, spanLeg_zero]
    · exact edgeMap_at_one (a i)
  have hk (z : SpanShape.{v} _⦋0⦌) : d.app (op ⦋0⦌) z = k z := by
    let ev := (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)
    obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := Types.eq_or_eq_of_isPushout (horn₂₀.isPushout.map ev) z
    · exact hd' 0 w
    · exact hd' 1 w
  refine ⟨d, hk, fun i ↦ ?_⟩
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [spanArrow_map_yoneda, hd]
  rfl

private theorem homMk_of_castEdge {X : SSet.{v}} {x y x' y' : X _⦋0⦌}
    (f : Edge x y) (h : x = x') (k : y = y') :
    homMk (f.ofEq h k) = eqToHom (congrArg HomotopyCategory.mk h.symm) ≫
      homMk f ≫ eqToHom (congrArg HomotopyCategory.mk k) := by
  subst h k
  rw [show f.ofEq rfl rfl = f from Edge.ext rfl]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compact_constant_pushout_of_span_edges {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z) (hc : IsColimitDiagram c)
    (k : SpanShape.{u + 1} _⦋0⦌ → spaces.{u} _⦋0⦌)
    (hcompact : ∀ j, IsCompactObject.{u + 1, u} (k j))
    (a : ∀ i : Fin 2, Edge (k spanRoot) (k (spanTip i)))
    (e : ∀ j, HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌) j) ≅
          (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk (k j)))
    (hcomm : ∀ i : Fin 2,
      homMk ((spanArrow i).map (simplicialRightConeDiagram.app _ ≫ c)) ≫ (e (spanTip i)).hom =
        (e spanRoot).hom ≫ (mapHomotopyCategory q.inverseImage).map (homMk (a i))) :
    ∃ (C : spaces.{u} _⦋0⦌), IsCompactObject.{u + 1, u} C ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
        (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) := by
  let : Z.Quasicategory := q.sourceTopos.quasicategory_ambient
  let f := simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c
  let F := mapHomotopyCategory q.inverseImage
  obtain ⟨d, hd, hArrow⟩ := exists_span_of_edges k a
  apply exists_compact_constant_pushout_of_span_equivalence q c hc d
    (fun j ↦ (hd j).symm ▸ hcompact j)
  let i (j : SpanShape.{u + 1} _⦋0⦌) : HomotopyCategory.mk (f.app (op ⦋0⦌) j) ≅
      HomotopyCategory.mk ((d ≫ q.inverseImage).app (op ⦋0⦌) j) :=
    e j ≪≫ F.mapIso (eqToIso (congrArg HomotopyCategory.mk (hd j).symm)) ≪≫
      eqToIso (mapHomotopyCategory_obj_mk q.inverseImage (d.app (op ⦋0⦌) j))
  have hi (j : SpanShape.{u + 1} _⦋0⦌) :
      ∃ b : Edge (f.app (op ⦋0⦌) j) ((d ≫ q.inverseImage).app (op ⦋0⦌) j),
        homMk b = (i j).hom := exists_edge_of_homotopyCategory_hom (i j).hom
  choose b hb using hi
  refine areHomotopic_span_of_equivalent_edges b (fun j ↦ by rw [hb]; infer_instance) fun j ↦ ?_
  rw [hb, hb]
  let m := (spanArrow j).map d
  have hm : homMk ((spanArrow j).map (d ≫ q.inverseImage)) =
      homMk (m.map q.inverseImage) := by
    exact congrArg homMk (Edge.ext rfl)
  have hm' : eqToHom (mapHomotopyCategory_obj_mk q.inverseImage (d.app (op ⦋0⦌) spanRoot)) ≫
        homMk (m.map q.inverseImage) =
      F.map (homMk m) ≫
        eqToHom (mapHomotopyCategory_obj_mk q.inverseImage (d.app (op ⦋0⦌) (spanTip j))) := by
    rw [mapHomotopyCategory_map_homMk]
    simp
  have hcomm' : homMk ((spanArrow j).map f) ≫ (e (spanTip j)).hom =
      (e spanRoot).hom ≫ F.map (homMk (a j)) := hcomm j
  rw [hm]
  simp only [i, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc (homMk ((spanArrow j).map f)) (e (spanTip j)).hom,
    hcomm', Category.assoc, hm']
  have hm'' : m = (a j).ofEq (hd spanRoot).symm (hd (spanTip j)).symm := hArrow j
  rw [hm'']
  have hcancel :
      eqToHom (congrArg HomotopyCategory.mk (hd spanRoot).symm) ≫
          homMk ((a j).ofEq (hd spanRoot).symm (hd (spanTip j)).symm) =
        homMk (a j) ≫ eqToHom (congrArg HomotopyCategory.mk (hd (spanTip j)).symm) := by
    rw [homMk_of_castEdge, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [← Functor.map_comp_assoc, hcancel]

open SliceClassification (sliceOver sliceProj) in
set_option backward.isDefEq.respectTransparency false in
private theorem isEtaleLocallyConstantCompact_of_constant_corners {Z : SSet.{u + 1}} [Z.Quasicategory]
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z) (hc : IsColimitDiagram c)
    (k : SpanShape.{u + 1} _⦋0⦌ → spaces.{u} _⦋0⦌)
    (hcompact : ∀ j, IsCompactObject.{u + 1, u} (k j))
    (e : ∀ j, HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) j) ≅
      (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk (k j))) :
    IsEtaleLocallyConstantCompact (colimitConeApex c) := by
  let d := simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c
  let Q := mapHomotopyCategory q.inverseImage
  have transport (i : Fin 2) :
      ∃ f : Edge (q.inverseImage.app (op ⦋0⦌) (k spanRoot))
        (q.inverseImage.app (op ⦋0⦌) (k (spanTip i))),
        homMk f = (e spanRoot).inv ≫ homMk ((spanArrow i).map d) ≫ (e (spanTip i)).hom :=
    exists_edge_of_homotopyCategory_hom
      ((e spanRoot).inv ≫ homMk ((spanArrow i).map d) ≫ (e (spanTip i)).hom)
  choose f hf using transport
  have hF (i : Fin 2) : (e spanRoot).hom ≫ homMk (f i) =
      homMk ((spanArrow i).map d) ≫ (e (spanTip i)).hom := by
    rw [hf, Iso.hom_inv_id_assoc]
  obtain ⟨B, p, r, b, hp, hr⟩ := exists_constant_paired_edge q (f 0) (f 1)
  let proj (i : Fin 2) : HomotopyCategory.mk B ⟶ HomotopyCategory.mk (k (spanTip i)) :=
    Fin.cases p (fun _ ↦ r) i
  have hproj (i : Fin 2) : homMk b ≫ Q.map (proj i) = homMk (f i) := by
    fin_cases i
    · exact hp
    · exact hr
  obtain ⟨ht, I, cover, a, hcover, ha, hcharts⟩ :=
    EtaleLocallyConstantMaps.exists_etale_charts_of_isCompactObject q (k spanRoot) B b
      (hcompact spanRoot)
  let J := nerve (Discrete (ULift.{u + 1} I))
  let : FunctorToTypes.Small.{u} J := by
    intro n
    exact small_of_injective (f := fun s : J.obj n ↦ (s.obj 0).as)
      (fun s t h ↦ CategoryTheory.Functor.ext
        (fun j ↦ Discrete.ext ((Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le j)))).symm.trans
          (h.trans (Discrete.eq_of_hom (t.map (homOfLE (Fin.zero_le j)))))))
        (fun _ _ _ ↦ Subsingleton.elim _ _))
  refine IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover q.sourceTopos
    cover hcover ht a ha fun j ↦ ?_
  obtain ⟨bU, π, qU, iπ, hπ, hbU⟩ := hcharts j
  refine ⟨π, hπ, ?_⟩
  let F := mapHomotopyCategory π.inverseImage
  let G := mapHomotopyCategory qU.inverseImage
  let c' := c ≫ π.inverseImage
  let U := (simplicialJoinInl J Δ[0] ≫ cover).app (op ⦋0⦌) j
  let : (sliceOver U).Quasicategory := π.sourceTopos.quasicategory_ambient
  let i (k' : SpanShape.{u + 1} _⦋0⦌) :
      HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ c').app (op ⦋0⦌) k') ≅
        G.obj (HomotopyCategory.mk (k k')) :=
    (eqToIso (mapHomotopyCategory_obj_mk π.inverseImage (d.app (op ⦋0⦌) k'))).symm ≪≫
      F.mapIso (e k') ≪≫ iπ.app (HomotopyCategory.mk (k k'))
  have hA (j : Fin 2) : ∃ b' : Edge (k spanRoot) (k (spanTip j)),
      homMk b' = homMk bU ≫ proj j := exists_edge_of_homotopyCategory_hom (homMk bU ≫ proj j)
  choose b' hb' using hA
  have hcol : IsColimitDiagram c' := π.adjunction.isColimitDiagram_comp c hc
  have hComparison (j : Fin 2) :
      homMk ((spanArrow j).map (simplicialRightConeDiagram.app _ ≫ c')) ≫ (i (spanTip j)).hom =
        (i spanRoot).hom ≫ G.map (homMk (b' j)) := by
    let m := (spanArrow j).map d
    have hmap : homMk ((spanArrow j).map (simplicialRightConeDiagram.app _ ≫ c')) =
        homMk (m.map π.inverseImage) := by
      exact congrArg homMk (Edge.ext rfl)
    have hn :
        F.map (Q.map (proj j)) ≫ (iπ.app (HomotopyCategory.mk (k (spanTip j)))).hom =
          (iπ.app (HomotopyCategory.mk B)).hom ≫ G.map (proj j) :=
      iπ.hom.naturality (proj j)
    have hbU' : (iπ.app (HomotopyCategory.mk (k spanRoot))).hom ≫ G.map (homMk bU) =
        F.map (homMk b) ≫ (iπ.app (HomotopyCategory.mk B)).hom := hbU
    rw [hmap, hb']
    simp only [i, Iso.trans_hom, Iso.symm_hom, eqToIso.inv, Functor.mapIso_hom, Category.assoc]
    have hM : homMk (m.map π.inverseImage) ≫
          eqToHom ((mapHomotopyCategory_obj_mk π.inverseImage (d.app (op ⦋0⦌) (spanTip j))).symm) =
        eqToHom ((mapHomotopyCategory_obj_mk π.inverseImage (d.app (op ⦋0⦌) spanRoot)).symm) ≫
          F.map (homMk m) := by
      rw [mapHomotopyCategory_map_homMk]
      simp
    rw [← Category.assoc (homMk (m.map π.inverseImage)), hM, Category.assoc,
      ← Functor.map_comp_assoc, ← hF, Functor.map_comp,
      Category.assoc, ← hproj, Functor.map_comp, Category.assoc, hn, ← Category.assoc
      (F.map (homMk b)), ← hbU', Category.assoc, ← G.map_comp]
  obtain ⟨C, hC, ⟨iC⟩⟩ :=
    exists_compact_constant_pushout_of_span_edges qU c' hcol k hcompact b' i hComparison
  have hApex : colimitConeApex c' = π.inverseImage.app (op ⦋0⦌) (colimitConeApex c) := by
    unfold colimitConeApex
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact hApex ▸ (IsEtaleLocallyConstantCompact.of_constant qU hC).of_iso ⟨iC.symm⟩

private def CompactConstantValue {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u}) (x : Z _⦋0⦌) : Prop :=
  ∃ C : spaces.{u} _⦋0⦌, IsCompactObject.{u + 1, u} C ∧
    Nonempty (HomotopyCategory.mk x ≅
      (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C))

set_option backward.isDefEq.respectTransparency false in
private theorem compactConstantValue_inverseImage {Z Z' : SSet.{u + 1}}
    (π : GeometricMorphism.{u, u + 1} Z' Z)
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (q' : GeometricMorphism.{u, u + 1} Z' spaces.{u}) (x : Z _⦋0⦌)
    (hx : CompactConstantValue q x) :
    CompactConstantValue q' (π.inverseImage.app (op ⦋0⦌) x) := by
  obtain ⟨C, hC, ⟨i⟩⟩ := hx
  let : Z'.Quasicategory := π.sourceTopos.quasicategory_ambient
  obtain ⟨j⟩ := EtaleLocallyConstantMaps.nonempty_natIso_of_areHomotopic
    (areHomotopic_inverseImage_to_spaces (π.comp q) q')
  let G := mapHomotopyCategory π.inverseImage
  let y := HomotopyCategory.mk C
  have hcomp : mapHomotopyCategory (π.comp q).inverseImage =
      mapHomotopyCategory q.inverseImage ⋙ G :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q.inverseImage π.inverseImage)
  exact ⟨C, hC, ⟨(eqToIso (mapHomotopyCategory_obj_mk π.inverseImage x)).symm ≪≫
    G.mapIso i ≪≫ eqToIso (congrArg (fun F ↦ F.obj y) hcomp.symm) ≪≫ j.app y⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeApex_map {K Z Z' : SSet.{v}}
    (c : simplicialRightCone K ⟶ Z) (F : Z ⟶ Z') :
    colimitConeApex (c ≫ F) = F.app (op ⦋0⦌) (colimitConeApex c) := by
  unfold colimitConeApex
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

open SliceClassification (sliceOver sliceProj) in
set_option backward.isDefEq.respectTransparency false in
private theorem isEtaleLocallyConstantCompact_pushout_aux
    (remaining : List (SpanShape.{u + 1} _⦋0⦌)) :
    ∀ {Z : SSet.{u + 1}} [Z.Quasicategory]
      (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
      (c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z), IsColimitDiagram c →
      (∀ j ∈ remaining, IsEtaleLocallyConstantCompact
        ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) j)) →
      (∀ j ∉ remaining, CompactConstantValue q
        ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) j)) →
      IsEtaleLocallyConstantCompact (colimitConeApex c) := by
  induction remaining with
  | nil =>
    intro Z _ q c hc _ h
    have hv (j : SpanShape.{u + 1} _⦋0⦌) := h j List.not_mem_nil
    choose k hK i using hv
    exact isEtaleLocallyConstantCompact_of_constant_corners q c hc k hK (fun j ↦ (i j).some)
  | cons j tail ih =>
    intro Z _ q c hc hl hconst
    let d := simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c
    have hJ := hl j List.mem_cons_self
    simp only [IsEtaleLocallyConstantCompact] at hJ
    obtain ⟨K, hs, cover, hcover, t, ht, p, hp, hcharts⟩ := hJ
    let : FunctorToTypes.Small.{u} K := hs
    have hapex : colimitConeApex cover = cover.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cover) = _
      rw [SSet.yonedaEquiv_comp]
      rfl
    let p' := p.ofEq hapex.symm rfl
    have hp' : IsEffectiveEpimorphism p' := by
      have edgeTransport {x x' y : Z _⦋0⦌} (h : x = x') (f : Edge x y)
          (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism (f.ofEq h rfl) := by
        subst h
        rwa [show f.ofEq rfl rfl = f from Edge.ext rfl]
      exact edgeTransport hapex.symm p hp
    refine IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover q.sourceTopos
      cover hcover ht p' hp' fun i ↦ ?_
    obtain ⟨π, hπ, q', C, hC, ⟨jC⟩⟩ := hcharts i
    refine ⟨π, hπ, ?_⟩
    rw [← colimitConeApex_map c π.inverseImage]
    refine ih q' (c ≫ π.inverseImage) (π.adjunction.isColimitDiagram_comp c hc) ?_ ?_
    · intro k hk
      have hk' := hl k (List.mem_cons_of_mem j hk)
      have h := hk'.of_geometricMorphism π
      apply (congrArg IsEtaleLocallyConstantCompact ?_).mp h
      rw [← Category.assoc]
      rfl
    · intro k hk
      by_cases he : k = j
      · subst k
        refine ⟨C, hC, ?_⟩
        rw [← Category.assoc]
        exact ⟨(eqToIso (mapHomotopyCategory_obj_mk π.inverseImage (d.app (op ⦋0⦌) j))).symm ≪≫
          jC⟩
      · have h := hconst k (by simpa only [List.mem_cons, not_or] using And.intro he hk)
        have hh := compactConstantValue_inverseImage π q q' (d.app (op ⦋0⦌) k) h
        apply (congrArg (CompactConstantValue q') ?_).mp hh
        rw [← Category.assoc]
        rfl

/-- A pushout of étale-locally constant compact objects is étale-locally constant compact.
The span, its two arrows and the colimit are the original ones in the ambient ∞-topos. -/
theorem IsColimitDiagram.isEtaleLocallyConstantCompact_pushout
    {Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{u, u + 1} Z)
    {c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Z} (hc : IsColimitDiagram c)
    (hcompact : ∀ k, IsEtaleLocallyConstantCompact
      ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌) k)) :
    IsEtaleLocallyConstantCompact (colimitConeApex c) := by
  classical
  obtain ⟨q⟩ := hZ.nonempty_geometricMorphism_to_spaces
  let : Fintype (SpanShape.{u + 1} _⦋0⦌) := Fintype.ofFinite _
  let all : List (SpanShape.{u + 1} _⦋0⦌) := Finset.univ.toList
  refine isEtaleLocallyConstantCompact_pushout_aux all q c hc (fun j _ ↦ hcompact j) fun j hj ↦ ?_
  exact (hj (by simp [all])).elim

/-- Every span in the literal fixed-target compact comma fiber has a pushout in that fiber.
The original span and its target are retained. -/
theorem exists_compactCommaFiberPushout {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌)
    (d : (Λ[2, 0] : SSet.{u + 1}) ⟶
      pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) :
    ∃ l, simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ l = d ∧
      IsColimitDiagram l := by
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun o ↦
    small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app o) Subtype.val_injective
  refine exists_compactCommaFiberColimit_of_closed hY U F (fun c hc hcompact ↦ ?_) d
  have h := hc.isEtaleLocallyConstantCompact_pushout
    (isInfinityTopos_simplicialOvercategory hY U) hcompact
  have hApex : colimitConeApex c = c.app (op ⦋0⦌)
      (simplicialRightConeVertex (Λ[2, 0] : SSet.{u + 1})) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c) = _
    rw [SSet.yonedaEquiv_comp]
    rfl
  exact hApex ▸ h

end

end HigherToposTheory
