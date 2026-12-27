module

public import HigherToposTheory.Chapter5.CompactPushouts
public import HigherToposTheory.Chapter7.EtaleLocallyConstantMaps
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.SliceCounitSquares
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
    exact areHomotopic_span_of_homotopyCategoryIso hcomp.some
  have hcomparison := areHomotopic_of_isColimitDiagram_of_areHomotopic_base
    hc (q.adjunction.isColimitDiagram_comp b hcol) hbase
  refine ⟨colimitConeApex b, hB, ?_⟩
  rw [colimitConeApex_eq_app_coneApex, colimitConeApex_eq_app_coneApex, mapHomotopyCategory_obj_mk]
  exact hcomparison.nonempty_iso_app (FunctorFilteredColimits.coneApex K)

set_option backward.isDefEq.respectTransparency false in
open SliceClassification (sliceOver sliceProj) in
/-- After the two endpoints have been identified with constant objects, a map with compact
source is represented on each chart by an actual map of spaces. The comparison of constant
functors is shared by both endpoints and applies to any other object on the same chart. -/
private theorem exists_charts_of_compact_constant_arrow {Z : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u}) {x y : Z _⦋0⦌}
    (f : Edge x y) {K M : spaces.{u} _⦋0⦌} (hK : IsCompactObject.{u + 1, u} K)
    (ix : HomotopyCategory.mk x ≅ (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K))
    (iy : HomotopyCategory.mk y ≅ (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk M)) :
    let t := q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
    IsFinal Z t ∧
      ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Z)
        (p : Edge (colimitConeApex c) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
        ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
          let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
          ∃ (a : spaces.{u}.Edge K M) (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
            (qU : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
            (jU : mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory π.inverseImage ≅
              mapHomotopyCategory qU.inverseImage),
            IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage ∧
              ((mapHomotopyCategory π.inverseImage).mapIso ix ≪≫ jU.app (HomotopyCategory.mk K)).hom ≫
                (mapHomotopyCategory qU.inverseImage).map (homMk a) =
              (mapHomotopyCategory π.inverseImage).map (homMk f) ≫
                ((mapHomotopyCategory π.inverseImage).mapIso iy ≪≫ jU.app (HomotopyCategory.mk M)).hom := by
  let : Z.Quasicategory := q.sourceTopos.quasicategory_ambient
  have hG : ∃ g : Edge (q.inverseImage.app (op ⦋0⦌) K) (q.inverseImage.app (op ⦋0⦌) M),
      homMk g = ix.inv ≫ homMk f ≫ iy.hom :=
    exists_edge_of_homotopyCategory_hom (ix.inv ≫ homMk f ≫ iy.hom)
  obtain ⟨g, hg⟩ := hG
  have hg' : ix.hom ≫ homMk g = homMk f ≫ iy.hom := by
    rw [hg, Iso.hom_inv_id_assoc]
  obtain ⟨ht, I, c, p, hc, hp, hchart⟩ :=
    EtaleLocallyConstantMaps.exists_etale_charts_of_isCompactObject q K M g hK
  refine ⟨ht, I, c, p, hc, hp, fun j ↦ ?_⟩
  obtain ⟨a, π, qU, jU, hπ, hA⟩ := hchart j
  refine ⟨a, π, qU, jU, hπ, ?_⟩
  let F := mapHomotopyCategory π.inverseImage
  let G := mapHomotopyCategory qU.inverseImage
  change (F.map ix.hom ≫ jU.hom.app (HomotopyCategory.mk K)) ≫ G.map (homMk a) =
    F.map (homMk f) ≫ (F.map iy.hom ≫ jU.hom.app (HomotopyCategory.mk M))
  rw [Category.assoc, hA, ← Functor.map_comp_assoc, hg', Functor.map_comp, Category.assoc]

end

end HigherToposTheory
