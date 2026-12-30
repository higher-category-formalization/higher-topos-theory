module

public import HigherToposTheory.Chapter7.CartesianSectionsBaseChange

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.CompactCommaFiniteColimits
import HigherToposTheory.Chapter7.CompactCommaReindexing
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter7.SkyscraperSheaves
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# A moving compact arrow in spaces

The four-point space over the point has a compact constant value. Pulling it
back to the empty space changes its domain and retains its map to the
three-point space. The source colimit has this three-point space as its apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification (sliceOne sliceOver sliceProj)
open HigherToposTheory.PointwiseKanExtension (strictSectionVertexEquiv)
open LeanFormalizations.Quasicategories (arrowEndpoint sectionSpace sectionSpacePostcompose)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

abbrev Y : SSet.{1} := spaces.{0}
abbrev A : Y _⦋0⦌ := spaces.ofKan (discreteKan (Fin 4))
abbrev U : Y _⦋0⦌ := spaces.ofKan (discreteKan (Fin 1))
abbrev V : Y _⦋0⦌ := spaces.ofKan (discreteKan PEmpty)
abbrev F : Y _⦋0⦌ := spaces.ofKan (discreteKan (Fin 3))
abbrev L := etaleLocallyConstantCompactArrows Y

def arrow : Y.Edge A U :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (fun _ : Fin 4 ↦ (0 : Fin 1))))

def testArrow : Y.Edge A F :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (fun i : Fin 4 ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)))

def baseChange : (Δ[1] : SSet.{1}) ⟶ Y :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom
    (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))).edge

/-- The visible nonidentity arrow from the four-point space to the point belongs to the class. -/
theorem arrow_mem : SSet.yonedaEquiv.symm arrow.edge ∈ L := by
  have := quasicategory_simplicialOvercategory (SSet.const (X := Δ[0]) U)
  rw [mem_etaleLocallyConstantCompactArrows_iff]
  obtain ⟨π, hπ, hTriv, -, -, -⟩ := EtaleSliceFibration.exists_etaleEquivalence_sliceOverFinal
    isInfinityTopos_spaces (isFinal_ofKan_discreteKan (Fin 1))
  have he : categoricalEquivalences (sliceProj U) := by
    rw [hπ, trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact categoricalEquivalence_of_rlp_monomorphisms hTriv
  apply (IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces U) isInfinityTopos_spaces
    he (overcategoryVertex arrow)).2
  rw [simplicialOvercategoryProjection_overcategoryVertex]
  have h := IsEtaleLocallyConstantCompact.of_constant (identityGeometricMorphism
    isInfinityTopos_spaces) (isCompactObject_of_finite_discreteKan (Fin 4))
  rwa [identityGeometricMorphism_inverseImage] at h

-- The actual four-point arrow gives a compact slice vertex and an effective cover.
example :
    overcategoryVertex arrow ∈ (compactSliceSubcategory U).obj (op ⦋0⦌) ∧
      ∃ (K : SSet.{1}) (c : simplicialRightCone K ⟶ sliceOver U)
        (t : (sliceOver U) _⦋0⦌)
        (e : (sliceOver U).Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism e := by
  have := quasicategory_simplicialOvercategory (SSet.const (X := Δ[0]) U)
  have hx := (mem_etaleLocallyConstantCompactArrows_iff arrow).mp arrow_mem
  obtain ⟨K, _, c, hc, t, _, e, he, _⟩ := (isEtaleLocallyConstantCompact_iff _).mp hx
  exact ⟨(mem_compactSliceSubcategory_obj_zero_iff _).mpr hx, K, c, t, e, hc, he⟩

private def yArrow : (Δ[0] : SSet.{1}) ⟶ arrowClassFullSubcategory L := by
  let q := (overcategoryArrow (SSet.const U)).app (op ⦋0⦌) (overcategoryVertex arrow)
  refine SSet.const ⟨q, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩
  change arrowVertexEquiv Y q ∈ L
  have h : arrowVertexEquiv Y q = SSet.yonedaEquiv.symm arrow.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    exact (arrowVertexEdge_overcategoryArrow (overcategoryVertex arrow)).trans
      (overVertexEdgeStruct_overcategoryVertex arrow)
  rw [h]
  exact arrow_mem

private theorem yArrow_ι : yArrow ≫ (arrowClassFullSubcategory L).ι =
    SSet.const (overcategoryVertex arrow) ≫ overcategoryArrow (SSet.const U) := by
  simp only [yArrow, SSet.const_comp]
  rfl

def y : (Δ[0] : SSet.{1}) ⟶ compactArrowPointComma Y F :=
  pullback.lift yArrow (SSet.const (overcategoryVertex testArrow)) (by
    rw [← Category.assoc, yArrow_ι, Category.assoc, overcategoryArrow_source,
      SSet.const_comp, SSet.const_comp]
    rw [simplicialOvercategoryProjection_overcategoryVertex,
      simplicialOvercategoryProjection_overcategoryVertex])

set_option backward.isDefEq.respectTransparency false in
private theorem y_base : y ≫ compactArrowPointCommaBase Y F = SSet.const U := by
  have hy : y ≫ indexedArrowPointCommaArrow L F = yArrow := pullback.lift_fst _ _ _
  have ha : yArrow ≫ arrowClassTarget L = SSet.const U := by
    change yArrow ≫ (arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 1 = _
    rw [← Category.assoc, yArrow_ι, Category.assoc]
    dsimp only [overcategoryArrow]
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  change y ≫ indexedArrowPointCommaArrow L F ≫ arrowClassTarget L = _
  rw [← Category.assoc, hy, ha]

private theorem y_slice : y ≫ compactArrowPointCommaSlice Y F =
    SSet.const (overcategoryVertex testArrow) :=
  pullback.lift_snd _ _ _

/-- Cartesian transport to the empty base changes the domain and keeps the displayed
arrow to the original three-point space as the target of the slice edge. -/
theorem moving_cartesian_transport :
    ∃ e : (Δ[1] : SSet.{1}) ⟶ compactArrowPointComma Y F,
      stdSimplex.δ (0 : Fin 2) ≫ e = y ∧
      e ≫ compactArrowPointCommaBase Y F = baseChange ∧
      IsCartesianEdge (compactArrowPointCommaBase Y F) e ∧
      IsPullbackSquare (uncurry (e ≫ compactArrowPointCommaEval Y F)) ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ≠ A ∧
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ compactArrowPointCommaSlice Y F =
        SSet.const (overcategoryVertex testArrow) := by
  have hCart := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  have hbase : y ≫ compactArrowPointCommaBase Y F = stdSimplex.δ (0 : Fin 2) ≫ baseChange := by
    rw [y_base, baseChange, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq,
      SSet.yonedaEquiv_symm_zero]
    rfl
  obtain ⟨e, ht, hb, he⟩ := hCart.2 baseChange y hbase
  refine ⟨e, ht, hb, he,
    isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge isInfinityTopos_spaces F he,
    ?_, ?_⟩
  · intro h
    let v := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
    let a := (compactArrowPointCommaEval Y F).app (op ⦋0⦌) v
    have hx : (arrowEndpoint Y 0).app (op ⦋0⦌) a = A := by
      change (compactArrowPointCommaEval Y F ≫ arrowEndpoint Y 0).app (op ⦋0⦌) v = _
      rwa [indexedArrowPointCommaEval_arrowEndpoint_zero]
    have hz : (arrowEndpoint Y 1).app (op ⦋0⦌) a = V := by
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        e ≫ compactArrowPointCommaEval Y F ≫ arrowEndpoint Y 1) = _
      rw [indexedArrowPointCommaEval_arrowEndpoint_one, hb, baseChange,
        stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq, Equiv.apply_symm_apply]
      rfl
    let e' := (arrowVertexEdge a).ofEq hx hz
    exact (spacesHom e').hom.app (op ⦋0⦌) (0 : Fin 4) |>.elim
  · rw [← Category.assoc, ht, y_slice]

/-- The colimit cone uses the four-point domain at the exhibited object and the
original three-point space at its apex. -/
theorem moving_source_colimit :
    ¬ IsIso (homMk arrow) ∧ ∃ c : simplicialRightCone (compactArrowPointComma Y F) ⟶ Y,
      simplicialRightConeDiagram.app _ ≫ c = compactArrowPointCommaSource Y F ∧
      SSet.yonedaEquiv (y ≫ simplicialRightConeDiagram.app _ ≫ c) = A ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = F ∧ IsColimitDiagram c := by
  have hNonidentity : ¬ IsIso (homMk arrow) := by
    intro h
    let e := (spacesπ₀.mapIso (asIso (homMk arrow))).toEquiv
    let e' : Fin 4 ≃ Fin 1 :=
      (π₀DiscreteKanEquiv (Fin 4)).symm.trans (e.trans (π₀DiscreteKanEquiv (Fin 1)))
    have hCard : 4 = 1 := by simpa using Fintype.card_congr e'
    exact (by decide : ¬ (4 : ℕ) = 1) hCard
  obtain ⟨c, hd, hv, hc⟩ := exists_colimitDiagram_compactArrowPointComma_source
    isInfinityTopos_spaces F
  refine ⟨hNonidentity, c, hd, ?_, hv, hc⟩
  change SSet.yonedaEquiv (y ≫ (simplicialRightConeDiagram.app (compactArrowPointComma Y F) ≫ c)) = A
  rw [hd, ← Category.assoc, y_slice, SSet.const_comp,
    simplicialOvercategoryProjection_overcategoryVertex, SSet.yonedaEquiv_const]

/-- The moving Cartesian arrow has a representative in the section comparison over
its actual nonconstant base edge. The right-hand slice arrow has the same underlying
family as the comma section and targets the restriction of the chosen product. -/
theorem moving_section_comparison :
    ∃ (σ : Y ⟶ arrowPointComma F) (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y)
      (M : SSet.{1}) (l : M ⟶ sectionSpace (compactArrowPointCommaBase Y F) baseChange)
      (r : M ⟶ compactSectionsOverProduct F baseChange σ hσ) (m : M _⦋0⦌),
      let e := (strictSectionVertexEquiv (compactArrowPointCommaBase Y F) baseChange
        (l.app (op ⦋0⦌) m)).val
      trivialKanFibrations l ∧ trivialKanFibrations r ∧
      IsCartesianEdge (compactArrowPointCommaBase Y F) e ∧
      l.app (op ⦋0⦌) m ∈ (cartesianSectionsAlong (compactArrowPointCommaBase Y F) baseChange).obj
        (op ⦋0⦌) ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ≠ A ∧
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ compactArrowPointCommaSlice Y F =
        SSet.const (overcategoryVertex testArrow) ∧
      (l ≫ compactCommaSectionProjection F baseChange).app (op ⦋0⦌) m =
        (r ≫ compactSectionsOverProductProjection F baseChange σ hσ).app (op ⦋0⦌) m ∧
      (l ≫ sectionSpacePostcompose _ _ (compactArrowPointCommaArrow Y F) rfl baseChange ≫
        sectionSpacePostcompose _ _ (arrowClassFullSubcategory L).ι rfl baseChange).app (op ⦋0⦌) m =
        (r ≫ compactSectionsOverProductToSlice F baseChange σ hσ ≫
          sliceProj (compactProductSection F baseChange σ hσ)).app (op ⦋0⦌) m ∧
      (strictSectionVertexEquiv (arrowEndpoint Y 1) baseChange
        (compactProductSection F baseChange σ hσ)).val = baseChange ≫ σ ≫ arrowPointCommaEval F := by
  obtain ⟨e, _, hb, he, _, hSource, hSlice⟩ := moving_cartesian_transport
  obtain ⟨σ, hf, hσ, _⟩ := exists_coherentTargetTestSection isInfinityTopos_spaces F
  have hσ' : σ ≫ arrowPointCommaBase F = 𝟙 Y := (Category.assoc _ _ _).symm.trans hσ
  obtain ⟨M, l, r, hl, hr, h⟩ := exists_compactCommaSectionComparison F baseChange σ hσ' hf
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hl
  let E := strictSectionVertexEquiv (compactArrowPointCommaBase Y F) baseChange
  let w := E.symm ⟨e, hb⟩
  let m := s.app (op ⦋0⦌) w
  have hm : l.app (op ⦋0⦌) m = w :=
    ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) w
  refine ⟨σ, hσ', M, l, r, m, ?_⟩
  have hE : (E (l.app (op ⦋0⦌) m)).val = e := by
    rw [hm, show E w = ⟨e, hb⟩ from E.apply_symm_apply _]
  have hCartesian :
      l.app (op ⦋0⦌) m ∈ (cartesianSectionsAlong (compactArrowPointCommaBase Y F) baseChange).obj
        (op ⦋0⦌) := by
    rw [mem_cartesianSectionsAlong_obj_zero_iff]
    intro g
    change IsCartesianEdge (compactArrowPointCommaBase Y F) (g ≫ (E (l.app (op ⦋0⦌) m)).val)
    rw [hE]
    rcases stdSimplex_one_edge_eq_id_or_const g with rfl | ⟨i, rfl⟩
    · simpa only [Category.id_comp] using he
    · rw [SSet.const_comp]
      exact (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F).isCartesianEdge_const _
  have hSliceFamily :
      l ≫ compactCommaSectionProjection F baseChange ≫ compactSectionInclusion baseChange =
        r ≫ compactSectionsOverProductToSlice F baseChange σ hσ' ≫
          sliceProj (compactProductSection F baseChange σ hσ') := by
    rw [← Category.assoc, h, Category.assoc, (isPullback_compactSectionsOverProduct F baseChange σ hσ').w]
  rw [compactCommaSectionProjection_eq_postcompose, compactSectionInclusion_eq_postcompose] at hSliceFamily
  dsimp only
  rw [hE]
  exact ⟨hl, hr, he, hCartesian, hSource, hSlice, ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) m,
    ConcreteCategory.congr_hom (congr_app hSliceFamily (op ⦋0⦌)) m,
    strictSectionVertexEquiv_compactProductSection F baseChange σ hσ'⟩

/-- The two ends of the moving Cartesian transport give colimits of the point
diagrams in their respective fixed-target fibers, with the original compact
arrow and its transported arrow as the input diagrams. -/
theorem moving_fiber_point_colimits :
    ∃ e : (Δ[1] : SSet.{1}) ⟶ compactArrowPointComma Y F,
      e ≫ compactArrowPointCommaBase Y F = baseChange ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ≠ A ∧
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ compactArrowPointCommaSlice Y F =
        SSet.const (overcategoryVertex testArrow) ∧
      ∀ j : Fin 2,
        let b := SSet.yonedaEquiv (stdSimplex.δ j ≫ baseChange)
        let p := compactArrowPointCommaBase Y F
        let v := SSet.const (X := (Δ[0] : SSet.{1})) b
        ∃ d : (Δ[0] : SSet.{1}) ⟶ pullback p v,
          d ≫ pullback.fst p v = stdSimplex.δ j ≫ e ∧
          ∃ c : simplicialRightCone (Δ[0] : SSet.{1}) ⟶ pullback p v,
            simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨e, _, hb, _, _, hSource, hSlice⟩ := moving_cartesian_transport
  refine ⟨e, hb, hSource, hSlice, fun j ↦ ?_⟩
  let p := compactArrowPointCommaBase Y F
  let b := SSet.yonedaEquiv (stdSimplex.δ j ≫ baseChange)
  let v := SSet.const (X := (Δ[0] : SSet.{1})) b
  let d : (Δ[0] : SSet.{1}) ⟶ pullback p v :=
    pullback.lift (stdSimplex.δ j ≫ e) (𝟙 (Δ[0] : SSet.{1})) (by
      change (stdSimplex.δ j ≫ e) ≫ p = 𝟙 (Δ[0] : SSet.{1}) ≫ SSet.const b
      rw [Category.assoc, hb, Category.id_comp, ← SSet.yonedaEquiv_symm_zero]
      exact (SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ j ≫ baseChange)).symm)
  refine ⟨d, pullback.lift_fst _ _ _, ?_⟩
  let : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) := fun k ↦
    small_of_injective (f := fun s : (Δ[0] : SSet.{1}).obj k ↦ stdSimplex.asOrderHom s)
      fun _ _ h ↦ stdSimplex.ext _ _ fun i ↦ congrArg (fun φ ↦ φ i) h
  refine exists_compactCommaFiberColimit_of_closed isInfinityTopos_spaces b F (fun c hc hMem ↦ ?_) d
  let : (sliceOver b).Quasicategory := quasicategory_simplicialOvercategory (SSet.const b)
  let k := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))
  let z := (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) k
  let a : simplicialRightCone (Δ[0] : SSet.{1}) ⟶ sliceOver b := SSet.const z
  have ha : IsColimitDiagram a :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) z
  have heq : simplicialRightConeDiagram.app _ ≫ a = simplicialRightConeDiagram.app _ ≫ c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
    rfl
  have hIso : Nonempty (HomotopyCategory.mk (a.app (op ⦋0⦌) (simplicialRightConeVertex _)) ≅
      HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex _))) := ha.iso_apex hc heq
  have haApex : a.app (op ⦋0⦌) (simplicialRightConeVertex _) = z := const_app_zero_vertex _ _
  exact IsEtaleLocallyConstantCompact.of_iso hIso (haApex.symm ▸ hMem k)

/-- Both ends of the moving compact family are evaluated by actual Cartesian
sections over the corresponding slice. Evaluation keeps the original total
comma vertex, which includes its map to the three-point target. -/
theorem moving_cartesian_slice_evaluation :
    ∃ e : (Δ[1] : SSet.{1}) ⟶ compactArrowPointComma Y F,
      e ≫ compactArrowPointCommaBase Y F = baseChange ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ≠ A ∧
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ compactArrowPointCommaSlice Y F =
        SSet.const (overcategoryVertex testArrow) ∧
      ∀ j : Fin 2,
        let b := SSet.yonedaEquiv (stdSimplex.δ j ≫ baseChange)
        let p := compactArrowPointCommaBase Y F
        let q := pullback.snd p (sliceProj b)
        let v := SSet.const (X := (Δ[0] : SSet.{1})) (sliceOne b)
        ∃ x : (cartesianSections q : SSet.{1}) _⦋0⦌,
          (cartesianSectionsEvaluation q (sliceOne b) ≫ pullback.fst q v ≫
            pullback.fst p (sliceProj b)).app (op ⦋0⦌) x =
              SSet.yonedaEquiv (stdSimplex.δ j ≫ e) := by
  obtain ⟨e, hb, hSource, hSlice, h⟩ := moving_fiber_point_colimits
  refine ⟨e, hb, hSource, hSlice, fun j ↦ ?_⟩
  let b := SSet.yonedaEquiv (stdSimplex.δ j ≫ baseChange)
  obtain ⟨d, hd, _⟩ := h j
  obtain ⟨E, hE, hEval⟩ := exists_trivialKanFibration_compactCommaCartesianSliceEvaluation
    isInfinityTopos_spaces b F
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hE
  let y₀ := SSet.yonedaEquiv d
  refine ⟨s.app (op ⦋0⦌) y₀, ?_⟩
  rw [← hEval]
  change (s ≫ E ≫ pullback.fst _ _).app (op ⦋0⦌) y₀ = _
  rw [← Category.assoc, hs, Category.id_comp, ← SSet.yonedaEquiv_comp, hd]


def constantTestArrow : Y.Edge A F :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (fun _ : Fin 4 ↦ (0 : Fin 3))))

private theorem testVertex_ne : overcategoryVertex testArrow ≠ overcategoryVertex constantTestArrow := by
  intro h
  have he := congrArg (fun a ↦ (overVertexEdgeStruct F a).edge) h
  rw [overVertexEdgeStruct_overcategoryVertex, overVertexEdgeStruct_overcategoryVertex] at he
  have hm := congrArg spacesHom (Edge.ext he : testArrow = constantTestArrow)
  let f : discreteKan (Fin 4) ⟶ discreteKan (Fin 3) :=
    discreteKanFunctor.map (TypeCat.ofHom (fun i : Fin 4 ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩))
  let g : discreteKan (Fin 4) ⟶ discreteKan (Fin 3) :=
    discreteKanFunctor.map (TypeCat.ofHom (fun _ : Fin 4 ↦ (0 : Fin 3)))
  change spacesHom (spacesEdgeOfHom f) = spacesHom (spacesEdgeOfHom g) at hm
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hm
  have h1 := congrArg (fun f : discreteKan (Fin 4) ⟶ discreteKan (Fin 3) ↦
    f.hom.app (op ⦋0⦌) (1 : Fin 4)) hm
  change (1 : Fin 3) = 0 at h1
  exact (by decide : (1 : Fin 3) ≠ 0) h1

abbrev Pair : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

set_option backward.isDefEq.respectTransparency false in
/-- The two-object diagram in the strict fiber over `U` has a coproduct there. Its two
vertices use different maps from the same compact four-point space to the same target `F`. -/
theorem moving_fiber_binary_coproduct :
    let p := compactArrowPointCommaBase Y F
    let v := SSet.const (X := Δ[0]) U
    let T := overcategoryVertex testArrow
    let T' := overcategoryVertex constantTestArrow
    ∃ (d : Pair ⟶ pullback p v) (c : simplicialRightCone Pair ⟶ pullback p v),
      T ≠ T' ∧
      discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫ d ≫ pullback.fst p v ≫
        compactArrowPointCommaSlice Y F = SSet.const T ∧
      discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫ d ≫ pullback.fst p v ≫
        compactArrowPointCommaSlice Y F = SSet.const T' ∧
      simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c := by
  let p := compactArrowPointCommaBase Y F
  let v := SSet.const (X := Δ[0]) U
  let T' := overcategoryVertex constantTestArrow
  let y' : (Δ[0] : SSet.{1}) ⟶ compactArrowPointComma Y F :=
    pullback.lift yArrow (SSet.const T') (by
      rw [← Category.assoc, yArrow_ι, Category.assoc, overcategoryArrow_source,
        SSet.const_comp, SSet.const_comp]
      rw [simplicialOvercategoryProjection_overcategoryVertex,
        simplicialOvercategoryProjection_overcategoryVertex])
  have hy' : y' ≫ p = v := by
    change y' ≫ p = SSet.const U
    rw [← y_base]
    change y' ≫ compactArrowPointCommaArrow Y F ≫ arrowClassTarget L =
      y ≫ compactArrowPointCommaArrow Y F ≫ arrowClassTarget L
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  let l : (Δ[0] : SSet.{1}) ⟶ pullback p v :=
    pullback.lift y (𝟙 _) (by rw [Category.id_comp]; exact y_base)
  let r : (Δ[0] : SSet.{1}) ⟶ pullback p v :=
    pullback.lift y' (𝟙 _) (by rw [Category.id_comp]; exact hy')
  let d : Pair ⟶ pullback p v := (discreteNerveIsoCoproduct (ULift.{1} Bool)).hom ≫
    Sigma.desc (fun b : ULift.{1} Bool ↦ if b.down then r else l)
  have h0 : discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫ d = l := by
    dsimp only [d]
    rw [← Category.assoc, discreteNerveVertex_comp_hom, Sigma.ι_comp_desc]
    simp
  have h1 : discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫ d = r := by
    dsimp only [d]
    rw [← Category.assoc, discreteNerveVertex_comp_hom, Sigma.ι_comp_desc]
    simp
  let : Pair.Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct (ULift.{1} Bool)).symm
  obtain ⟨c, hc, hcol⟩ := admitsFiniteColimits_compactCommaFiber isInfinityTopos_spaces U F Pair d
  refine ⟨d, c, testVertex_ne, ?_, ?_, hc, hcol⟩
  · rw [← Category.assoc, ← Category.assoc, h0]
    dsimp only [l]
    rw [pullback.lift_fst, y_slice]
  · rw [← Category.assoc, ← Category.assoc, h1]
    dsimp only [r]
    rw [pullback.lift_fst]
    exact pullback.lift_snd _ _ _


/-- In the Cartesian section category over the actual slice at `U`, the two
sections evaluating to the distinct target maps have a coproduct. -/
theorem moving_cartesian_section_binary_coproduct :
    let p := compactArrowPointCommaBase Y F
    let v := SSet.const (X := Δ[0]) U
    let S := (cartesianSections (pullback.snd p (sliceProj U)) : SSet.{1})
    ∃ (e : S ⟶ pullback p v) (d : Pair ⟶ S) (c : simplicialRightCone Pair ⟶ S),
      trivialKanFibrations e ∧
      discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫ d ≫ e ≫ pullback.fst p v ≫
        compactArrowPointCommaSlice Y F = SSet.const (overcategoryVertex testArrow) ∧
      discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫ d ≫ e ≫ pullback.fst p v ≫
        compactArrowPointCommaSlice Y F = SSet.const (overcategoryVertex constantTestArrow) ∧
      simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨d, _, _, h0, h1, _, _⟩ := moving_fiber_binary_coproduct
  obtain ⟨e, he, _⟩ := exists_trivialKanFibration_compactCommaCartesianSliceEvaluation
    isInfinityTopos_spaces U F
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations he
  let : Pair.Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct (ULift.{1} Bool)).symm
  obtain ⟨c, hc, hcol⟩ := admitsFiniteColimits_compactCommaCartesianSliceSections
    isInfinityTopos_spaces U F Pair (d ≫ s)
  refine ⟨e, d ≫ s, c, he, ?_, ?_, hc, hcol⟩
  · simpa only [Category.assoc, reassoc_of% hs, Category.id_comp] using h0
  · simpa only [Category.assoc, reassoc_of% hs, Category.id_comp] using h1



private theorem baseChange_endpoint_zero : edgeEndpointPoint baseChange 0 = SSet.const V := by
  rw [edgeEndpointPoint_zero, baseChange, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq,
    SSet.yonedaEquiv_symm_zero]
  rfl

private theorem baseChange_endpoint_one : edgeEndpointPoint baseChange 1 = SSet.const U := by
  rw [edgeEndpointPoint_one, baseChange, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq,
    SSet.yonedaEquiv_symm_zero]
  rfl

private theorem source_ne_four_over_empty
    (x : (pullback (compactArrowPointCommaBase Y F) (edgeEndpointPoint baseChange 0)) _⦋0⦌) :
    (pullback.fst _ _ ≫ compactArrowPointCommaSource Y F).app (op ⦋0⦌) x ≠ A := by
  intro h
  let z := (pullback.fst (compactArrowPointCommaBase Y F) (edgeEndpointPoint baseChange 0)).app
    (op ⦋0⦌) x
  let a := (compactArrowPointCommaEval Y F).app (op ⦋0⦌) z
  have hx : (arrowEndpoint Y 0).app (op ⦋0⦌) a = A := by
    change ((compactArrowPointCommaEval Y F ≫ arrowEndpoint Y 0).app (op ⦋0⦌)) z = A
    rwa [indexedArrowPointCommaEval_arrowEndpoint_zero]
  have hProj : pullback.fst (compactArrowPointCommaBase Y F) (edgeEndpointPoint baseChange 0) ≫
      compactArrowPointCommaBase Y F = SSet.const V := by
    rw [pullback.condition, baseChange_endpoint_zero, SSet.comp_const]
  have hz : (arrowEndpoint Y 1).app (op ⦋0⦌) a = V := by
    change (pullback.fst _ _ ≫ compactArrowPointCommaEval Y F ≫ arrowEndpoint Y 1).app (op ⦋0⦌) x = V
    rw [indexedArrowPointCommaEval_arrowEndpoint_one, hProj]
    exact const_app_zero_vertex _ _
  let a' := (arrowVertexEdge a).ofEq hx hz
  exact (spacesHom a').hom.app (op ⦋0⦌) (0 : Fin 4) |>.elim

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the actual binary coproduct from the point to the empty base. The original
four-point sources move, and its actual reindexed cone is still a coproduct. -/
theorem moving_fiber_binary_coproduct_reindexing :
    let p := compactArrowPointCommaBase Y F
    let b₀ := edgeEndpointPoint baseChange 0
    let b₁ := edgeEndpointPoint baseChange 1
    ∃ (g : pullback p b₁ ⟶ pullback p b₀) (c : simplicialRightCone Pair ⟶ pullback p b₁),
      (IntervalCorrespondence.ofEdge p baseChange).IsAssociatedRight g ∧
      (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫ simplicialRightConeDiagram.app _ ≫ c ≫
        pullback.fst p b₁ ≫ compactArrowPointCommaSlice Y F) =
          SSet.const (overcategoryVertex testArrow) ∧
      (discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫ simplicialRightConeDiagram.app _ ≫ c ≫
        pullback.fst p b₁ ≫ compactArrowPointCommaSlice Y F) =
          SSet.const (overcategoryVertex constantTestArrow) ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ g) ∧
      ∀ x : Pair _⦋0⦌, (simplicialRightConeDiagram.app _ ≫ c ≫ g ≫
        pullback.fst p b₀ ≫ compactArrowPointCommaSource Y F).app (op ⦋0⦌) x ≠ A := by
  let p := compactArrowPointCommaBase Y F
  have hCart := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  let : InnerFibration p := hCart.innerFibration
  let (i : Fin 2) : (pullback p (edgeEndpointPoint baseChange i)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (edgeEndpointPoint baseChange i))
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p baseChange).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p baseChange) hCart)
  obtain ⟨d, c, _, h0, h1, hc, hcol⟩ := moving_fiber_binary_coproduct
  have hEnds : ∃ c : simplicialRightCone Pair ⟶ pullback p (edgeEndpointPoint baseChange 1),
      discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫ simplicialRightConeDiagram.app _ ≫ c ≫
        pullback.fst p (edgeEndpointPoint baseChange 1) ≫ compactArrowPointCommaSlice Y F =
          SSet.const (overcategoryVertex testArrow) ∧
      discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫ simplicialRightConeDiagram.app _ ≫ c ≫
        pullback.fst p (edgeEndpointPoint baseChange 1) ≫ compactArrowPointCommaSlice Y F =
          SSet.const (overcategoryVertex constantTestArrow) ∧ IsColimitDiagram c := by
    rw [baseChange_endpoint_one]
    refine ⟨c, ?_, ?_, hcol⟩
    · change discreteNerveVertex (ULift.{1} Bool) ⟨false⟩ ≫
        (simplicialRightConeDiagram.app Pair ≫ c) ≫ pullback.fst p (SSet.const U) ≫
          compactArrowPointCommaSlice Y F = _
      rw [hc]
      exact h0
    · change discreteNerveVertex (ULift.{1} Bool) ⟨true⟩ ≫
        (simplicialRightConeDiagram.app Pair ≫ c) ≫ pullback.fst p (SSet.const U) ≫
          compactArrowPointCommaSlice Y F = _
      rw [hc]
      exact h1
  obtain ⟨c, h0, h1, hcol⟩ := hEnds
  let : Pair.Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct (ULift.{1} Bool)).symm
  refine ⟨g, c, hg, h0, h1, hcol,
    preservesFiniteColimits_compactCommaFiber_reindexing isInfinityTopos_spaces F baseChange g hg
      Pair c hcol, fun x ↦ ?_⟩
  exact source_ne_four_over_empty ((simplicialRightConeDiagram.app _ ≫ c ≫ g).app (op ⦋0⦌) x)

/-- The Cartesian section over the empty-to-point map changes its domain. -/
theorem moving_cartesian_section_baseChange :
    let p := compactArrowPointCommaBase Y F
    ∃ x : (cartesianSectionsAlong p baseChange).toSSet _⦋0⦌,
      let e := (strictSectionVertexEquiv p baseChange x.val).val
      let domain := fun j : Fin 2 ↦ (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ j ≫ e))
      domain 1 ≠ domain 0 ∧ domain 0 = A ∧
        ∃ y : (cartesianSections (pullback.snd p baseChange)).toSSet _⦋0⦌,
          y.val = (sectionSpaceBaseChangeIso p baseChange).hom.app (op ⦋0⦌) x.val := by
  obtain ⟨_, _, _, l, _, m, _, _, _, hx, hs, ht, _⟩ := moving_section_comparison
  refine ⟨⟨l.app (op ⦋0⦌) m, hx⟩, ?_⟩
  intro e domain
  have h : domain 0 = A := by
    change (simplicialOvercategoryProjection (SSet.const F)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e ≫ compactArrowPointCommaSlice Y F)) = A
    rw [ht, SSet.yonedaEquiv_const, simplicialOvercategoryProjection_overcategoryVertex]
  obtain ⟨i, hi⟩ := exists_cartesianSectionsAlong_baseChangeIso
    (compactArrowPointCommaBase Y F) baseChange
    (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F)
  let x := (⟨l.app (op ⦋0⦌) m, hx⟩ : (cartesianSectionsAlong
    (compactArrowPointCommaBase Y F) baseChange).toSSet _⦋0⦌)
  have hxy := ConcreteCategory.congr_hom (congr_app hi (op ⦋0⦌)) x
  exact ⟨fun he ↦ hs (he.trans h), h, i.hom.app (op ⦋0⦌) x,
    hxy⟩

end

end HigherToposTheory.Examples.CompactArrowPointComma
