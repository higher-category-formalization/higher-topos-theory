module

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter6.ClassifyingObjects
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all Examples.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandMarkConstruction
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import all HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedAmbientComponents

/-!
# Descended bands over a moving base

The example pulls the trivial 2-gerbe over a point back to the classifying space of the
two-element group. It also lifts the resulting slice isomorphism to a coherent edge
with the same base edge, slice factor, and ambient homotopy class.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeBandDescent

noncomputable section

private abbrev pointVertex : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of SpacesEffectiveEpimorphisms.pt)

private theorem pointGerbe_mem :
    SSet.yonedaEquiv.symm (Edge.id pointVertex).edge ∈ relativeNGerbeArrows spaces.{0} 2 := by
  let i := Edge.id pointVertex
  let j := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm i.edge))
  have hEdge : j.edge = i.edge := by simp [j]
  have hi : IsIso (homMk i) := by
    rw [show i = Edge.id pointVertex from rfl, HomotopyCategory.homMk_id]
    infer_instance
  have hTr : IsTruncatedMorphism (2 : ℤ) i :=
    ((isTruncatedMorphism_neg_two_iff_isIso i).2 hi).mono (by decide)
  exact ⟨(isNConnective_iff_of_edge_eq hEdge _).2 (isNConnective_of_isIso i hi _),
    (isTruncatedMorphism_iff_of_edge_eq hEdge).2 hTr⟩

private def pointGerbe :
    (arrowClassPullbackSubcategory (relativeNGerbeArrows spaces.{0} 2) : SSet.{1}) _⦋0⦌ :=
  arrowClassPullbackVertex pointGerbe_mem

private theorem pointGerbe_base :
    (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) pointGerbe = pointVertex := by
  change (arrowClassPullbackTarget (relativeNGerbeArrows spaces.{0} 2)).app (op ⦋0⦌)
    (pointGerbe :
      (arrowClassPullbackSubcategory (relativeNGerbeArrows spaces.{0} 2) : SSet.{1}) _⦋0⦌) = _
  rw [arrowClassPullbackTarget_app_zero, pointGerbe, arrowVertexEquiv_arrowClassPullbackVertex,
    stdSimplex.δ_comp_yonedaEquiv_symm, (Edge.id _).tgt_eq, Equiv.apply_symm_apply]

private theorem exists_movingSquare :
    let p := unbandedGerbesTarget spaces.{0} 2
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f pointGerbe),
      p.app (op ⦋0⦌) f = xB2 ∧ (s.map p).edge = (spacesEdge (toPt B2)).edge := by
  intro p
  have hp := isRightFibration_unbandedGerbesTarget isInfinityTopos_spaces.{0} 2
  have hCart : IsCartesianFibration p :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1
  obtain ⟨f, s, hf, hs, -⟩ := hCart.exists_cartesian_edge
    ((spacesEdge (toPt B2)).ofEq rfl pointGerbe_base.symm)
  exact ⟨f, s, hf, hs⟩

/-- The source of the pulled-back gerbe has a descended band over `B(ℤ/2)`, and the target
has a descended band over the point. -/
theorem exists_descendedBands_over_B2_to_point :
    let p := unbandedGerbesTarget spaces.{0} 2
    let hX := isInfinityTopos_spaces.{0}
    ∃ (f g : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f g),
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ¬ IsFinal spaces.{0} (relativeBandOfGerbe hX 0 f).base ∧
      IsFinal spaces.{0} (relativeBandOfGerbe hX 0 g).base := by
  intro p hX
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  refine ⟨f, pointGerbe, s, hs, ?_, ?_⟩
  · rw [relativeBandOfGerbe_base, hf]
    exact not_isFinal_xB2
  · have hbase := (relativeBandOfGerbe_base hX 0 pointGerbe).trans pointGerbe_base
    exact hbase.symm ▸ isFinal_pt

set_option maxHeartbeats 800000 in
example :
    let p := unbandedGerbesTarget spaces.{0} 2
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f pointGerbe)
      (P : SlicePullback (SSet.const (p.app (op ⦋0⦌) f))
        (SSet.const (p.app (op ⦋0⦌) pointGerbe)) (SSet.yonedaEquiv.symm (s.map p).edge)),
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) pointGerbe) ∧
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ∃ (t : Edge f pointGerbe) (ht : t.map p = s.map p),
        HEq (gerbeEdgeSliceMap t (ht.symm ▸ P)) (gerbeEdgeSliceMap s P) ∧
        homMk (t.map (unbandedGerbesIncl spaces.{0} 2)) =
          homMk (s.map (unbandedGerbesIncl spaces.{0} 2)) := by
  intro p
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  let hX := isInfinityTopos_spaces.{0}
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (s.map p)
  refine ⟨f, s, P, hf.symm ▸ not_isFinal_xB2, pointGerbe_base.symm ▸ isFinal_pt, hs, ?_⟩
  obtain ⟨t, ht, hfactor⟩ := exists_gerbeEdge_of_sliceIso hX (s.map p) P (gerbeEdgeSliceMap s P)
    (isIso_gerbeEdgeSliceMap hX s P)
  refine ⟨t, ht, hfactor, ?_⟩
  let S := p.app (op ⦋0⦌) f
  let Y := p.app (op ⦋0⦌) pointGerbe
  let readback (e : Edge S Y)
      (Q : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
      (φ : HomotopyCategory.mk (unbandedGerbeSliceVertex f) ⟶
        HomotopyCategory.mk (Q.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex pointGerbe))) :=
    eqToHom (congrArg HomotopyCategory.mk (overcategoryArrow_unbandedGerbeSliceVertex f).symm) ≫
      homotopyCategoryMap (overcategoryArrow (SSet.const S)) φ ≫
      ArrowsOver.arrowMap e (homMk (Q.overEdge (unbandedGerbeSliceVertex pointGerbe))) ≫
      eqToHom (congrArg HomotopyCategory.mk (overcategoryArrow_unbandedGerbeSliceVertex pointGerbe))
  have hReadback (e : Edge S Y) (he : e = s.map p)
      (φ : HomotopyCategory.mk (unbandedGerbeSliceVertex f) ⟶
        HomotopyCategory.mk ((he.symm ▸ P : SlicePullback (SSet.const S) (SSet.const Y)
          (SSet.yonedaEquiv.symm e.edge)).functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex pointGerbe)))
      (hφ : HEq φ (gerbeEdgeSliceMap s P)) :
      readback e (he.symm ▸ P) φ = readback (s.map p) P (gerbeEdgeSliceMap s P) := by
    subst e
    exact congrArg (readback (s.map p) P) (eq_of_heq hφ)
  exact (homMk_unbandedGerbeSquare_eq_sliceFactor_comp_cartesian t (ht.symm ▸ P)).trans
    ((hReadback _ ht _ hfactor).trans (homMk_unbandedGerbeSquare_eq_sliceFactor_comp_cartesian s P).symm)

section

local instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.{0}.hasFiniteProducts_discreteObjectsCategory

local instance : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
  .ofHasFiniteProducts

local instance : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
  .ofCartesianMonoidalCategory

/- The fixed band over the point receives a square from the band over `B(ℤ/2)`.
The prescribed slice isomorphism recovers the original band morphism. -/
set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let hX := isInfinityTopos_spaces.{0}
    let A := CommGrp.trivial (discreteObjectsCategory spaces.{0})
    let b := finalBandObject hX isFinal_pt A
    ∃ (a : RelativeBand hX),
      Nonempty (HomotopyCategory.mk a.base ≅ HomotopyCategory.mk xB2) ∧
      ¬ IsFinal spaces.{0} a.base ∧
      Nonempty ((bandToSource hX).obj b ≅ (discreteObjectsInclusion spaces.{0}).obj A.X) ∧
      ∃ (f : a ⟶ b) (s : Edge a.arrowVertex b.arrowVertex) (_ : homMk s = f.hom)
        (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
          (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget spaces.{0})).ofEq
            a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)),
        ∃! g : a ⟶ b,
          eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map g ≫ eqToHom (bandToSource_obj b) =
            homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base))
              (sliceMapOfEdge s P) ≫ homMk (P.edge b.sliceVertex) := by
  intro hX A b
  let F := fixedBandToBase hX isFinal_pt A
  let : F.IsEquivalence := isEquivalence_fixedBandToBase hX isFinal_pt A
  let z := F.asEquivalence.inverse.obj (HomotopyCategory.mk xB2)
  let a := z.left
  let f : a ⟶ b := z.hom
  let i : HomotopyCategory.mk a.base ≅ HomotopyCategory.mk xB2 := by
    change (F.asEquivalence.inverse ⋙ F.asEquivalence.functor).obj (HomotopyCategory.mk xB2) ≅
      (𝟭 spaces.{0}.HomotopyCategory).obj (HomotopyCategory.mk xB2)
    exact F.asEquivalence.counitIso.app _
  have ha : ¬ IsFinal spaces.{0} a.base := by
    intro h
    exact not_isFinal_xB2 ((isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso i (-2)).1 ((isTruncatedObject_neg_two_iff_isFinal _).2 h)))
  have hb : IsFinal spaces.{0} b.base := isFinal_pt
  obtain ⟨s, hs, P, hMon⟩ := f.isGroupHom
  let e := (s.map (discreteArrowCartTarget spaces.{0})).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  obtain ⟨g, hg⟩ := exists_bandMap_of_sliceMonIso e P (sliceMapOfEdge s P)
    (isIso_sliceMapOfEdge s P) hMon
  have hf := bandToSource_map_eq_sliceMapOfEdge f s hs P
  have hgf : g = f := bandToSource_map_injective_of_final hb
    ((cancel_mono (eqToHom (bandToSource_obj b))).1
      ((cancel_epi (eqToHom (bandToSource_obj a).symm)).1 (hg.trans hf.symm)))
  subst g
  refine ⟨a, ⟨i⟩, ha, ⟨bandToSource_finalBandIso hX isFinal_pt A⟩, f, s, hs, P, f, hg, ?_⟩
  intro k hk
  exact bandToSource_map_injective_of_final hb
    ((cancel_mono (eqToHom (bandToSource_obj b))).1
      ((cancel_epi (eqToHom (bandToSource_obj a).symm)).1 (hk.trans hg.symm)))

end

/- The ambient representative of the moving square lies in the marked component
for the classifier into the one-object discrete category. -/
set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let p := unbandedGerbesTarget spaces.{0} 2
    let terminalBand : Discrete PUnit.{2} := ⟨PUnit.unit⟩
    let χ : (unbandedGerbes spaces.{0} 2 : SSet.{1}) ⟶ nerve (Discrete PUnit.{2}) :=
      SSet.const (ComposableArrows.mk₀ terminalBand)
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f pointGerbe),
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) pointGerbe) ∧
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ∃ (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ terminalBand)
        (ν : (functorOfMapToNerve χ).obj (HomotopyCategory.mk pointGerbe) ⟶ terminalBand),
        let a := bandedGerbeVertexOfMark χ f μ
        let b := bandedGerbeVertexOfMark χ pointGerbe ν
        let proj := pullback.fst χ (nerveMap (Over.forget terminalBand))
        let f' := proj.app (op ⦋0⦌) a
        let g' := proj.app (op ⦋0⦌) b
        let s' : Edge f' g' := s.ofEq (bandedGerbeVertexOfMark_fst χ f μ).symm
          (bandedGerbeVertexOfMark_fst χ pointGerbe ν).symm
        let ι := unbandedGerbesIncl spaces.{0} 2
        ∃ c : π₀ (leftMappingSpace f' g'),
          mapπ₀ (leftMappingSpaceMap ι f' g') c =
            (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map ι)) ∧
          isFixedBandComponent 2 χ (Over.forget terminalBand) a b c := by
  intro p terminalBand χ
  let hX := isInfinityTopos_spaces.{0}
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  let μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ terminalBand := 𝟙 _
  let ν : (functorOfMapToNerve χ).obj (HomotopyCategory.mk pointGerbe) ⟶ terminalBand := 𝟙 _
  refine ⟨f, s, hf.symm ▸ not_isFinal_xB2, pointGerbe_base.symm ▸ isFinal_pt, hs, μ, ν, ?_⟩
  intro a b proj f' g' s' ι
  let : InnerFibration p := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (isRightFibration_unbandedGerbesTarget hX 2)).1.innerFibration
  let : (unbandedGerbes spaces.{0} 2 : SSet.{1}).Quasicategory :=
    quasicategory_of_innerFibration p
  let c := (leftMappingSpaceComponentsEquiv f' g').symm (homMk s')
  have hAmbient : mapπ₀ (leftMappingSpaceMap ι f' g') c =
      (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map ι)) := by
    apply (leftMappingSpaceComponentsEquiv _ _).injective
    rw [leftMappingSpaceComponentsEquiv_naturality, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply, SSet.mapHomotopyCategory_map_homMk]
  exact ⟨c, hAmbient, (isFixedBandComponent_of_ambientRepresentative_iff hX χ s μ ν c hAmbient).2
    (Subsingleton.elim _ _)⟩

end

end HigherToposTheory.Examples.RelativeBandDescent
