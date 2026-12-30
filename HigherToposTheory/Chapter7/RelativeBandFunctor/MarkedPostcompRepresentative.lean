module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.PostcompGerbeRepresentative
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import HigherToposTheory.Chapter7.BandedGerbeIdentityEquivalence

/-! # The actual gerbe edge of the fixed-band bridge component -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeIdentityEquivalence HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_markedPostcompRepresentative
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {c₀ : RelativeBand hX} {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c₀)
    (ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk g) ⟶ c₀) :
    let χ := relativeBandFunctor hX m
    let a := classifierVertexOfMark hX m f μ
    let b := classifierVertexOfMark hX m g ν
    let f' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) a
    let g' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) b
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g
    let u := unbandedGerbeSliceVertex f
    let v := unbandedGerbeSliceVertex g
    ∀ (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
      (hu : u = SSet.yonedaEquiv (targetPoint ≫ α))
      (hf : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (q : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex q).edge))
      (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v)) (hφ : IsIso φ),
    let hf' := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
      (classifierVertexOfMark_fst hX m f μ)).trans hf
    let hg' := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
      (classifierVertexOfMark_fst hX m g ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g).symm
    let d := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 2)
      α v q P f' g' hf' hg' φ hφ).choose
    ∃ (s : Edge f g) (he : s.map (unbandedGerbesTarget X (m + 2)) = fiberTargetEdgeOfVertex q),
      HEq (gerbeEdgeSliceMap s (he.symm ▸ P)) (eqToHom (congrArg HomotopyCategory.mk hu) ≫ φ) ∧
        mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X (m + 2)) f' g') d =
          (leftMappingSpaceComponentsEquiv _ _).symm
            (homMk ((s.ofEq (classifierVertexOfMark_fst hX m f μ).symm
              (classifierVertexOfMark_fst hX m g ν).symm).map (unbandedGerbesIncl X (m + 2)))) := by
  intro χ a b f' g' S Y u v α hu hf q P φ hφ hf' hg' d
  let J := unbandedGerbesIncl X (m + 2)
  let hg := (overcategoryArrow_unbandedGerbeSliceVertex g).symm
  have hfd := classifierVertexOfMark_fst hX m f μ
  have hgd := classifierVertexOfMark_fst hX m g ν
  obtain ⟨s, he, hw, hs⟩ := exists_gerbeEdge_representing_postcompCartSquare hX f g α hu hf hg q P φ hφ
  refine ⟨s, he, hw, ?_⟩
  have hClass := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 2)
    α v q P f' g' hf' hg' φ hφ).choose_spec.1
  refine hClass.trans (congrArg (leftMappingSpaceComponentsEquiv _ _).symm ?_)
  have hEdge : (s.ofEq hfd.symm hgd.symm).map J =
      (s.map J).ofEq (congrArg (J.app (op ⦋0⦌) ·) hfd.symm) (congrArg (J.app (op ⦋0⦌) ·) hgd.symm) :=
    Edge.ext rfl
  rw [hEdge, homMk_ofEq_aux, hs]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

end HigherToposTheory.RelativeBandFunctor
