module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CartesianSquareComparison
import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence

/-! # A coherent gerbe edge representing the prescribed Cartesian composition -/

open CategoryTheory Opposite SSet
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_gerbeEdge_representing_postcompCartSquare
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} (f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X n).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X n).app (op ⦋0⦌) g
    let u := unbandedGerbeSliceVertex f
    let v := unbandedGerbeSliceVertex g
    ∀ (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
      (hu : u = SSet.yonedaEquiv (targetPoint ≫ α))
      (hf : (unbandedGerbesIncl X n).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hg : (unbandedGerbesIncl X n).app (op ⦋0⦌) g = (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) v)
      (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
      (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v)) (_ : IsIso φ),
      ∃ (s : Edge f g) (h : s.map (unbandedGerbesTarget X n) = fiberTargetEdgeOfVertex b),
        HEq (gerbeEdgeSliceMap s (h.symm ▸ P)) (eqToHom (congrArg HomotopyCategory.mk hu) ≫ φ) ∧
        homMk (s.map (unbandedGerbesIncl X n)) =
          eqToHom (congrArg HomotopyCategory.mk hf) ≫ postcompCartSquare α v b P φ ≫
            eqToHom (congrArg HomotopyCategory.mk hg.symm) := by
  intro S Y u v α hu hf hg b P φ hφ
  let e := fiberTargetEdgeOfVertex b
  let φ' := eqToHom (congrArg HomotopyCategory.mk hu) ≫ φ
  obtain ⟨s, h, hs⟩ := exists_gerbeEdge_of_sliceIso hX e P φ' (by
    let := hφ
    dsimp only [φ']
    infer_instance)
  refine ⟨s, h, hs, ?_⟩
  let O := overcategoryArrow (SSet.const S)
  let h₀ := overcategoryArrow_unbandedGerbeSliceVertex f
  let h₁ := overcategoryArrow_unbandedGerbeSliceVertex g
  have compare (e' : Edge S Y) (he' : e' = e)
      (Q : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e'.edge))
      (_ : Q = he'.symm ▸ P)
      (k : HomotopyCategory.mk u ⟶ HomotopyCategory.mk (Q.functor.app (op ⦋0⦌) v)) (hk : HEq k φ') :
      eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫ homotopyCategoryMap O k ≫
          ArrowsOver.arrowMap e' (homMk (Q.overEdge v)) ≫ eqToHom (congrArg HomotopyCategory.mk h₁) =
        eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫ homotopyCategoryMap O φ' ≫
          ArrowsOver.arrowMap e (homMk (P.overEdge v)) ≫ eqToHom (congrArg HomotopyCategory.mk h₁) := by
    subst e'
    subst Q
    rw [eq_of_heq hk]
  refine (homMk_unbandedGerbeSquare_eq_sliceFactor_comp_cartesian s (h.symm ▸ P)).trans
    ((compare _ h _ rfl _ hs).trans ?_)
  rw [arrowMap_overEdge_eq_cartesianSquare v b P]
  dsimp only [φ', postcompCartSquare]
  have hCast : homotopyCategoryMap O (eqToHom (congrArg HomotopyCategory.mk hu)) =
      eqToHom (congrArg (SSet.mapHomotopyCategory O).obj (congrArg HomotopyCategory.mk hu)) :=
    eqToHom_map (SSet.mapHomotopyCategory O) (congrArg HomotopyCategory.mk hu)
  rw [homotopyCategoryMap_comp, hCast]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

end HigherToposTheory.RelativeBandFunctor
