module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeSliceRelation
import all HigherToposTheory.Chapter1.StrictNerveSimplices
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms

/-! Recognize the specific strict comparison triangle in the lifted
opposite Kan enrichment from its constant Hom maps and literal edges. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private theorem originalStrictEdge_eq {x y x' y' : Ord KOp.{u}} (f : x ⟶ y) (g : x' ⟶ y')
    (h : (simplicialNerveEdge f).edge = (simplicialNerveEdge g).edge) :
    ∃ (hx : x = x') (hy : y = y'), eqToHom hx.symm ≫ f ≫ eqToHom hy = g := by
  have hx : x = x' := (simplicialNerveVertexEquiv (Ord KOp.{u})).symm.injective
    ((simplicialNerveEdge f).src_eq.symm.trans
      ((congrArg (originalOppositeNerve.{u}.δ 1) h).trans (simplicialNerveEdge g).src_eq))
  have hy : y = y' := (simplicialNerveVertexEquiv (Ord KOp.{u})).symm.injective
    ((simplicialNerveEdge f).tgt_eq.symm.trans
      ((congrArg (originalOppositeNerve.{u}.δ 0) h).trans (simplicialNerveEdge g).tgt_eq))
  subst x' y'
  refine ⟨rfl, rfl, ?_⟩
  have hf : (simplicialNerveEdge f) = simplicialNerveEdge g := Edge.ext h
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((simplicialNerveHom_simplicialNerveEdge f).symm.trans
      ((congrArg simplicialNerveHom hf).trans (simplicialNerveHom_simplicialNerveEdge g))))

private theorem originalStrictTriangle_of_const {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z)
    (T : (Δ[2] : SSet.{u+1}) ⟶ originalOppositeNerve.{u})
    (h : ConstHom (SSet.yonedaEquiv T : EnrichedFunctor SSet.{u+1} (SimplicialThickening (ULift.{u+1} (Fin 3))) KOp.{u}))
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ T = strictEdge f)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = strictEdge g) :
    T = strictTriangle f g := by
  obtain ⟨c, hc⟩ := exists_ordinaryChainSimplex_eq (C := Ord KOp.{u}) (n := 2)
    (SSet.yonedaEquiv T) h
  obtain ⟨x', y', z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective c
  have hT : strictTriangle f' g' = T :=
    (congrArg SSet.yonedaEquiv.symm hc).trans (Equiv.symm_apply_apply _ _)
  obtain ⟨h₂', _, h₀'⟩ := strictTriangle_faces f' g'
  have ef := congrArg SSet.yonedaEquiv (h₂'.symm.trans
    ((congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) hT).trans h₂))
  have eg := congrArg SSet.yonedaEquiv (h₀'.symm.trans
    ((congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) hT).trans h₀))
  simp only [strictEdge, Equiv.apply_symm_apply] at ef eg
  obtain ⟨rfl, rfl, hf⟩ := originalStrictEdge_eq f' f ef
  obtain ⟨_, rfl, hg⟩ := originalStrictEdge_eq g' g eg
  have ff : f' = f := ((Category.id_comp _).trans (Category.comp_id _)).symm.trans hf
  have gg : g' = g := ((Category.id_comp _).trans (Category.comp_id _)).symm.trans hg
  subst f' g'
  exact hT.symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
