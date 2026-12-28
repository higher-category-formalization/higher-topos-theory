module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedStrictTriangleRecognition
import all HigherToposTheory.Chapter6.OriginalHemisphereTriangleProjection

/-! The exact cone append used by the strict comparison reads as the
ordinary strict triangle of the same two maps. -/

open CategoryTheory Opposite MonoidalCategory SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private def originalAppend {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    (Δ[2] : SSet.{u+1}) ⟶ originalOppositeNerve.{u} :=
  SSet.yonedaEquiv.symm (appendEnrichedOrdinalArrow (ordinaryChainSimplex (ComposableArrows.mk₁ f)) g)

private theorem originalStrictCoherentEdge {x y : Ord KOp.{u}} (f : x ⟶ y) :
    (coherentNerveEdgeOfPoint (C := KOp.{u}) (eHomEquiv SSet.{u+1} f)).val = strictEdge f := by
  let e := coherentNerveEdgeEquiv (C := KOp.{u}) x y
  have he := congrArg e.symm (strictCoherentEdge_point (D := KOp.{u}) f)
  exact congrArg Subtype.val (he.symm.trans (e.symm_apply_apply (strictCoherentEdge f)))

private theorem originalAppend_const {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    ConstHom (SSet.yonedaEquiv (originalAppend f g) :
      EnrichedFunctor SSet.{u+1} (SimplicialThickening (ULift.{u+1} (Fin 3))) KOp.{u}) := by
  let a := SSet.unitHomEquiv _ (eHomEquiv SSet.{u+1} f)
  let b := SSet.unitHomEquiv _ (eHomEquiv SSet.{u+1} g)
  let c : ((Δ[0] : SSet.{u+1}) ⊗ Δ[0]) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  let F := coherentCompositionPrism (C := KOp.{u}) (SSet.const (X := Δ[0]) a) (SSet.const (X := Δ[0]) b)
  have hp : SSet.const (X := (Δ[2] : SSet.{u+1})) c =
      lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u+1})) (SSet.stdSimplex.isTerminalObj₀.from _) := by
    apply CartesianMonoidalCategory.hom_ext <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let J := SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := KOp.{u}) (eHomEquiv SSet.{u+1} f)).val
  have hJ : J = ordinaryChainSimplex (ComposableArrows.mk₁ f) :=
    (congrArg SSet.yonedaEquiv (originalStrictCoherentEdge f)).trans (Equiv.apply_symm_apply _ _)
  have he := RelativeHomotopyBoundary.coherentCompositionTriangle_eq_appendEnrichedOrdinalArrow (C := KOp.{u}) f g
  have rel (J' : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ KOp.{u})
      (hj : J'.obj (enrichedOrdinalLast 1) = y)
      (e : J' = ordinaryChainSimplex (ComposableArrows.mk₁ f)) :
      appendEnrichedOrdinalArrow J'
        (eqToHom (congrArg (ForgetEnrichment.of SSet.{u+1}) hj) ≫ g) =
        appendEnrichedOrdinalArrow (ordinaryChainSimplex (ComposableArrows.mk₁ f)) g := by
    subst J'
    exact congrArg (appendEnrichedOrdinalArrow (ordinaryChainSimplex (ComposableArrows.mk₁ f)))
      (Category.id_comp g)
  have hj : J.obj (enrichedOrdinalLast 1) = y := congrArg (fun K => K.obj (enrichedOrdinalLast 1)) hJ
  have hp' : lift (SSet.const c) (𝟙 (Δ[2] : SSet.{u+1})) ≫ F = originalAppend f g :=
    (congrArg (fun h => lift h (𝟙 (Δ[2] : SSet.{u+1})) ≫ F) hp).trans
      (he.trans (congrArg SSet.yonedaEquiv.symm (rel J hj hJ)))
  have hc := constHom_coherentCompositionPrism (C := KOp.{u})
    (SSet.const (X := Δ[0]) a) (SSet.const (X := Δ[0]) b) c
  change ConstHom (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 _) ≫ F) :
    EnrichedFunctor SSet.{u+1} (SimplicialThickening (ULift.{u+1} (Fin 3))) KOp.{u}) at hc
  exact hp' ▸ hc

private theorem originalAppend_first {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (2 : Fin 3) ≫ originalAppend f g = strictEdge f := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, originalAppend, Equiv.apply_symm_apply]
  exact (appendEnrichedOrdinalArrow_face (ordinaryChainSimplex (ComposableArrows.mk₁ f)) g).trans
    (Equiv.apply_symm_apply _ _).symm

private theorem originalAppend_second {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (0 : Fin 3) ≫ originalAppend f g = strictEdge g := by
  let F := ordinaryChainSimplex (ComposableArrows.mk₁ f)
  let d := SimplexCategory.δ (0 : Fin 2)
  let G := cosimplicialThickening.{u+1}.map d ≫ F
  have hd : enrichedOrdinalTailMap d = SimplexCategory.δ (0 : Fin 3) := by decide
  have hnat := appendEnrichedOrdinalArrow_naturality d (by decide) F g
  rw [hd] at hnat
  have hg : (G.obj (enrichedOrdinalLast 0)) = y := rfl
  have hh : appendEnrichedOrdinalArrow G (eqToHom (congrArg (ForgetEnrichment.of SSet.{u+1}) hg) ≫ g) =
      appendEnrichedOrdinalArrow G g := by simp only [eqToHom_refl, Category.id_comp]
  have ht : stdSimplex.δ (0 : Fin 3) ≫ originalAppend f g =
      SSet.yonedaEquiv.symm (appendEnrichedOrdinalArrow G g) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, originalAppend, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hnat.trans hh
  exact ht.trans ((appendPoint_eq_edge G g).trans (originalStrictCoherentEdge g))

/-- In the actual opposite Kan chart, the arrow appended by the
strict comparison produces the prescribed strict triangle. -/
theorem originalAppend_eq_triangle {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    originalAppend f g = strictTriangle f g :=
  originalStrictTriangle_of_const f g (originalAppend f g) (originalAppend_const f g)
    (originalAppend_first f g) (originalAppend_second f g)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
