module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegForwardPath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourcePathComposition
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.DiscreteSpaces

/-! The upper interval of the pointed leg has precisely the class of
the canonical original forward path in the original Kan apex. -/

open CategoryTheory EnrichedOrdinaryCategory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories HigherToposTheory.CoherentBoundary
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing
open CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private theorem squareLegCorner (i j : Fin 2) :
    stdSimplex.δ i.rev ≫ squareSide.{u} 0 j = stdSimplex.δ j.rev ≫ squareSide 1 i := by
  have hconst (a x : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (SSet.const (X := Δ[1]) a).app (op ⦋0⦌) x = a := by
    change (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hδ (k : Fin 2) : SSet.yonedaEquiv (stdSimplex.δ k.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      (stdSimplex.obj₀Equiv.symm k) := by
    fin_cases k
    · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = _
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
      rfl
    · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = _
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      rfl
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, squareSide_app, squareSide_app,
    ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hconst, hconst, hδ i, hδ j]

private theorem squareLegOppositeClass {Y : SSet.{u}} [Y.KanComplex] {x y : Y _⦋0⦌}
    (g : Edge x y) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hg : squareSide 0 1 ≫ S = SSet.yonedaEquiv.symm g.edge)
    (hf : ∃ z, squareSide 1 0 ≫ S = SSet.const z)
    (hk : ∃ z, squareSide 1 1 ≫ S = SSet.const z) :
    ∃ h : Edge x y, squareSide 0 0 ≫ S = SSet.yonedaEquiv.symm h.edge ∧ homMk h = homMk g := by
  obtain ⟨z₀, hz₀⟩ := hf
  obtain ⟨z₁, hz₁⟩ := hk
  have hc (i j : Fin 2) :
      stdSimplex.δ i.rev ≫ (squareSide 0 j ≫ S) = stdSimplex.δ j.rev ≫ (squareSide 1 i ≫ S) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S) (squareLegCorner i j)).trans (Category.assoc _ _ _))
  have h₀ := congrArg SSet.yonedaEquiv (hc 0 1)
  have h₁ := congrArg SSet.yonedaEquiv (hc 1 1)
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (squareSide 0 1 ≫ S)) =
    SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (squareSide 1 0 ≫ S)) at h₀
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (squareSide 0 1 ≫ S)) =
    SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (squareSide 1 1 ≫ S)) at h₁
  rw [hg, hz₀, SSet.comp_const, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, g.src_eq] at h₀
  rw [hg, hz₁, SSet.comp_const, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, g.tgt_eq] at h₁
  subst z₀ z₁
  let s := SSet.yonedaEquiv (squareSide 0 0 ≫ S)
  have hs₀ := congrArg SSet.yonedaEquiv (hc 0 0)
  have hs₁ := congrArg SSet.yonedaEquiv (hc 1 0)
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (squareSide 0 0 ≫ S)) =
    SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (squareSide 1 0 ≫ S)) at hs₀
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (squareSide 0 0 ≫ S)) =
    SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (squareSide 1 1 ≫ S)) at hs₁
  rw [hz₀, SSet.comp_const, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at hs₀
  rw [hz₁, SSet.comp_const, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at hs₁
  let h : Edge x y := Edge.mk s hs₀ hs₁
  have hh : squareSide 0 0 ≫ S = SSet.yonedaEquiv.symm h.edge :=
    (Equiv.symm_apply_apply _ _).symm
  have hf' : squareSide 1 0 ≫ S = SSet.yonedaEquiv.symm (Edge.id x).edge := by
    apply SSet.yonedaEquiv.injective
    rw [hz₀, Equiv.apply_symm_apply, const_yoneda_one]
    rfl
  have he := squareClass_of_constantSide (Edge.id x) g h S hf' hg hh ⟨y, hz₁⟩
  refine ⟨h, hh, ?_⟩
  simpa only [HomotopyCategory.homMk_id, Category.id_comp] using he.symm

private theorem strictTriangleMap_const {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D) :
    ∃ z, (spacesTriangleOfHom f g).simplex.map (node 0) (node 2) = SSet.const z := by
  let c := ComposableArrows.mk₂ f g
  let H := (c.obj 0 ⟶[SSet.{u}] c.obj 2)
  let t : (𝟙_ SSet.{u}) ⟶ H := eHomEquiv SSet.{u} (c.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))
  refine ⟨SSet.unitHomEquiv _ t, ?_⟩
  change (ordinaryChainSimplex c).map (node 0) (node 2) = _
  rw [ordinaryChainSimplex_map c _ _ (by decide)]
  let z := SSet.unitHomEquiv H t
  have ht : t = SSet.const z := ((SSet.unitHomEquiv H).symm_apply_apply t).symm
  change toUnit _ ≫ t = SSet.const z
  rw [ht, SSet.comp_const]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a)

private abbrev legEvaluatedSquare (hl : exactMarkedTriangleFamily K a v l) :=
  apexSquare (legTet K a v l j) ≫ evalAtVertex (legTetPoint K a v l j hl) _ ≫ moveValue (legTet_target K a v l j)

/-- After cancelling the exact strict sides of the unlifted square,
the upper pointed triangle has the literal canonical forward path class. -/
theorem originalMarkedLeg_upperPath (hl : exactMarkedTriangleFamily K a v l) :
    ∃ h : Edge (sourceApexPoint K a v) (sourceApexPoint K j.obj.left (j.obj.hom.hom.left ≫ v)),
      squareSide 0 0 ≫ legEvaluatedSquare K a v l j hl = SSet.yonedaEquiv.symm h.edge ∧
      homMk h = homMk (originalSourceRefinementPath K j.obj.hom v) := by
  let Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  let : Y.KanComplex := (spaces.vertexEquiv _).property
  let T := legTet K a v l j
  have h₂ : spaces.{u+1}.δ 2 T = (spacesTriangleOfHom (actualSourceStagePointMap K a v)
      (spacesHom (originalComponentLeg K a))).simplex := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, (originalMarkedLegTetrahedron_strict_faces K a v l hl j).1,
      Equiv.apply_symm_apply]
  have h₃ := legTet_marked K a v l j hl
  have hc₂ : ∃ z, (spaces.{u+1}.δ 2 T).map (node 0) (node 2) = SSet.const z := by
    rw [h₂]
    exact strictTriangleMap_const _ _
  have hc₃ : ∃ z, (spaces.{u+1}.δ 3 T).map (node 0) (node 2) = SSet.const z := by
    rw [h₃]
    exact strictTriangleMap_const _ _
  refine squareLegOppositeClass (originalSourceRefinementPath K j.obj.hom v)
    (legEvaluatedSquare K a v l j hl) (originalMarkedLeg_forwardPath K a v l j hl) ?_ ?_
  · obtain ⟨z, hz⟩ := hc₂
    change ∃ b, squareSide 1 0 ≫ apexSquare T ≫ _ = SSet.const b
    rw [← Category.assoc, (apexSquare_side_direct T).1, triangleInterval, Category.assoc, hz]
    simp only [SSet.comp_const, SSet.const_comp]
    exact ⟨_, rfl⟩
  · obtain ⟨z, hz⟩ := apexSquare_side_constant T hc₃
    change ∃ b, squareSide 1 1 ≫ apexSquare T ≫ _ = SSet.const b
    rw [← Category.assoc, hz, SSet.const_comp]
    exact ⟨_, rfl⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
