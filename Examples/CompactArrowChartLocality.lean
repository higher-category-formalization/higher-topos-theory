module

public import HigherToposTheory.Chapter7.CompactArrowChartLocality

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.SectionPresentabilityAmbient
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! A compact two-point value descends along the nondiscrete diagram from the empty space to
the point. The cone tip is the point and its cover map is the identity. -/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso simplicialJoinStdIso_inl
  simplicialJoinStdIso_inr simplicialJoinStdIso_naturality simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInr)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.CompactArrowChartLocality

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private abbrev Y : SSet.{1} := spaces.{0}
private abbrev empty : Y _⦋0⦌ := spaces.ofKan (discreteKan PEmpty)
private abbrev point : Y _⦋0⦌ := spaces.ofKan (discreteKan (Fin 1))
private abbrev twoPoints : Y _⦋0⦌ := spaces.ofKan (discreteKan (Fin 2))

private def moving : (Δ[1] : SSet.{1}) ⟶ Y :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom
    (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))).edge

private def walkingCone : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ Δ[1] :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private theorem walkingCone_base :
    simplicialRightConeDiagram.app (Δ[1] : SSet.{1}) ≫ walkingCone = 𝟙 _ := by
  change simplicialJoinInl (Δ[1] : SSet.{1}) Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) = 𝟙 (Δ[1] : SSet.{1})
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      𝟙 ⦋1⦌ := by decide
  rw [h, CategoryTheory.Functor.map_id]

private theorem walkingCone_terminal :
    simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ walkingCone =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  change simplicialJoinBifunctor.map
      (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫
    ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) = _
  have hn := simplicialJoinStdIso_naturality.{1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hn
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp]
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫
      SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  rw [h, Functor.map_comp, ← Category.assoc]
  change _ ≫ stdSimplex.δ (0 : Fin 2) = _
  rw [stdSimplex.δ_zero_eq_const]
  exact SSet.comp_const _ _

private def c : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ Y := walkingCone ≫ moving

private theorem c_move (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ moving) = if i = 0 then point else empty := by
  fin_cases i
  · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ moving) = point
    rw [moving, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.tgt_eq]
    rfl
  · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ moving) = empty
    rw [moving, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.src_eq]
    rfl

private theorem c_base : simplicialRightConeDiagram.app (Δ[1] : SSet.{1}) ≫ c = moving := by
  rw [c, ← Category.assoc, walkingCone_base, Category.id_comp]

private theorem c_apex : colimitConeApex c = point := by
  change SSet.yonedaEquiv (simplicialJoinInr (Δ[1] : SSet.{1}) Δ[0] ≫
    ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫ moving) = _
  rw [← Category.assoc (simplicialJoinInr _ _), ← Category.assoc (simplicialJoinInr _ _),
    simplicialJoinStdIso_inr, ← Functor.map_comp]
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  rw [h]
  exact c_move 0

private theorem c_colimit : IsColimitDiagram c := by
  apply (isColimitDiagram_restrict_iff isCofinal_terminalEndpoint c).2
  have h₁ : moving.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = point := by
    have h := c_move 0
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  change IsColimitDiagram (simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ c)
  have hCone : simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ c =
      SSet.const point :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moving) walkingCone_terminal).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const h₁)))
  exact (congrArg (IsColimitDiagram (K := (Δ[0] : SSet.{1}))) hCone).mpr
    (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) point)

/-- The chart diagram really has the empty space and the point at its two vertices. -/
private theorem moving_cover_vertices :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ simplicialRightConeDiagram.app Δ[1] ≫ c) = empty ∧
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ simplicialRightConeDiagram.app Δ[1] ≫ c) = point := by
  rw [c_base]
  exact ⟨c_move 1, c_move 0⟩

/-- A finite constant value descends along the actual nondiscrete effective-epimorphic cover. -/
theorem twoPoints_descend_along_moving_cover :
    ∃ q : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ spaces.{0}, IsColimitDiagram q ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ simplicialRightConeDiagram.app Δ[1] ≫ q) ≠
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ simplicialRightConeDiagram.app Δ[1] ≫ q) ∧
      IsEtaleLocallyConstantCompact (Z := spaces.{0}) (spaces.ofKan (discreteKan (Fin 2))) := by
  refine ⟨c, c_colimit, ?_, ?_⟩
  · rw [moving_cover_vertices.1, moving_cover_vertices.2]
    intro h
    have hKan : discreteKan PEmpty = discreteKan (Fin 1) := by
      simpa only [spaces.ofKan, Equiv.apply_symm_apply] using congrArg spaces.vertexEquiv h
    have hObj := congrArg (fun (K : KanCat.{0}) ↦ K.obj _⦋0⦌) hKan
    exact PEmpty.elim (cast hObj.symm (0 : Fin 1))
  · have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := small_stdSimplex_one_ambient
    have hC : IsCompactObject.{1, 0} twoPoints := isCompactObject_of_finite_discreteKan (Fin 2)
    let e : Y.Edge (colimitConeApex c) point := (Edge.id point).ofEq c_apex.symm rfl
    have he : IsEffectiveEpimorphism e := by
      have h : ∀ (v : Y _⦋0⦌) (hv : v = point), IsEffectiveEpimorphism ((Edge.id point).ofEq hv.symm rfl) := by
        rintro _ rfl
        convert isEffectiveEpimorphism_id point using 1
        exact Edge.ext rfl
      exact h _ c_apex
    refine IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover isInfinityTopos_spaces c c_colimit
      (isFinal_ofKan_discreteKan (Fin 1)) e he fun k ↦ ?_
    obtain ⟨π, hπ, -⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice
      ((simplicialRightConeDiagram.app Δ[1] ≫ c).app (op ⦋0⦌) k)
    refine ⟨π, hπ, ?_⟩
    exact IsEtaleLocallyConstantCompact.of_constant π hC

end

end HigherToposTheory.Examples.CompactArrowChartLocality
