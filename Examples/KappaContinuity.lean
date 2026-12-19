module

import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.FilteredHFinal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter2.InfinityColimits
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-! The identity diagram of the walking arrow has a colimit cocone with apex
at its terminal vertex. Its restriction to that vertex is the constant cone
on a one-point diagram. The one-point category itself also admits all small
filtered colimits, at a cardinal in an independent universe. -/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (isInitial_iff_boundary pointUndercategoryIdentity isInitial_pointUndercategoryIdentity)
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v

namespace KappaContinuityExamples

noncomputable section

private theorem colimit_constant_point {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsColimitDiagram (SSet.const (X := simplicialRightCone (Δ[0] : SSet.{u})) x) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let z : (simplicialUndercategory p) _⦋0⦌ := pointUndercategoryIdentity x
  have h : IsInfinityColimit p z := isInitial_pointUndercategoryIdentity x
  have he : (simplicialUndercategoryVertexEquiv p z).val = SSet.const x := by
    change (simplicialUndercategoryHomEquiv p (SSet.stdSimplex.obj ⦋0⦌)
      (SSet.yonedaEquiv.symm z)).val = _
    rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
    rfl
  exact (congrArg (IsColimitDiagram (K := (Δ[0] : SSet.{u}))) he).mp
    ((isInfinityColimit_iff_isColimitDiagram _ _).1 h)

/-- The 2-simplex with vertex sequence `0, 1, 1`, viewed as a cone on `Δ[1]`. -/
private def walkingArrowColimit : simplicialRightCone (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

example : simplicialRightConeDiagram.app (Δ[1] : SSet.{u}) ≫ walkingArrowColimit = 𝟙 _ := by
  change simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ ((simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) = 𝟙 (Δ[1] : SSet.{u})
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      𝟙 ⦋1⦌ := by decide
  rw [h, CategoryTheory.Functor.map_id]

private theorem restrict_walkingArrowColimit :
    simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
      walkingArrowColimit.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  change simplicialJoinBifunctor.map
      (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) =
      SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) (stdSimplex.obj₀Equiv.symm 1)
  have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hn
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp]
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫
      SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  rw [h, Functor.map_comp, ← Category.assoc]
  change _ ≫ stdSimplex.δ (0 : Fin 2) = _
  rw [stdSimplex.δ_zero_eq_const]
  exact SSet.comp_const _ _

private theorem walkingArrow_isFilteredColimit {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Δ[1] : SSet.{u}) κ ∧
      IsColimitDiagram walkingArrowColimit.{u} ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
        walkingArrowColimit.{u}) := by
  have h := (congrArg (IsColimitDiagram (K := (Δ[0] : SSet.{u})))
      restrict_walkingArrowColimit.{u}).mpr
    (colimit_constant_point (stdSimplex.obj₀Equiv.symm 1))
  exact ⟨isKappaFiltered_of_isHFinal hκ _ isHFinal_stdSimplex_one,
    (isCofinal_terminalEndpoint.isColimitDiagram_reindex_iff walkingArrowColimit).1 h, h⟩

private theorem point_has_filtered_colimits {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HasKappaFilteredColimits (Δ[0] : SSet.{u}) κ := by
  refine ⟨inferInstance, hκ, fun {K} _ p ↦ ?_⟩
  let t := stdSimplex.isTerminalObj₀.{u}
  refine ⟨t.from _, t.hom_ext _ _, ?_⟩
  unfold IsColimitDiagram IsInfinityColimit
  apply isInitial_iff_boundary.2
  intro n b _
  let W := (Δ[n + 1] : SSet.{u})
  let p₀ := simplicialJoinInl K Δ[0] ≫ t.from (simplicialRightCone K)
  let g := (simplicialUndercategoryHomEquiv p₀ W).symm
    ⟨t.from _, t.hom_ext _ _⟩
  refine ⟨g, (simplicialUndercategoryHomEquiv p₀ (∂Δ[n + 1] : SSet.{u})).injective ?_⟩
  exact Subtype.ext (t.hom_ext _ _)

example : IsKappaContinuous (𝟙 (Δ[0] : SSet.{0})) (Cardinal.aleph0.{1}) :=
  IsKappaContinuous.id (point_has_filtered_colimits Cardinal.isRegular_aleph0)

-- A pair of witnesses at distinct regular cardinals composes at the larger one.
example : IsKappaContinuous (𝟙 (Δ[0] : SSet.{0})) (ℵ₁ : Cardinal.{1}) := by
  have h₀ : IsKappaContinuous (𝟙 (Δ[0] : SSet.{0})) Cardinal.aleph0.{1} :=
    IsKappaContinuous.id (point_has_filtered_colimits Cardinal.isRegular_aleph0)
  have h₁ : IsKappaContinuous (𝟙 (Δ[0] : SSet.{0})) (ℵ₁ : Cardinal.{1}) :=
    IsKappaContinuous.id (point_has_filtered_colimits Cardinal.isRegular_aleph_one)
  simpa only [Category.comp_id, max_eq_right Cardinal.aleph0_lt_aleph_one.le] using
    h₀.comp_max h₁

-- Enlarging the bound still preserves the original colimit of a diagram with
-- a nondegenerate edge.
example {D : SSet.{0}} {F : (Δ[1] : SSet.{0}) ⟶ D}
    (hF : IsKappaContinuous F Cardinal.aleph0.{1}) :
    IsColimitDiagram (walkingArrowColimit ≫ F) := by
  have hShape : IsKappaFiltered (Δ[1] : SSet.{0}) (ℵ₁ : Cardinal.{1}) :=
    (walkingArrow_isFilteredColimit Cardinal.isRegular_aleph_one).1
  have hCone : IsColimitDiagram walkingArrowColimit.{0} :=
    (walkingArrow_isFilteredColimit Cardinal.isRegular_aleph_one.{1}).2.1
  exact (hF.of_le Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one.le).preserves_colimit
    hShape walkingArrowColimit hCone

end

end KappaContinuityExamples
