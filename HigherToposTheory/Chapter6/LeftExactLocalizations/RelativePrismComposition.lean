module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherToposTheory.Chapter2.MinimalModels

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Compose the two supplied cylinders relative to a prescribed triangle of
diagrams on a subobject of the parameter simplicial set. -/
theorem exists_cylinderTriangle_relative {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i]
    (F G : B ⊗ (Δ[1] : SSet.{u}) ⟶ C) (h : SSet.ι₁ ≫ F = SSet.ι₀ ≫ G)
    (Q : A ⊗ (Δ[2] : SSet.{u}) ⟶ C)
    (hQ₂ : (A ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q = (i ▷ (Δ[1] : SSet.{u})) ≫ F)
    (hQ₀ : (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q = (i ▷ (Δ[1] : SSet.{u})) ≫ G) :
    ∃ T : B ⊗ (Δ[2] : SSet.{u}) ⟶ C,
      (B ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = F ∧
      (B ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = G ∧ (i ▷ (Δ[2] : SSet.{u})) ≫ T = Q := by
  let J := (Λ[2, 1] : SSet.{u})
  let j : J ⟶ Δ[2] := (horn 2 1).ι
  let H := innerHornGlue F G h
  have hδ₂ : stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{u} ≫ j := by simp [j]
  have hδ₀ : stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{u} ≫ j := by simp [j]
  have w : (i ▷ J) ≫ H = (A ◁ j) ≫ Q := by
    apply (horn₂₁.isPushout.map (tensorLeft A)).hom_ext
    · change (A ◁ horn₂₁.ι₀₁) ≫ (i ▷ J) ≫ H = (A ◁ horn₂₁.ι₀₁) ≫ (A ◁ j) ≫ Q
      rw [whisker_exchange_assoc, whiskerLeft_ι₀₁_innerHornGlue,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hδ₂, hQ₂]
    · change (A ◁ horn₂₁.ι₁₂) ≫ (i ▷ J) ≫ H = (A ◁ horn₂₁.ι₁₂) ≫ (A ◁ j) ≫ Q
      rw [whisker_exchange_assoc, whiskerLeft_ι₁₂_innerHornGlue,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hδ₀, hQ₀]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let top := P.isPushout.desc H Q w
  have hi : HasLiftingProperty P.ι (terminal.from C) :=
    (innerFibration_iff_innerHorn_pushoutProduct (terminal.from C)).1 inferInstance i
  have sq : CommSq top P.ι (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hH : (B ◁ j) ≫ sq.lift = H := by
    change ((curriedTensor SSet).obj B).map j ≫ sq.lift = H
    rw [← P.inl_ι, Category.assoc, sq.fac_left]
    exact P.isPushout.inl_desc _ _ _
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · rw [hδ₂, MonoidalCategory.whiskerLeft_comp, Category.assoc, hH]
    exact whiskerLeft_ι₀₁_innerHornGlue F G h
  · rw [hδ₀, MonoidalCategory.whiskerLeft_comp, Category.assoc, hH]
    exact whiskerLeft_ι₁₂_innerHornGlue F G h
  · change ((curriedTensor SSet).map i).app Δ[2] ≫ sq.lift = Q
    rw [← P.inr_ι, Category.assoc, sq.fac_left]
    exact P.isPushout.inr_desc _ _ _

end HigherToposTheory
