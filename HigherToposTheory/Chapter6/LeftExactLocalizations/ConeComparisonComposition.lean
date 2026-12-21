module

public import HigherToposTheory.Chapter5.ArrowLimits
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

/-- Two coherent cone comparisons with a common cone can be composed over
a prescribed triangle of diagram comparisons, keeping the two short faces. -/
theorem exists_coneComparison_triangle {K X : SSet.{u}} [X.Quasicategory]
    (P : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj X)
    (F G : (Δ[1] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X)
    (hJoin : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G)
    (hF : F ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X = stdSimplex.δ (2 : Fin 3) ≫ P)
    (hG : G ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X = stdSimplex.δ (0 : Fin 3) ≫ P) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X,
      T ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X = P ∧
      stdSimplex.δ (2 : Fin 3) ≫ T = F ∧ stdSimplex.δ (0 : Fin 3) ≫ T = G := by
  let i := sJoinInr (Δ[0] : SSet.{u}) K
  have : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let R := (pre i).app X
  let : InnerFibration R := by dsimp only [R]; infer_instance
  let H := horn₂₁.isPushout.desc F G hJoin
  have hH₂ : horn₂₁.ι₀₁ ≫ H = F := horn₂₁.isPushout.inl_desc _ _ _
  have hH₀ : horn₂₁.ι₁₂ ≫ H = G := horn₂₁.isPushout.inr_desc _ _ _
  have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq H (horn 2 (1 : Fin 3)).ι R P := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, hH₂, hF, ← Category.assoc, hδ₂]
    · rw [← Category.assoc, hH₀, hG, ← Category.assoc, hδ₀]⟩
  let : HasLiftingProperty (horn.{u} 2 (1 : Fin 3)).ι R :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide))
      R (mem_innerFibrations R)
  obtain ⟨T⟩ := (HasLiftingProperty.sq_hasLift sq).exists_lift
  refine ⟨T.l, T.fac_right, ?_, ?_⟩
  · rw [← hδ₂, Category.assoc, T.fac_left, hH₂]
  · rw [← hδ₀, Category.assoc, T.fac_left, hH₀]

/-- Composing the three short cone comparisons over the given four-stage
base recovers a cone comparison over its exact long edge. The two triangles
retain the three supplied comparisons and their composite. -/
theorem exists_coneComparison_composite_three {K X : SSet.{u}} [X.Quasicategory]
    (P : (Δ[3] : SSet.{u}) ⟶ (ihom K).obj X)
    (F G H : (Δ[1] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X)
    (hFG : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G)
    (hGH : stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ H)
    (hF : F ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P)
    (hG : G ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P)
    (hH : H ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ P) :
    ∃ T₁ T₂ : (Δ[2] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X,
      stdSimplex.δ (2 : Fin 3) ≫ T₁ = F ∧
      stdSimplex.δ (0 : Fin 3) ≫ T₁ = G ∧
      stdSimplex.δ (2 : Fin 3) ≫ T₂ = stdSimplex.δ (1 : Fin 3) ≫ T₁ ∧
      stdSimplex.δ (0 : Fin 3) ≫ T₂ = H ∧
      (stdSimplex.δ (1 : Fin 3) ≫ T₂) ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ P := by
  obtain ⟨T₁, hT₁, hT₁₂, hT₁₀⟩ :=
    exists_coneComparison_triangle (stdSimplex.δ (3 : Fin 4) ≫ P) F G hFG hF hG
  have hv : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have he : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have hJoin : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T₁ =
      stdSimplex.δ (1 : Fin 2) ≫ H := by
    rw [← Category.assoc, hv, Category.assoc, hT₁₀, hGH]
  have hLong : (stdSimplex.δ (1 : Fin 3) ≫ T₁) ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ P := by
    rw [Category.assoc, hT₁, ← Category.assoc, he, Category.assoc]
  obtain ⟨T₂, hT₂, hT₂₂, hT₂₀⟩ := exists_coneComparison_triangle
    (stdSimplex.δ (1 : Fin 4) ≫ P) (stdSimplex.δ (1 : Fin 3) ≫ T₁) H hJoin hLong hH
  exact ⟨T₁, T₂, hT₁₂, hT₁₀, hT₂₂, hT₂₀, by rw [Category.assoc, hT₂]⟩

end HigherToposTheory
