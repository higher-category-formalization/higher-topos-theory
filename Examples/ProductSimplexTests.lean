module

import HigherToposTheory.Chapter2.ProductSimplexTests
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev base : SSet.{0} := (Λ[2, 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})

private noncomputable abbrev projection : (base ⊗ coherentIso.{0}) ⟶ base :=
  fst _ _

-- The comparison identifies two vertices over a point of the product.
example : SimplicialMap.IsCategoricalEquivalence projection ∧
    ¬ Function.Injective (projection.app (op ⦋0⦌)) := by
  have hp := coherentIso.rlp_cylinder_fst base
  refine ⟨categoricalEquivalence_of_productSimplexTests projection (𝟙 base) ?_, ?_⟩
  · intro m n a b
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalence_of_rlp_monomorphisms
    exact (monomorphisms SSet.{0}).rlp.of_isPullback
      (isPullback_baseChangeMap (p := projection ≫ 𝟙 base) rfl (a ⊗ₘ b)) hp
  · let x : (Δ[0] : SSet.{0}) ⟶ (Λ[2, 1] : SSet.{0}) :=
      stdSimplex.δ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 0 (by decide)
    let y : (Δ[0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := stdSimplex.δ (0 : Fin 2)
    let b : (Δ[0] : SSet.{0}) ⟶ base := lift x y
    let a₀ := lift b (SSet.const coherentIso.x₀)
    let a₁ := lift b (SSet.const coherentIso.x₁)
    intro h
    have hPoints : SSet.yonedaEquiv a₀ = SSet.yonedaEquiv a₁ := h (by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst])
    have hMaps := SSet.yonedaEquiv.injective hPoints
    have hEndpoints := congrArg (· ≫ snd base coherentIso.{0}) hMaps
    change lift b (SSet.const coherentIso.x₀) ≫ snd base coherentIso.{0} =
      lift b (SSet.const coherentIso.x₁) ≫ snd base coherentIso.{0} at hEndpoints
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hEndpoints
    have hz := congrArg (fun f ↦ SSet.yonedaEquiv f) hEndpoints
    simp only [SSet.yonedaEquiv_const] at hz
    exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (v.obj 0)) hz)

-- The test applies to the pullback of an interval cylinder along a horn inclusion.
example :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap
      (r := fst (Δ[2] : SSet.{0}) coherentIso.{0})
      (q := 𝟙 (Δ[2] : SSet.{0})) rfl (horn 2 (2 : Fin 3)).ι) := by
  let Z := (Δ[2] : SSet.{0})
  let r := fst Z coherentIso.{0}
  apply (categoricalEquivalence_baseChangeMap_iff_simplex_tests r (𝟙 Z)).2
  intro n v
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact (monomorphisms SSet.{0}).rlp.of_isPullback
    (isPullback_baseChangeMap (p := r ≫ 𝟙 Z) rfl v) (coherentIso.rlp_cylinder_fst Z)
