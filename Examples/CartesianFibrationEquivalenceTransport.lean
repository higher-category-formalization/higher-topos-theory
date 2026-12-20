module

import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

open CartesianIntervalCorrespondence

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev X := I ⊗ coherentIso.{0}
private abbrev s : X ⟶ I := fst I coherentIso

private def y (a : coherentIso.{0} _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ X :=
  lift (stdSimplex.δ (0 : Fin 2)) (SSet.const a)

private theorem projection_not_mono : ¬ Mono s := by
  intro hm
  have h : y coherentIso.x₀ = y coherentIso.x₁ := (cancel_mono s).1 (by simp [y])
  have he := congrArg (fun m ↦ m ≫ snd I coherentIso) h
  have hc : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ coherentIso) =
      SSet.const coherentIso.x₁ := by simpa [y] using he
  exact coherentIso_x₀_ne_x₁ (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hc)

/-- The walking-isomorphism cylinder projection is a nonmonic equivalence over the
interval. Transport from the identity gives actual lifts of the nondegenerate edge. -/
example :
    ¬ Mono s ∧
      (∃ e : I ⟶ X, stdSimplex.δ (0 : Fin 2) ≫ e = y coherentIso.x₀ ∧
        e ≫ s = 𝟙 I ∧ IsCartesianEdge s e) ∧
      (∃ e : I ⟶ X,
        stdSimplex.δ (1 : Fin 2) ≫ e =
          lift (stdSimplex.δ (1 : Fin 2)) (SSet.const coherentIso.x₁) ∧
        e ≫ s = 𝟙 I ∧ IsCocartesianEdge s e) := by
  have hs : categoricalFibrations s ∧ categoricalEquivalences s := by
    change (categoricalFibrations ⊓ categoricalEquivalences) s
    rw [categoricalFibrations_inf_categoricalEquivalences]
    exact coherentIso.rlp_cylinder_fst I
  have hidFib : categoricalFibrations (𝟙 I) := categoricalFibrations.id_mem _
  have hidCo : IsCocartesianFibration (𝟙 I) := by
    change IsCartesianFibration (opFunctor.map (𝟙 I))
    have hid : opFunctor.map (𝟙 I) = 𝟙 I.op := opFunctor.map_id _
    rw [hid]
    exact isCartesianFibration_of_isIso _
  have hCart : IsCartesianFibration s := by
    simpa only [Category.comp_id] using
      (isCartesianFibration_iff_of_equivalence_over s (𝟙 I) hidFib
        (by simpa only [Category.comp_id] using hs.1) hs.2).2
        (isCartesianFibration_of_isIso (𝟙 I))
  have hCo : IsCocartesianFibration s := by
    simpa only [Category.comp_id] using
      (isCocartesianFibration_iff_of_equivalence_over s (𝟙 I) hidFib
        (by simpa only [Category.comp_id] using hs.1) hs.2).2 hidCo
  refine ⟨projection_not_mono, hCart.2 (𝟙 I) (y coherentIso.x₀) (by simp [y]), ?_⟩
  exact ((isCocartesianFibration_iff_exists_isCocartesianEdge s).1 hCo).2 (𝟙 I)
    (lift (stdSimplex.δ (1 : Fin 2)) (SSet.const coherentIso.x₁)) (by simp)

end

end HigherToposTheory.Examples
