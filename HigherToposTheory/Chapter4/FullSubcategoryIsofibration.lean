module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# Inclusions of replete full subcategories are categorical fibrations

Let `C` be an ∞-category and `P` a property of objects of `C` which is invariant under equivalence.
The inclusion in `C` of the full subcategory of the objects with property `P` is an inner fibration
and lifts equivalences, so it is a categorical fibration. HTT uses this without comment, for
instance in the proof of
[HTT Proposition 7.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=780), where a strict
pullback along such an inclusion is a homotopy pullback.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem app_zero_eq_δ {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) :
    e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = C.δ 1 (SSet.yonedaEquiv e) := by
  have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = C.δ 1 (SSet.yonedaEquiv e) :=
    stdSimplex.yonedaEquiv_δ_comp _ _
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h

private theorem app_one_eq_δ {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) :
    e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = C.δ 0 (SSet.yonedaEquiv e) := by
  have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = C.δ 0 (SSet.yonedaEquiv e) :=
    stdSimplex.yonedaEquiv_δ_comp _ _
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h

variable {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
  [P.IsClosedUnderIsomorphisms]

/-- The inclusion of a full subcategory which is closed under equivalence is an isofibration of
∞-categories. -/
theorem quasicategoryIsofibrations_fullSubcategory_ι :
    quasicategoryIsofibrations (fullSubcategory C P).ι := by
  refine (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
    ⟨innerFibration_fullSubcategory_ι P, fun a e hae he ↦ ?_⟩
  let E : Edge _ _ := Edge.mk' (SSet.yonedaEquiv e)
  have hE : IsIso (HomotopyCategory.homMk E) := (isIso_homMk_iff_nonempty_invStruct _).2 he
  -- The two ends of `e` are equivalent, and the source has the property `P`.
  have h₀ : (C.δ 1 (SSet.yonedaEquiv e)) = (SSet.yonedaEquiv a).1 := by
    have h := congrArg SSet.yonedaEquiv hae
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h
    exact h.symm
  have hP₀ : P (HomotopyCategory.mk (C.δ 1 (SSet.yonedaEquiv e))) :=
    h₀ ▸ (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv a).2
  have hP₁ : P (HomotopyCategory.mk (C.δ 0 (SSet.yonedaEquiv e))) :=
    P.prop_of_iso (asIso (HomotopyCategory.homMk E)) hP₀
  have hr : Subcomplex.range e ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices P e fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · exact (app_zero_eq_δ e).symm ▸ hP₀
    · exact (app_one_eq_δ e).symm ▸ hP₁
  refine ⟨Subcomplex.lift e hr, ?_, Subcomplex.lift_ι e hr, ?_⟩
  · rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, hae]
  · obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    have := ff.full
    have := ff.faithful
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    have : IsIso ((mapHomotopyCategory (fullSubcategory C P).ι).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (Subcomplex.lift e hr))))) := hE
    exact isIso_of_reflects_iso _ (mapHomotopyCategory (fullSubcategory C P).ι)

/-- The inclusion of a full subcategory which is closed under equivalence is a categorical
fibration. -/
theorem categoricalFibrations_fullSubcategory_ι :
    categoricalFibrations (fullSubcategory C P).ι :=
  categoricalFibrations_of_quasicategoryIsofibrations
    (quasicategoryIsofibrations_fullSubcategory_ι P)

end HigherToposTheory
