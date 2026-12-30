module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion

/-!
# Localization morphisms through mapping spaces

Let `P` be a class of objects of an `∞`-category `C`. A morphism `f : a ⟶ b` exhibits `b` as a
`P`-localization of `a` ([HTT Definition
5.2.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385)) if `b` belongs to `P` and
precomposition with `f` is an equivalence `Map(b, z) ⟶ Map(a, z)` for every `z` in `P`. In
`IsLocalizationMorphism` the mapping spaces are those of the enriched homotopy category. In
`isLocalizationMorphism_iff_forall_isIso_nativePrecomposition` they are the fibres of
`C_{/z} ⟶ C`, as in the definition of local objects.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.LocalEquivalences HigherToposTheory.CovariantMappingSimplexMixedHoms
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Definition 5.2.7.6** in terms of the precomposition maps used for local objects. -/
theorem isLocalizationMorphism_iff_forall_isIso_nativePrecomposition {C : SSet.{u}}
    [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ↔
      P (HomotopyCategory.mk b) ∧ ∀ z : C _⦋0⦌, P (HomotopyCategory.mk z) →
        IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm e.edge)) := by
  have key (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) : IsIso (nativePrecomposition z f) ↔
      IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp f z)) := by
    rw [isIso_nativePrecomposition_iff_undercategoryFiberRestrict,
      isIso_map_edgePrecomp_iff_representableSectionRestriction]
    exact coneFiberRestriction_iff_representableSectionRestriction _ _ _
  have hb := (isLocalizationMorphism_iff_isIso_precompose_edge P e)
  have h := isLocalizationMorphism_iff P (SSet.yonedaEquiv.symm e.edge)
  simp only [key, map_edgePrecomp_eq_eHomWhiskerRight]
  constructor
  · intro he
    exact ⟨(hb.1 he).1, (h.1 he).2⟩
  · rintro ⟨hP, he⟩
    refine h.2 ⟨?_, he⟩
    convert hP
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

end HigherToposTheory
