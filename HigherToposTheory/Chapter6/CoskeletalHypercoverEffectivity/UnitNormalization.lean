module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Normalizing the rectified unit

Effective epimorphisms of a quasicategory are invariant under composing with an
equivalence on either side, in the homotopy category. This lets the rectified unit
representative of HTT 6.5.3.9 be compared with the original unit.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

set_option backward.isDefEq.respectTransparency false

/-- A rectified unit obtained by postcomposing by an automorphism gives the
same effective-epimorphism test as the original unit. -/
theorem effectiveEpimorphism_iff_of_unitNormalization {X : SSet.{u}} [X.Quasicategory]
    {a b b' : X _⦋0⦌} {f : X.Edge a b} {g : X.Edge a b'} (v : X.Edge b b')
    (h : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk v = HomotopyCategory.homMk g)
    (hv : IsIso (HomotopyCategory.homMk v)) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism g := by
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  let kOrd : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by
      rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
      revert ha hb
      revert a b a' b'
      decide⟩
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    ordinalProductMap kOrd ≫ SSet.yonedaEquiv.symm σ.simplex
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hsq := areHomotopic_of_square B (fun z ↦ by
    rcases stdSimplex_one_vertex_cases z with rfl | rfl
    · rw [← Category.assoc, hv₀, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, hv₁, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
      exact isEquivalenceEdge_yonedaEquiv_symm v hv)
  apply isEffectiveEpimorphism_iff_of_areHomotopic
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, σ.d₁] at hsq


/-- Precomposing with an equivalence preserves the effective-epimorphism
condition, using the actual equivalence of arrows. -/
theorem effectiveEpimorphism_iff_of_precomp_equivalence {X : SSet.{u}} [X.Quasicategory]
    {a a' b : X _⦋0⦌} (v : X.Edge a a') {f : X.Edge a' b} {g : X.Edge a b}
    (h : HomotopyCategory.homMk v ≫ HomotopyCategory.homMk f = HomotopyCategory.homMk g)
    (hv : IsIso (HomotopyCategory.homMk v)) :
    IsEffectiveEpimorphism g ↔ IsEffectiveEpimorphism f := by
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  let kOrd : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 1 then 2 else if p.2 = 0 then 0 else 1, by
      rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
      revert ha hb
      revert a b a' b'
      decide⟩
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    ordinalProductMap kOrd ≫ SSet.yonedaEquiv.symm σ.simplex
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hsq := areHomotopic_of_square B (fun z ↦ by
    rcases stdSimplex_one_vertex_cases z with rfl | rfl
    · rw [← Category.assoc, hv₀, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
      exact isEquivalenceEdge_yonedaEquiv_symm v hv
    · rw [← Category.assoc, hv₁, SSet.const_comp]
      exact isEquivalenceEdge_const _)
  apply isEffectiveEpimorphism_iff_of_areHomotopic
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁, σ.d₀] at hsq

end HigherToposTheory.CoskeletalHypercoverEffectivity
