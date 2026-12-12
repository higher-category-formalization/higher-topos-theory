/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Source: https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/PiZero.lean#L65-L71
Changes: specialize the forward map of constπ₀Equiv to two labels in the localization test.
-/
import HigherToposTheory

open CategoryTheory HigherToposTheory SSet Simplicial

namespace SimplicialLocalizedVerticesTests
noncomputable section

universe u v w
variable {D : Type v} [Category.{w} D] (L : SSet.{u} ⥤ D)
  [L.IsLocalization simplicialGeometricWeakEquivalences]

-- A map out of a localized simplex forces a vertex in the target.
example (m : SimplexCategory) (X : SSet.{u}) [IsEmpty (X _⦋0⦌)] :
    IsEmpty (L.obj (stdSimplex.obj m) ⟶ L.obj X) := by
  constructor
  intro f
  obtain ⟨a, _⟩ := (localizedSimplexEquiv L m X).surjective f
  obtain ⟨x, _⟩ := π₀.mk_surjective a
  exact isEmptyElim x

-- A single 2-simplex can be read at either end, even in a non-Kan target.
example {X : SSet.{u}} (f : Δ[2] ⟶ X) :
    L.map f = localizedSimplexEquiv L ⦋2⦌ X
      (π₀.mk (f.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 3)))) ∧
    L.map f = localizedSimplexEquiv L ⦋2⦌ X
      (π₀.mk (f.app _ (stdSimplex.obj₀Equiv.symm (2 : Fin 3)))) :=
  ⟨(localizedSimplexEquiv_map L ⦋2⦌ f _).symm, (localizedSimplexEquiv_map L ⦋2⦌ f _).symm⟩

-- The endpoints of the actual walking arrow are distinct before localization.
example : (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) ≠ stdSimplex.δ 1 ∧
    L.map (stdSimplex.δ (0 : Fin 2)) = L.map (stdSimplex.δ 1) := by
  constructor
  · intro h
    have q := congrArg (fun f : Δ[0] ⟶ (Δ[1] : SSet.{u}) ↦
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h
    rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const] at q
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at q
    exact (by decide : (1 : Fin 2) ≠ 0) q
  · have h : IsIso (L.map (stdSimplex.σ (0 : Fin 1))) :=
      Localization.inverts L simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_stdSimplex _)
    rw [← cancel_mono (L.map (stdSimplex.σ (0 : Fin 1))), ← L.map_comp, ← L.map_comp]
    congr 1
    apply SSet.yonedaEquiv.injective
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

-- A positive-dimensional source still distinguishes the two discrete labels.
private abbrev two : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
private abbrev Q := simplicialGeometricWeakEquivalences.{0}.Q

example : Q.map (SSet.const (X := Δ[3]) (Y := two) false) ≠
    Q.map (SSet.const (X := Δ[3]) (Y := two) true) := by
  intro h
  have eq : π₀.mk (X := two) false = π₀.mk (X := two) true := by
    apply (localizedSimplexEquiv Q ⦋3⦌ two).injective
    rwa [localizedSimplexEquiv_mk, localizedSimplexEquiv_mk]
  let label : π₀ two → Bool := π₀.lift id fun _ _ e ↦ by
    exact Eq.trans e.src_eq.symm e.tgt_eq
  exact Bool.false_ne_true (congrArg label eq)

#print axioms HigherToposTheory.simplicialGeometricWeakEquivalences_stdSimplex
#print axioms HigherToposTheory.localizedSimplexEquiv
#print axioms HigherToposTheory.localizedSimplexEquiv_map

end
end SimplicialLocalizedVerticesTests
