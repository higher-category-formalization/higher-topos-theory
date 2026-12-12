/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Source: https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/PiZero.lean#L65-L71
Changes: specialize the forward map of constπ₀Equiv to two labels for the test.
-/
import HigherToposTheory

open CategoryTheory HigherToposTheory SSet Simplicial Opposite

universe u

namespace SimplicialGeometricComponentsTests
noncomputable section

private abbrev two : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)

private def label : π₀ two → Fin 2 :=
  π₀.lift (fun x ↦ x) fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq

-- Two distinct components stay distinct in the actual realization.
example : ¬ Joined (realizedVertex (X := two) (0 : Fin 2)) (realizedVertex (X := two) (1 : Fin 2)) := by
  intro h
  have e := (realizationComponentEquiv two).injective
    (a₁ := π₀.mk (X := two) (0 : Fin 2)) (a₂ := π₀.mk (X := two) (1 : Fin 2))
    (by rw [realizationComponentEquiv_mk, realizationComponentEquiv_mk]; exact Quotient.sound h)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg label e)

-- The two endpoints of the non-Kan walking arrow do become joined.
example : Joined (realizedVertex (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)))
    (realizedVertex (stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))) := by
  let e : (Δ[1] : SSet.{0}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 (by decide))
      (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  have h := congrArg (realizationComponentEquiv _) (π₀.sound e)
  rw [realizationComponentEquiv_mk, realizationComponentEquiv_mk] at h
  exact Quotient.exact h

-- Both coherent realizations of the join inclusions meet the H-valued test.
example {X Y : SSet.{u}} :
    SimplicialFunctor.IsFullyFaithful (coherentRealization.map (simplicialJoinInl X Y)) ∧
      SimplicialFunctor.IsFullyFaithful (coherentRealization.map (simplicialJoinInr X Y)) := by
  constructor
  · intro x y
    have := (coherentRealizationJoinFull X Y).1 x y
    exact Functor.map_isIso _ _
  · intro x y
    have := (coherentRealizationJoinFull X Y).2 x y
    exact Functor.map_isIso _ _

-- The collapse of the thickened walking arrow sends the empty descending
-- hom to a hom with a vertex. Its image in geometric H cannot be invertible.
private def collapse := SimplicialThickening.functor (OrderHom.const (Fin 2) (0 : Fin 1))

example : ¬ SimplicialFunctor.IsFullyFaithful collapse := by
  intro h
  let a : SimplicialThickening (Fin 2) := ⟨1⟩
  let b : SimplicialThickening (Fin 2) := ⟨0⟩
  let t : (collapse.obj a ⟶[SSet.{0}] collapse.obj b) _⦋0⦌ :=
    CategoryTheory.nerveEquiv.symm (thickeningEndpointPath (0 : Fin 1) 0 le_rfl)
  obtain ⟨c, _⟩ := (h.bijective_mapπ₀ a b).surjective (π₀.mk t)
  obtain ⟨s, _⟩ := π₀.mk_surjective c
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    (SimplicialThickening.Path.le (show SimplicialThickening.Path (1 : Fin 2) 0 from s.obj 0))

#print axioms HigherToposTheory.realizationComponentEquiv
#print axioms HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff
#print axioms HigherToposTheory.SimplicialFunctor.IsFullyFaithful.bijective_mapπ₀

end
end SimplicialGeometricComponentsTests
