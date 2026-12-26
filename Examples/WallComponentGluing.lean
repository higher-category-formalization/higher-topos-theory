module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.WallComponentGluing

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (componentSubcomplex)
open scoped Simplicial

private abbrev wallTwoPoints := discreteKan (Fin 2)

private theorem finite_twoPoints : wallTwoPoints.obj.Finite := by
  let : wallTwoPoints.obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    cases n with
    | zero => omega
    | succ k =>
      apply Set.eq_univ_of_forall
      intro x
      exact σ_mem_degenerate (X := wallTwoPoints.obj) (0 : Fin (k + 1)) x⟩
  apply SSet.finite_of_hasDimensionLT _ 1
  intro i _
  let f : wallTwoPoints.obj.nonDegenerate i → Fin 2 := fun x ↦ x.val
  exact Finite.of_injective f (fun _ _ h ↦ Subtype.ext h)

/-- The two distinct components of the discrete two-point space have finite models. Their
component models give a finite model of the entire original space. -/
example :
    π₀.mk (X := wallTwoPoints.obj) (0 : Fin 2) ≠ π₀.mk (X := wallTwoPoints.obj) (1 : Fin 2) ∧
      ∃ K : SSet, K.Finite ∧ ∃ f : K ⟶ wallTwoPoints.obj, simplicialGeometricWeakEquivalences f := by
  constructor
  · intro h
    have h' := congrArg (π₀DiscreteKanEquiv (Fin 2)) h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · let : wallTwoPoints.obj.Finite := finite_twoPoints
    have hCompact := isCompactObject_spaces_of_finite wallTwoPoints (𝟙 wallTwoPoints.obj)
      (simplicialGeometricWeakEquivalences.of_isIso _)
    apply exists_finite_originalKan_model_of_component_models wallTwoPoints hCompact
    intro c
    refine ⟨(kanComponent wallTwoPoints c).obj, ?_,
      𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩
    let A : wallTwoPoints.obj.Subcomplex := componentSubcomplex (· = c)
    change (A : SSet).Finite
    let : Mono A.ι := (NatTrans.mono_iff_mono_app _).2 fun _ ↦
      (mono_iff_injective _).2 Subtype.val_injective
    exact SSet.finite_of_mono A.ι
