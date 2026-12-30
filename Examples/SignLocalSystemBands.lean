module

import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter7.SignLocalSystemBands

/-!
# Witnesses for homotopy-class change of base on the sign local system

Concrete witnesses for `HigherToposTheory.SignLocalSystemBands` (HTT Notation 7.2.2.22 and
Remark 7.2.2.23, Hub #3855):

1. Over `A = ℤ`, the identity lift and its negation are distinct points of the strict fiber over
   `𝟙 Base.pt` with the same `SSet.π₀` class; before `SSet.π₀`, precomposition `pre u` is bijective
   (`pre_bijective`), whereas after `SSet.π₀` the vertical automorphisms `AddEquiv.refl ℤ` and
   `AddEquiv.neg ℤ` collapse to the same component (`vertical_cancellation_fails`).
2. Over `A = Fin 1 → ℤ` (a non-`ℤ` abelian group isomorphic to `ℤ`), `Lift (Fin 1 → ℤ)` is
   inhabited and the unique-factorization and ordinary `Functor.IsCartesian` obstructions hold
   non-vacuously.
3. On nerves (via HTT Remark 2.4.2.2), we witness two separate facts: the mapping-groupoid
   projection `projection : Lift ℤ ⥤ Base` induces a Cartesian fibration on nerves, whereas the
   walking-arrow homotopy-class projection `homotopyProjection ℤ` does not.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.SignLocalSystemBands

namespace HigherToposTheory.Examples.SignLocalSystemBands

/-- Concrete witness over `ℤ`: two distinct strict-fiber lifts with the same `π₀`-class, no arrow
over `𝟙 Base.pt`, bijective vertical precomposition before `SSet.π₀` (`pre_bijective`), and two
distinct vertical automorphisms collapsing to the same class after `SSet.π₀`. -/
example :
    ∃ (u v : Lift ℤ), u ≠ v ∧ component u = component v ∧
      (¬ ∃ f : u ⟶ v, projection.map f = (𝟙 Base.pt)) ∧
      Function.Bijective (pre u) ∧
      flip u = AddEquiv.neg ℤ ∧
      pre u (flip u) = v ∧
      component (pre u (flip u)) = component (pre u (AddEquiv.refl ℤ)) := by
  let u : Lift ℤ := ⟨AddEquiv.refl ℤ⟩
  let v : Lift ℤ := transport true u
  have hne : u ≠ v := by
    intro h
    have h1 := congrArg (fun z : Lift ℤ ↦ z.e 1) h
    simp [u, v, transport, sign] at h1
  have hflip : SignLocalSystemBands.flip u = AddEquiv.neg ℤ :=
    AddEquiv.ext fun _ ↦ rfl
  exact ⟨u, v, hne, components_eq u v, fun ⟨f, hf⟩ ↦ hne (prior_to_pi_zero u v f hf),
    pre_bijective u, hflip, pre_flip u, components_eq _ _⟩

/-- Non-vacuous witness on a second abelian group `Fin 1 → ℤ`: `Lift (Fin 1 → ℤ)` is inhabited, so
`HomotopyTotal.source ⟶ HomotopyTotal.target` is genuinely nonempty, yet its unique morphism fails
Mathlib's `Functor.IsCartesian` and `not_unique_any_class` applies to it. -/
example :
    ∃ φ : (HomotopyTotal.source : HomotopyTotal (Fin 1 → ℤ)) ⟶ .target,
      ¬ (homotopyProjection (Fin 1 → ℤ)).IsCartesian baseArrow φ ∧
      ∃ v : Lift (Fin 1 → ℤ), component v = φ ∧
        ¬ ∃! vertical : (Fin 1 → ℤ) ≃+ (Fin 1 → ℤ),
          component (pre v vertical) = φ := by
  let e : (Fin 1 → ℤ) ≃+ ℤ :=
    { toFun := fun f ↦ f 0
      invFun := fun n _ ↦ n
      left_inv := fun f ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let u : Lift (Fin 1 → ℤ) := ⟨e⟩
  let φ : (HomotopyTotal.source : HomotopyTotal (Fin 1 → ℤ)) ⟶ .target := component u
  exact ⟨φ, not_isCartesian_homotopyProjection (Fin 1 → ℤ) φ, not_unique_any_class φ⟩

/-- Nerve-level witnesses via HTT Remark 2.4.2.2 for two separate functors: the mapping-groupoid
projection `projection : Lift ℤ ⥤ Base` induces a Cartesian fibration on nerves, whereas the
walking-arrow homotopy-class projection `homotopyProjection ℤ` does not. -/
example :
    IsCartesianFibration (nerveMap (projection (A := ℤ))) ∧
      ¬ IsCartesianFibration (nerveMap (homotopyProjection ℤ)) := by
  refine ⟨?_, ?_⟩
  · exact (isCartesianFibration_nerveMap_iff_isFibered (projection (A := ℤ))).2
      (projection_isFibered (A := ℤ))
  · rw [isCartesianFibration_nerveMap_iff_isFibered]
    exact not_isFibered_homotopyProjection ℤ

end HigherToposTheory.Examples.SignLocalSystemBands
