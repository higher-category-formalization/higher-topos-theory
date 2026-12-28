module

import HigherToposTheory.Chapter2.NerveCocartesianFibrations

/-! The coCartesian dual of HTT Remark 2.4.2.2, with examples and counterexamples.
Run `lake env lean -DwarningAsError=true Examples/NerveCocartesianFibrations.lean` after
building the Book. -/

open CategoryTheory HigherToposTheory SSet

universe u v

namespace NerveCocartesianFibrationsTests

/-! ### Isomorphisms and identity functors -/

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

-- Isomorphisms give coCartesian edges, for every functor.
example (F : C ⥤ D) {a b : C} (φ : a ≅ b) :
    IsCocartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ.hom)) :=
  (isCocartesianEdge_nerveMap_iff_isStronglyCocartesian F φ.hom).2 inferInstance

-- A coCartesian edge of a nerve is coCartesian in Mathlib's weaker sense.
example (F : C ⥤ D) {a b : C} (φ : a ⟶ b)
    (h : IsCocartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ))) :
    F.IsCocartesian (F.map φ) φ :=
  have := (isCocartesianEdge_nerveMap_iff_isStronglyCocartesian F φ).1 h
  inferInstance

-- Every edge is coCartesian for the nerve of the identity functor, and that nerve is a
-- coCartesian fibration: each arrow of `C` is its own lift.
theorem isStronglyCocartesian_id {a b : C} (φ : a ⟶ b) :
    (𝟭 C).IsStronglyCocartesian φ φ :=
  { toIsHomLift := IsHomLift.map (𝟭 C) φ
    universal_property' := fun g φ' _ =>
      have hφ' : φ ≫ g = φ' := IsHomLift.eq_of_isHomLift (𝟭 C) (φ ≫ g) φ'
      ⟨g, ⟨IsHomLift.map (𝟭 C) g, hφ'⟩,
        fun χ hχ =>
          have := hχ.1
          (IsHomLift.eq_of_isHomLift (𝟭 C) g χ).symm⟩ }

example : IsCocartesianFibration (nerveMap (𝟭 C)) :=
  (isCocartesianFibration_nerveMap_iff (𝟭 C)).2
    fun _ S f => ⟨S, f, isStronglyCocartesian_id f⟩

end

/-! ### The two points of the walking arrow

The functor `Fin 1 ⥤ Fin 2` picking out `1` is a Grothendieck opfibration and not a fibration:
the only arrow out of `1` is the identity, while the arrow `0 ⟶ 1` into it has no lift. The
functor picking out `0` behaves in the opposite way. So the Cartesian and coCartesian statements
are different conditions on the same nerve. -/

/-- The functor from the point to the walking arrow at its target. -/
abbrev pickOne : Fin 1 ⥤ Fin 2 :=
  (monotone_const : Monotone fun _ : Fin 1 => (1 : Fin 2)).functor

/-- The functor from the point to the walking arrow at its source. -/
abbrev pickZero : Fin 1 ⥤ Fin 2 :=
  (monotone_const : Monotone fun _ : Fin 1 => (0 : Fin 2)).functor

theorem isCocartesianFibration_nerveMap_pickOne : IsCocartesianFibration (nerveMap pickOne) := by
  rw [isCocartesianFibration_nerveMap_iff]
  intro a S f
  obtain rfl : S = 1 := le_antisymm (Fin.le_last S) (leOfHom f)
  have : pickOne.IsHomLift f (𝟙 a) := IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)
  exact ⟨a, 𝟙 a, inferInstance⟩

theorem not_isCartesianFibration_nerveMap_pickOne :
    ¬ IsCartesianFibration (nerveMap pickOne) := by
  rw [isCartesianFibration_nerveMap_iff_isFibered]
  intro _
  obtain ⟨b, φ, _⟩ := IsPreFibered.exists_isCartesian pickOne (a := 0) rfl
    (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  exact absurd (IsHomLift.domain_eq pickOne (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) φ)
    (show (1 : Fin 2) ≠ 0 by decide)

-- The nerve of `pickOne` is a coCartesian fibration and not a Cartesian fibration.
example : IsCocartesianFibration (nerveMap pickOne) ∧ ¬ IsCartesianFibration (nerveMap pickOne) :=
  ⟨isCocartesianFibration_nerveMap_pickOne, not_isCartesianFibration_nerveMap_pickOne⟩

-- The nerve of `pickZero` is not a coCartesian fibration: nothing lies over `1`.
example : ¬ IsCocartesianFibration (nerveMap pickZero) := by
  rw [isCocartesianFibration_nerveMap_iff]
  intro h
  obtain ⟨b, φ, _⟩ := h 0 1 (homOfLE (Fin.zero_le 1))
  exact absurd
    (IsHomLift.codomain_eq pickZero (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) φ)
    (show (0 : Fin 2) ≠ 1 by decide)

-- The nerve of `pickZero` is a Cartesian fibration: the only arrow into `0` is the identity.
example : IsCartesianFibration (nerveMap pickZero) := by
  rw [isCartesianFibration_nerveMap_iff_isFibered]
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  obtain rfl : R = 0 := le_antisymm (leOfHom f) (Fin.zero_le R)
  have : pickZero.IsHomLift f (𝟙 a) := IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)
  exact ⟨a, 𝟙 a, inferInstance⟩

end NerveCocartesianFibrationsTests
