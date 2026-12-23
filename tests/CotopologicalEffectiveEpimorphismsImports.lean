module

import HigherToposTheory.Chapter6.CotopologicalEffectiveEpimorphisms

/-!
Import and exposure check for `HigherToposTheory.Chapter6.CotopologicalEffectiveEpimorphisms`.
-/

open CategoryTheory HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``ReflectsIsoOnMonomorphisms.isIso_map_iff_of_isMonomorphism,
  ``IsEffectiveEpimorphism.comp_monomorphism_iff_isIso,
  ``ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_of_map,
  ``ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_map_iff,
  ``reflectsIsoOnMonomorphisms_iff_forall_isEffectiveEpimorphism,
  ``ReflectsIsoOnMonomorphisms.tfae_of_factorization,
  ``ReflectsIsoOnMonomorphisms.isNConnective_map_iff,
  ``GeometricMorphism.isEffectiveEpimorphism_inverseImage_iff,
  ``GeometricMorphism.tfae_of_factorization,
  ``GeometricMorphism.isNConnective_inverseImage_iff,
  ``IsCotopologicalLocalization.isNConnective_map_iff,
  ``IsCotopologicalLocalization.isEffectiveEpimorphism_map_iff]

-- The condition on `f^*` can be given in the form (2) of HTT Proposition 6.5.2.16.
example {X Y : SSet.{u + 1}} [X.Quasicategory] (f : GeometricMorphism.{u, u + 1} Y X)
    (h : ∀ {x y : X _⦋0⦌} (s : SSet.Edge x y), IsIso (homMk (s.map f.inverseImage)) →
      IsNConnective ⊤ s) {x y : X _⦋0⦌} (s : SSet.Edge x y) :
    IsEffectiveEpimorphism (s.map f.inverseImage) ↔ IsEffectiveEpimorphism s :=
  f.isEffectiveEpimorphism_inverseImage_iff
    ((f.targetTopos.reflectsIsoOnMonomorphisms_iff f.leftExact).2 h) s
