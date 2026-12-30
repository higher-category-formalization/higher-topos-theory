module

import HigherToposTheory.Chapter6.CotopologicalLocalizations

/-!
Import and exposure check for `HigherToposTheory.Chapter6.CotopologicalLocalizations`.
-/

open CategoryTheory HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsCechNerveOf.comp_of_isLeftExact,
  ``IsQuasicategoryLeftAdjoint.exists_isCechNerveOf_of_leftExact,
  ``IsInfinityTopos.exists_isCechNerveOf,
  ``isEffectiveEpimorphism_of_forall_isIso,
  ``IsConstantConeMorphism.isIso_apexEdge,
  ``ReflectsIsoOnMonomorphisms,
  ``reflectsIsoOnMonomorphisms_of_isNConnective,
  ``ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism,
  ``ReflectsIsoOnMonomorphisms.isNConnective,
  ``ConnectivityAmbient.reflectsIsoOnMonomorphisms_iff,
  ``IsInfinityTopos.reflectsIsoOnMonomorphisms_iff,
  ``IsAccessibleLeftExactLocalization,
  ``IsCotopologicalLocalization,
  ``IsQuasicategoryLeftAdjoint.isIso_homMk_map_iff,
  ``IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff,
  ``IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff_isNConnective]

-- The statement as printed: `f` is a geometric morphism with inverse image `f.inverseImage`. The
-- hypotheses on `Y` and on colimits are part of `GeometricMorphism` and are not used.
example {X Y : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (∀ {x y : X _⦋0⦌} (s : SSet.Edge x y), IsMonomorphism s → IsIso (homMk (s.map f.inverseImage)) →
      IsIso (homMk s)) ↔
    ∀ {x y : X _⦋0⦌} (s : SSet.Edge x y), IsIso (homMk (s.map f.inverseImage)) →
      IsNConnective ⊤ s :=
  hX.reflectsIsoOnMonomorphisms_iff f.leftExact
