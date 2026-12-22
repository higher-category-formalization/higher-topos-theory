module

import HigherToposTheory.Chapter6.ConnectedObjects

/-!
A `module` import of `HigherToposTheory.Chapter6.ConnectedObjects` exposes its public declarations
and the vocabulary of localizations used in their statements.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsConnectedObject, ``isConnectedObject_iff, ``IsTruncatedObject.neg_one_of_subsingleton,
    ``ConnectivityAmbient.isFinal_of_isTruncatedObject_zero,
    ``ConnectivityAmbient.isFinal_of_isLocalizationMorphism,
    ``IsInfinityTopos.isConnectedObject_of_bijective,
    ``IsInfinityTopos.isConnectedObject_iff_isFinal, ``IsInfinityTopos.isConnectedObject_iff_exists,
    ``IsInfinityTopos.isConnectedObject_iff_bijective]

-- If one `0`-truncation of an object is final, then all of them are.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {x y y' : X _⦋0⦌} {v : Edge x y}
    {v' : Edge x y'}
    (hv : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm v.edge))
    (hv' : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm v'.edge))
    (hy : IsFinal X y) : IsFinal X y' :=
  (hX.isConnectedObject_iff_isFinal hv').1 ((hX.isConnectedObject_iff_isFinal hv).2 hy)
