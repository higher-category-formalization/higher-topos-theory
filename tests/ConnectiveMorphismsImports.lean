module

import HigherToposTheory.Chapter6.ConnectiveMorphisms

/-!
A `module` import of `HigherToposTheory.Chapter6.ConnectiveMorphisms` exposes its public
declarations. The module `HigherToposTheory.Chapter6.SelfProductSquares` is only used in proofs, but
the vocabulary of the statements on pullback squares is available.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.mono, ``isNConnective_of_isIso, ``isNConnective_iff_of_homMk_eq,
    ``ConnectivityAmbient.isEffectiveEpimorphism_iff_injective,
    ``ConnectivityAmbient.isEffectiveEpimorphism_comp,
    ``ConnectivityAmbient.isEffectiveEpimorphism_of_comp,
    ``ConnectivityAmbient.isNConnective_of_isPullbackSquare,
    ``ConnectivityAmbient.isNConnective_iff_of_isPullbackSquare,
    ``ConnectivityAmbient.isNConnective_comp, ``ConnectivityAmbient.isNConnective_iff_comp,
    ``ConnectivityAmbient.isNConnective_iff_of_compStruct,
    ``ConnectivityAmbient.isNConnective_succ_of_comp,
    ``ConnectivityAmbient.isNConnective_of_comp_of_succ,
    ``IsInfinityTopos.isNConnective_iff_of_compStruct,
    ``IsInfinityTopos.isNConnective_of_isPullbackSquare]

-- Compositions of several morphisms can be formed from the exposed statements alone.
example {C : SSet.{u}} (hC : ConnectivityAmbient C) {x y z w : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {k : Edge z w} {gk : Edge y w} {h : Edge x w} (h₁ : homMk g ≫ homMk k = homMk gk)
    (h₂ : homMk f ≫ homMk gk = homMk h) (hf : IsNConnective 3 f) (hg : IsNConnective ⊤ g)
    (hk : IsNConnective 3 k) : IsNConnective 2 h :=
  (hC.isNConnective_comp h₂ hf (hC.isNConnective_comp h₁ (hg.mono le_top) hk)).mono (by decide)
