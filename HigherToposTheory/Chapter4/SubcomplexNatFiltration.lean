module

public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# Sequential filtrations by simplicial subsets

Several proofs of Chapter 4 exhaust a simplicial set `X` by a chain of simplicial subsets
`U 0 ⊆ U 1 ⊆ ⋯` and show that each step `U n ⊆ U (n + 1)` lies in a class `W` of maps, in order
to conclude that `U 0 ⊆ X` lies in `W`: the spine of `N(ℤ≥0)` in the proof of
[HTT Proposition 4.4.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=315), and
`Ret ⊆ Idem⁺` in
[HTT Proposition 4.4.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=323).
This module states that step once.

* `Subcomplex.natFiltrationComposition`: the inclusion `U 0 ⊆ ⨆ n, U n` is the transfinite
  composition of shape `ℕ` of the inclusions `U n ⊆ U (n + 1)`.
* `Subcomplex.homOfLE_iSup_mem_of_succ`: if `W` is stable under transfinite compositions of
  shape `ℕ` and contains every step, it contains `U 0 ⊆ ⨆ n, U n`.
* `Subcomplex.ι_mem_of_iSup_eq_top`: if moreover the chain exhausts `X`, then `W` contains the
  inclusion of `U 0` into `X`.

The marked analogue is `MarkedSSet.comapHomOfLE_iSup_mem_of_succ` in
`HigherToposTheory.Chapter3.MarkedPrismGenerators`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.Subcomplex

open SSet

variable {X : SSet.{u}} (W : MorphismProperty SSet.{u}) (U : ℕ →o X.Subcomplex)

/-- The inclusion of the first stage of an `ℕ`-indexed chain of simplicial subsets into the
union of the chain is the transfinite composition of the inclusions of consecutive stages. -/
noncomputable def natFiltrationComposition
    (hU : ∀ n, W (Subcomplex.homOfLE (U.monotone (Nat.le_succ n)))) :
    W.TransfiniteCompositionOfShape ℕ (Subcomplex.homOfLE (le_iSup U 0)) where
  F := U.monotone.functor ⋙ Subcomplex.toSSetFunctor
  isoBot := Iso.refl _
  incl := _
  isColimit := isColimitOfPreserves Subcomplex.toSSetFunctor
    (CompleteLattice.colimitCocone U.monotone.functor).isColimit
  map_mem n _ := hU n

/-- If each step of an `ℕ`-indexed chain `U` of simplicial subsets lies in a class `W` that is
stable under transfinite compositions of shape `ℕ`, so does the inclusion of `U 0` into the
union. -/
theorem homOfLE_iSup_mem_of_succ [W.IsStableUnderTransfiniteCompositionOfShape ℕ]
    (hU : ∀ n, W (Subcomplex.homOfLE (U.monotone (Nat.le_succ n)))) :
    W (Subcomplex.homOfLE (le_iSup U 0)) :=
  W.transfiniteCompositionsOfShape_le ℕ _ (natFiltrationComposition W U hU).mem

/-- The case of `homOfLE_iSup_mem_of_succ` where the chain starts at `S` and exhausts `X`: the
inclusion of `S` into `X` lies in `W`. -/
theorem ι_mem_of_iSup_eq_top [W.IsStableUnderTransfiniteCompositionOfShape ℕ]
    (hU : ∀ n, W (Subcomplex.homOfLE (U.monotone (Nat.le_succ n)))) {S : X.Subcomplex}
    (h₀ : U 0 = S) (hU' : ⨆ n, U n = ⊤) : W S.ι := by
  subst h₀
  let e : Arrow.mk (Subcomplex.homOfLE (le_iSup U 0)) ≅ Arrow.mk (U 0).ι :=
    Arrow.isoMk (Iso.refl _) (Subcomplex.eqToIso hU' ≪≫ Subcomplex.topIso X)
  exact W.transfiniteCompositionsOfShape_le ℕ _
    ((natFiltrationComposition W U hU).ofArrowIso e).mem

end HigherToposTheory.Subcomplex
