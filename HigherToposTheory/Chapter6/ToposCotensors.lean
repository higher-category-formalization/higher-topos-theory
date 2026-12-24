module

public import HigherToposTheory.Chapter6.GeometricMorphismDuality
public import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.IndAmbientCones

/-!
# Cotensors of ∞-topoi over small ∞-categories

[HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614) states that the ∞-category of ∞-topoi is
cotensored over small ∞-categories: for an ∞-topos `X` and a small ∞-category
`C` there is an ∞-topos `Mor(C, X)` with a functor `e : C → Fun_*(Mor(C, X), X)`
such that composition with `e` is an equivalence
`Fun_*(Y, Mor(C, X)) → Fun(C, Fun_*(Y, X))` for every ∞-topos `Y`.

This module records:

- `IsToposCotensor e`: the universal property `(∗)` of HTT 6.3.4.9 for a map
  `e : C ⟶ Fun_*(M, X)`, using the literal composition map
  `geometricPostcomposition e Y`;
- `ToposCotensorStatement`: the printed statement of HTT 6.3.4.9;
- `SmallColimitCompletionStatement`: the statement of HTT Lemma 6.3.4.2
  (with clause (2) as corrected in the erratum on Hub issue #3333), spelled out
  over the vocabulary already on the Book. It is the exact statement of the
  completion theorem of Hub issue #3329, whose proof is not yet on the Book,
  and is used here only as an explicit hypothesis;
- `isToposCotensor_iff_algebraicPrecomposition`: the universal property can be
  checked on algebraic morphisms (left adjoints), which is the form used in the
  printed proof via HTT Theorem 5.1.5.6 and Proposition 6.1.5.2.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### The universal property of HTT Proposition 6.3.4.9 -/

-- The smallness bound `u` of the test ∞-topoi stays separate from the ambient level.
set_option linter.checkUnivs false in
/-- **The universal property `(∗)` of HTT Proposition 6.3.4.9.** For every
∞-topos `Y`, composition with `e : C ⟶ Fun_*(M, X)` is a categorical equivalence
`Fun_*(Y, M) ⟶ Fun(C, Fun_*(Y, X))`. -/
@[expose] def IsToposCotensor {C M X : SSet.{max (u + 1) v}}
    (e : C ⟶ (geometricMorphisms M X : SSet.{max (u + 1) v})) : Prop :=
  ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], IsInfinityTopos.{u, v} Y →
    SSet.categoricalEquivalences (geometricPostcomposition e Y)

/-- The small ∞-category `C : SSet.{u}` in the common ambient universe of the
∞-topoi `IsInfinityTopos.{u, v}`. -/
abbrev ambientSmall (C : SSet.{u}) : SSet.{max (u + 1) v} :=
  PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C)

/-- **HTT Proposition 6.3.4.9** (statement). For every ∞-topos `X` and every
small ∞-category `C` there are an ∞-topos `M = Mor(C, X)` and a functor
`e : C ⟶ Fun_*(M, X)` with the universal property `(∗)`. -/
@[expose] def ToposCotensorStatement : Prop :=
  ∀ (X : SSet.{max (u + 1) v}) [X.Quasicategory], IsInfinityTopos.{u, v} X →
    ∀ (C : SSet.{u}) [C.Quasicategory],
      ∃ (M : SSet.{max (u + 1) v}) (_ : M.Quasicategory)
        (e : ambientSmall.{u, v} C ⟶ (geometricMorphisms M X : SSet.{max (u + 1) v})),
        IsInfinityTopos.{u, v} M ∧ IsToposCotensor.{u, v} e

/-! ### HTT Lemma 6.3.4.2 as an explicit hypothesis -/

/-- **HTT Lemma 6.3.4.2** (statement, clause (2) as corrected by the erratum
of Hub issue #3333). For a small quasicategory `C`, a regular cardinal `κ` and a
small family of `κ`-small cones `cone a : shape a ◁ ⟶ C`, there is a small
`κ`-cocomplete `D` with `F : C ⟶ D` sending every cone to a colimit cone, such
that for every `κ`-cocomplete test quasicategory `E` (in the universe
`max u w`), restriction along `F` from the `κ`-small-colimit-preserving functors
`D ⟶ E` to `Fun(C, E)` is fully faithful with essential image the functors
sending every given cone to a colimit cone.

This is the completion requested in Hub issue #3329, with the index type, shapes,
size bounds and cones taken as explicit arguments. -/
@[expose] def SmallColimitCompletionStatement : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{u}), κ.IsRegular →
    ∀ (ι : Type u) (shape : ι → SSet.{u}), (∀ a, HasCardinalLT (shape a).N κ) →
    ∀ cone : ∀ a, simplicialRightCone (shape a) ⟶ C,
      ∃ (D : SSet.{u}) (F : C ⟶ D), IsKappaClosed D κ ∧
        (∀ a, IsColimitDiagram (cone a ≫ F)) ∧
        ∀ (E : SSet.{max u w}) (hE : IsKappaClosed E κ),
          let _ : E.Quasicategory := hE.quasicategory
          let V := IndAmbient.lift.{u, w}
          let P : ((ihom (V.obj D)).obj E).Subcomplex :=
            fullSubcategory _ (fun z ↦ PreservesKappaSmallColimits
              ((functionSpaceVertexEquiv (V.obj D) E).symm (HomotopyCategory.objEquiv z)) κ)
          let res : (P : SSet.{max u w}) ⟶ (ihom (V.obj C)).obj E := P.ι ≫ (pre (V.map F)).app E
          SimplicialMap.IsFullyFaithful res ∧
            ∀ f : V.obj C ⟶ E,
              (mapHomotopyCategory res).essImage
                  (HomotopyCategory.mk (functionSpaceVertexEquiv (V.obj C) E f)) ↔
                ∀ a, IsColimitDiagram (IndAmbient.liftCone.{u, w} (cone a) ≫ f)

/-! ### Reduction to algebraic morphisms -/

set_option linter.checkUnivs false in
/-- The universal property `(∗)` of HTT 6.3.4.9 may be checked on algebraic
morphisms: for `e : C ⟶ Fun_*(M, X)` with a pointwise left adjoint
`eL : Cᵒᵖ ⟶ Fun^*(X, M)` (witnessed by `p`), `e` is a topos cotensor if and only if
precomposition with `eL` is a categorical equivalence
`Fun^*(M, Y) ⟶ Fun(Cᵒᵖ, Fun^*(X, Y))` for every ∞-topos `Y`. -/
theorem isToposCotensor_iff_algebraicPrecomposition {C M X : SSet.{max (u + 1) v}}
    [X.Quasicategory] [M.Quasicategory]
    (e : C ⟶ (geometricMorphisms M X : SSet.{max (u + 1) v}))
    (eL : C.op ⟶ (algebraicMorphisms X M : SSet.{max (u + 1) v}))
    (p : C.op ⟶ Paired X M)
    (hpL : p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M)
    (hpR : p ≫ rightEndpoint X M = SSet.opFunctor.map (e ≫ geometricToFunRight M X)) :
    IsToposCotensor.{u, v} e ↔
      ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], IsInfinityTopos.{u, v} Y →
        SSet.categoricalEquivalences (algebraicPrecomposition eL Y) := by
  refine forall_congr' fun Y ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact categoricalEquivalences_geometricPostcomposition_iff_algebraicPrecomposition
    e eL p hpL hpR

end

end HigherToposTheory
