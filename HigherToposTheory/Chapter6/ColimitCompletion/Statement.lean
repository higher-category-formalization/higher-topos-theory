module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.KappaClosed
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightExactColimits

/-!
# The statement of HTT Lemma 6.3.4.2

[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. Clause (2) has the constructed category `D` as its codomain, as corrected in
Hub #3333.

The statement itself is `SmallColimitCompletionStatement`.
`kappaColimitFunctors D E κ` names its full subcategory `Fun⁰(D, E)` of `Fun(D, E)` spanned by
the functors which preserve `κ`-small colimits, and `colimitRestriction F E κ` its map
`θ : Fun⁰(D, E) → Fun(C, E)` given by composition with `F`. The ambient universe of the test
category `E` is arbitrary: `C` and `D` are lifted to it.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- **HTT Lemma 6.3.4.2** (statement, clause (2) as corrected by the erratum of Hub issue #3333).
For a small quasicategory `C`, a regular cardinal `κ` and a small family of `κ`-small cones
`cone a : shape a ◁ ⟶ C`, there is a small `κ`-cocomplete `D` with `F : C ⟶ D` sending every cone
to a colimit cone, such that for every `κ`-cocomplete test quasicategory `E` (in the universe
`max u w`), restriction along `F` from the `κ`-small-colimit-preserving functors `D ⟶ E` to
`Fun(C, E)` is fully faithful with essential image the functors sending every given cone to a
colimit cone.

It is proved by `ColimitCompletion.smallColimitCompletionStatement`. -/
def SmallColimitCompletionStatement : Prop :=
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

end HigherToposTheory

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-- The full subcategory `Fun⁰(D, E)` of `Fun(D, E)` spanned by the functors which preserve
`κ`-small colimits. -/
def kappaColimitFunctors (D E : SSet.{u}) (κ : Cardinal.{v}) : ((ihom D).obj E).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesKappaSmallColimits
    ((functionSpaceVertexEquiv D E).symm (HomotopyCategory.objEquiv x)) κ

@[simp]
theorem mem_kappaColimitFunctors_obj_zero (D E : SSet.{u}) (κ : Cardinal.{v})
    (x : ((ihom D).obj E) _⦋0⦌) :
    x ∈ (kappaColimitFunctors D E κ).obj (op ⦋0⦌) ↔
      PreservesKappaSmallColimits ((functionSpaceVertexEquiv D E).symm x) κ := by
  unfold kappaColimitFunctors
  rw [mem_fullSubcategory_obj_zero]
  rfl

/-- The map `θ : Fun⁰(D, E) → Fun(C, E)` induced by composition with `F : C → D`. -/
def colimitRestriction {C D : SSet.{u}} (F : C ⟶ D) (E : SSet.{u}) (κ : Cardinal.{v}) :
    (kappaColimitFunctors D E κ : SSet.{u}) ⟶ (ihom C).obj E :=
  (kappaColimitFunctors D E κ).ι ≫ (pre F).app E

/-- The restriction map in `SmallColimitCompletionStatement` is `colimitRestriction`. -/
theorem colimitRestriction_eq {C D : SSet.{u}} (F : C ⟶ D) (E : SSet.{max u w})
    (κ : Cardinal.{v}) :
    colimitRestriction (IndAmbient.lift.{u, w}.map F) E κ =
      (kappaColimitFunctors (IndAmbient.lift.{u, w}.obj D) E κ).ι ≫
        (pre (IndAmbient.lift.{u, w}.map F)).app E :=
  rfl

end

end HigherToposTheory.ColimitCompletion
