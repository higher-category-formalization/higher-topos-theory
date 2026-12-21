module

public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Functors that are left exact at an object

[HTT Definition 6.1.4.1 and Lemma 6.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=574)
(April 9, 2017, PDF pp. 574–575, printed pp. 556–557).

- **Definition 6.1.4.1**: `IsLeftExactAt F z`. A pullback square is a limit diagram on the left
  cone `Δ⁰ ⋆ N(FaceCospan)` over the walking cospan, the shape of the face squares
  `faceSquareDiagram` of Proposition 6.1.2.6 and of the square `augmentationPullbackSquare` of
  Proposition 6.1.2.11. Its corner `cospanSquareCorner` is the vertex `one` of the cospan. The
  printed standing hypothesis that both ∞-categories admit finite limits is not needed to state
  the definition, so it is omitted.
- `IsLeftExact.isLeftExactAt`: a left exact functor (HTT Remark 5.3.2.2) is left exact at every
  object.
- **Lemma 6.1.4.3**: `IsGroupoidObject.comp_of_isLeftExactAt`. A functor that is left exact at
  `U₀` carries the groupoid object `U` to a groupoid object. The proof checks the face squares of
  criterion `(4'')` of Proposition 6.1.2.6, whose corners are all `U₀`
  (`SimplicialObjectRestriction.faceSquareDiagram_corner`). No limits need to exist.
- `isCechNerve_comp_of_isLeftExactAt`: the same argument and Proposition 6.1.2.11 show that a
  functor that is left exact at `V₀` and `V₋₁` carries the Čech nerve `V` to a Čech nerve.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction

noncomputable section

/-- **HTT Definition 6.1.4.1.** A functor `F : C ⟶ D` is left exact at the object `z` of `C`
if it carries every pullback square of `C` with corner `z` to a pullback square of `D`. -/
@[expose] def IsLeftExactAt {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) : Prop :=
  ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C,
    IsLimitDiagram q → q.app (op ⦋0⦌) cospanSquareCorner = z → IsLimitDiagram (q ≫ F)

/-- Defining unfolding of `IsLeftExactAt`. -/
theorem isLeftExactAt_iff {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) :
    IsLeftExactAt F z ↔
      ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C,
        IsLimitDiagram q → q.app (op ⦋0⦌) cospanSquareCorner = z → IsLimitDiagram (q ≫ F) :=
  Iff.rfl

/-- Postcomposition commutes with taking the degree-`≤ 1` augmentation square. -/
theorem augmentationPullbackSquare_comp {C D : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (F : C ⟶ D) :
    augmentationPullbackSquare (V ≫ F) = augmentationPullbackSquare V ≫ F := by
  simp only [augmentationPullbackSquare, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The corner of the augmentation square of `V` is the augmentation object `V₋₁`. -/
theorem augmentationPullbackSquare_corner {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    (augmentationPullbackSquare V).app (op ⦋0⦌) cospanSquareCorner =
      V.app (op ⦋0⦌) augmentedEmptyVertex := by
  have key : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
      augmentationPullbackSquare V = nerveMap augmentationCospanFunctor.{u} ≫ V := by
    rw [augmentationPullbackSquare, ← Category.assoc, augmentationPullbackSquareIndex_inr]
  have hc := ConcreteCategory.congr_hom (congr_app key (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))
  refine hc.trans ?_
  exact congrArg (V.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A left exact functor (HTT Remark 5.3.2.2) is left exact at every object. -/
theorem IsLeftExact.isLeftExactAt {C D : SSet.{u}} {F : C ⟶ D} (hF : IsLeftExact F)
    (z : C _⦋0⦌) : IsLeftExactAt F z :=
  fun _ hq _ ↦ hF.isLimitDiagram_postcomp finite_nerve_faceCospan hq

/-- **HTT Lemma 6.1.4.3.** If `F` is left exact at `U₀`, then `F` carries the groupoid object `U`
to a groupoid object. -/
theorem IsGroupoidObject.comp_of_isLeftExactAt {C D : SSet.{u}} {U : SimplicialObjectIn C}
    (hU : IsGroupoidObject U) {F : C ⟶ D} (hF : IsLeftExactAt F (SSet.yonedaEquiv (U.degree 0))) :
    IsGroupoidObject (U ≫ F) := by
  intro n S T s hST h
  rw [faceSquareDiagram_comp]
  refine hF _ (hU n S T s hST h) ?_
  rw [faceSquareDiagram_corner, SimplicialObjectIn.yonedaEquiv_degree]

/-- A functor that is left exact at `V₀` and at `V₋₁` carries the Čech nerve `V` to a Čech
nerve (Lemma 6.1.4.3 and HTT Proposition 6.1.2.11). -/
theorem isCechNerve_comp_of_isLeftExactAt {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V) {F : C ⟶ D}
    (h₀ : IsLeftExactAt F (SSet.yonedaEquiv (V.forget.degree 0)))
    (hAug : IsLeftExactAt F (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    IsCechNerve (V ≫ F) := by
  rw [isCechNerve_iff] at hV ⊢
  have hForget : AugmentedSimplicialObjectIn.forget (V ≫ F) = V.forget ≫ F := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
      Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [hForget]
    exact hV.1.comp_of_isLeftExactAt h₀
  · rw [augmentationPullbackSquare_comp]
    exact hAug _ hV.2 (augmentationPullbackSquare_corner V)

end

end HigherToposTheory
