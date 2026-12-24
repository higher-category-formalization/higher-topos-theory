module

public import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
public import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-!
# The Čech nerve in the slice over the augmentation

Let `W` be an augmented simplicial object of a quasicategory `C`, and let `x = W₋₁`. Since `[-1]` is
a final object of `N(Δ₊)ᵒᵖ`, the diagram `W` lifts to the slice over `x`, and the lift takes `[-1]`
to a final object.

- `AugmentedSimplicialObjectIn.exists_sliceLift`: the lift.
- `IsCechNerve.nonempty_isLimit_of_sliceLift`: if `W` is a Čech nerve, then the term `[n + 1]` of the
  lift is the product of the terms `[n]` and `[0]` in the homotopy category of the slice.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

variable {C : SSet.{u}}

/-- **The lift to the slice over the augmentation.** An augmented simplicial object `W` lifts to the
slice over `W₋₁`, and the lift takes `[-1]` to a final object. -/
theorem AugmentedSimplicialObjectIn.exists_sliceLift [C.Quasicategory]
    (W : AugmentedSimplicialObjectIn C) :
    ∃ V : AugmentedSimplicialObjectIn (simplicialOvercategory
        (SSet.const (W.app (op ⦋0⦌) augmentedEmptyVertex) : (Δ[0] : SSet.{u}) ⟶ C)),
      V ≫ simplicialOvercategoryProjection _ = W ∧
        IsFinal _ (V.app (op ⦋0⦌) augmentedEmptyVertex) := by
  let e : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌ := augmentedEmptyVertex
  have he : IsFinal augmentedSimplicialObjectIndex.{u} e :=
    (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨augmentedEmptyIsTerminal⟩
  have : (augmentedSimplicialObjectIndex.{u}).Quasicategory :=
    inferInstanceAs (nerve _).Quasicategory
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection e).1 he)
  refine ⟨σ ≫ pointSliceMap W e, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (pointSliceMap_projection W e)).trans ?_)
    rw [← Category.assoc, hσ, Category.id_comp]
  · have hσe : σ.app (op ⦋0⦌) e = overcategoryVertex (Edge.id e) := by
      have key {a : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌} (f : Edge a e) (ha : a = e) :
          overcategoryVertex f = overcategoryVertex (Edge.id e) := by
        subst ha
        exact congrArg _ (nerve.homEquiv.injective (augmentedEmptyIsTerminal.hom_ext _ _))
      refine (overcategoryVertex_overVertexEdgeStruct e _).symm.trans (key _ ?_)
      exact ConcreteCategory.congr_hom (congr_app hσ (op ⦋0⦌)) e
    have h : (σ ≫ pointSliceMap W e).app (op ⦋0⦌) e =
        overcategoryVertex (Edge.id (W.app (op ⦋0⦌) e)) :=
      (congrArg ((pointSliceMap W e).app (op ⦋0⦌)) hσe).trans (pointSliceMap_id W e)
    exact h ▸ isFinal_overcategoryVertex_id _

private theorem cechSquare_comp {D : SSet.{u}} (W : AugmentedSimplicialObjectIn C) (F : C ⟶ D)
    (n : ℕ) : cechSquare (W ≫ F) n = cechSquare W n ≫ F := by
  rw [cechSquare, cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    AugmentedSimplicialObjectIn.decalageTransformation, uncurry_natural_left, uncurry_natural_left,
    uncurry_curry, uncurry_curry, Category.assoc, Category.assoc]

/-- **The Čech nerve in the slice.** Let `V` be a lift of a Čech nerve to the slice over `x` with
final term `V₋₁`. Then `V_{n+1}` is the product of `V_n` and `V₀` in the homotopy category of the
slice. -/
theorem IsCechNerve.nonempty_isLimit_of_sliceLift [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x : C _⦋0⦌}
    {V : AugmentedSimplicialObjectIn (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))}
    (hW : IsCechNerve (V ≫ simplicialOvercategoryProjection _))
    (hV : IsFinal _ (V.app (op ⦋0⦌) augmentedEmptyVertex)) (n : ℕ) :
    Nonempty (IsLimit (BinaryFan.mk (homMk (cechSquareHorizontal (cechSquare V n) 0))
      (homMk (cechSquareVertical (cechSquare V n) 0)))) := by
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h := isPullbackSquare_cechSquare hW n
  rw [cechSquare_comp] at h
  have hp := isRightFibration_simplicialOvercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  exact ((hp.isPullbackSquare_comp_iff hC _).1 h).nonempty_isLimit_binaryFan
    (isSquareWithSides_square _) (by rw [cechSquare_vertex_one_one]; exact hV)

end HigherToposTheory
