import HigherToposTheory.Chapter5.PresentableUndercategories
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

/-!
# Examples of presentable undercategories (HTT Proposition 5.5.3.11)

* For a small simplicial set `A`, the ∞-category of presheaves `P(A)` is presentable. The Yoneda
  embedding `j : A ⟶ P(A)` is a fully faithful diagram indexed by the small simplicial set `A`, so
  the undercategory `P(A)_{j/}` of presheaves under the whole Yoneda diagram is presentable. For
  `A = Δ¹` the diagram is the Yoneda image of the edge `0 ⟶ 1`.
* For an edge `f : x ⟶ y` of the ∞-category of spaces, the ∞-category of spaces under `f` is
  presentable, in the sense of `IsPresentableQuasicategory` and literally in the sense of HTT
  Definition 5.5.0.1.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PresentableUndercategories

private theorem small_ulift (K : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj K) :=
  fun d ↦ small_of_injective (ULift.down_injective :
    Function.Injective (ULift.down : ULift.{u + 1} (K.obj d) → K.obj d))

/-- The Yoneda embedding of a small simplicial set is fully faithful. -/
example (A : SSet.{u}) : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A) :=
  printedYonedaEmbedding_isFullyFaithful A

/-- Presheaves under the Yoneda diagram `j : A ⟶ P(A)` of a small simplicial set `A` form a
presentable ∞-category. -/
theorem isPresentableQuasicategory_underYoneda (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1}
      (simplicialUndercategory (printedYonedaEmbedding A)) :=
  have := small_ulift A
  (isPresentableQuasicategory_printedPresheaves A).simplicialUndercategory _

/-- For `A = Δ¹`: presheaves under the Yoneda image of the edge `0 ⟶ 1`. -/
theorem isPresentableQuasicategory_underYoneda_stdSimplex_one :
    IsPresentableQuasicategory.{0, 1}
      (simplicialUndercategory (printedYonedaEmbedding (Δ[1] : SSet.{0}))) :=
  isPresentableQuasicategory_underYoneda _

private theorem small_stdSimplex (n : ℕ) : FunctorToTypes.Small.{u} (Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- For an edge `f : x ⟶ y` of the ∞-category of spaces, viewed as a diagram `Δ¹ ⟶ S`, the
∞-category of spaces under `f` is presentable. Its objects are the 2-simplices `Δ² ⟶ S` with
first edge `f`: a space `Z` with maps `x ⟶ Z`, `y ⟶ Z` and a homotopy between the first and the
composite through `f`. -/
theorem isPresentableQuasicategory_spacesUnderEdge (f : spaces.{u} _⦋1⦌) :
    IsPresentableQuasicategory.{u, u + 1}
      (simplicialUndercategory (SSet.yonedaEquiv.symm f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  have := small_stdSimplex.{u} 1
  isPresentableQuasicategory_spaces.simplicialUndercategory _

/-- The same, with presentability read literally as in HTT Definition 5.5.0.1: spaces under an
edge are equivalent to `Ind_κ(C₀)` for a small `C₀` and have all small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_spacesUnderEdge (f : spaces.{u} _⦋1⦌) :
    IsIndAccessible.{u}
        (simplicialUndercategory (SSet.yonedaEquiv.symm f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) ∧
      AdmitsSmallColimits.{u, u + 1}
        (simplicialUndercategory (SSet.yonedaEquiv.symm f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  have := small_stdSimplex.{u} 1
  isIndAccessible_and_admitsSmallColimits_simplicialUndercategory
    (isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_spaces) _

end HigherToposTheory.Examples.PresentableUndercategories
