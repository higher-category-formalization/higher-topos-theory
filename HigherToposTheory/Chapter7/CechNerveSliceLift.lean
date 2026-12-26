module

public import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
public import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage

/-!
# The Čech nerve in the slice over the augmentation

Let `W` be an augmented simplicial object of a quasicategory `C`, and let `x = W₋₁`. Since `[-1]` is
a final object of `N(Δ₊)ᵒᵖ`, the diagram `W` lifts to the slice over `x`, and the lift takes `[-1]`
to the identity of `x`, a final object.

- `AugmentedSimplicialObjectIn.exists_sliceLift`: the lift.
- `AugmentedSimplicialObjectIn.exists_overcategoryVertex_sliceLift`: its term `V₀`.
- `IsCechNerve.nonempty_isLimit_of_sliceLift`: if `W` is a Čech nerve, then the term `[n + 1]` of
  the lift is the product of the terms `[n]` and `[0]` in the homotopy category of the slice.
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
slice over `W₋₁`, and the lift takes `[-1]` to the identity of `W₋₁`. -/
theorem AugmentedSimplicialObjectIn.exists_sliceLift [C.Quasicategory]
    (W : AugmentedSimplicialObjectIn C) :
    ∃ V : AugmentedSimplicialObjectIn (simplicialOvercategory
        (SSet.const (W.app (op ⦋0⦌) augmentedEmptyVertex) : (Δ[0] : SSet.{u}) ⟶ C)),
      V ≫ simplicialOvercategoryProjection _ = W ∧
        V.app (op ⦋0⦌) augmentedEmptyVertex = overcategoryVertex (Edge.id _) := by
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
    exact (congrArg ((pointSliceMap W e).app (op ⦋0⦌)) hσe).trans (pointSliceMap_id W e)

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

/-- **The term `V₀` of the lift.** Let `V` be a lift of `W` to the slice over `x` with `V₋₁` the
identity of `x`. Then `V₀` is an object of the slice whose structure map is homotopic to the
augmentation `g : W₀ ⟶ x`. -/
theorem AugmentedSimplicialObjectIn.exists_overcategoryVertex_sliceLift [C.Quasicategory]
    {x t : C _⦋0⦌} {V : AugmentedSimplicialObjectIn (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))}
    (hV : V.app (op ⦋0⦌) augmentedEmptyVertex = overcategoryVertex (Edge.id x)) {g : Edge t x}
    (hg : (V ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌) augmentationEdge = g.edge) :
    ∃ f : Edge t x, V.app (op ⦋0⦌) (augmentedSimplexVertex 0) = overcategoryVertex f ∧
      homMk f = homMk g := by
  have h₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ 1
      (V.app (op ⦋1⦌) augmentationEdge) = V.app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
    rw [← augmentationEdge_δ_one]
    exact (ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      augmentationEdge).symm
  have h₁ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ 0
      (V.app (op ⦋1⦌) augmentationEdge) = overcategoryVertex (Edge.id x) := by
    rw [← hV, ← augmentationEdge_δ_zero]
    exact (ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      augmentationEdge).symm
  have ht : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) = t := by
    rw [← h₀, ← g.src_eq, ← hg]
    exact ConcreteCategory.congr_hom ((simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).naturality (SimplexCategory.δ (1 : Fin 2)).op) _
  obtain ⟨f, hf⟩ : ∃ f : Edge t x,
      V.app (op ⦋0⦌) (augmentedSimplexVertex 0) = overcategoryVertex f := by
    subst ht
    exact ⟨_, (overcategoryVertex_overVertexEdgeStruct x _).symm⟩
  refine ⟨f, hf, ?_⟩
  let A : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id x)) :=
    Edge.mk (V.app (op ⦋1⦌) augmentationEdge) (h₀.trans hf) h₁
  have h := sliceSourceHom_comp_homMk (homMk A)
  rw [sliceSourceHom_homMk (e := A) (e' := g) hg, HomotopyCategory.homMk_id] at h
  exact h.symm.trans (Category.comp_id _)

end HigherToposTheory
