module

public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceTautologicalArrow
import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Functors and pullback functors of slices

Let `F : C ⟶ D` be a functor which preserves pullback squares, and let `z : s ⟶ t` be a morphism of
`C`. The functor `a ↦ F(s ×_t a)` on the slice over `t` is equivalent to `a ↦ F s ×_{F t} F a`. This
is `SlicePullback.areHomotopic_pointSliceMap`, where the pullbacks along `z` and `F z` are given by
two functors `P` and `P'` of slices.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

private theorem lift_const_swapCylinder {X S T Z : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj Z)
    (t : T _⦋0⦌) : lift (SSet.const t) (𝟙 S) ≫ SliceClassification.swapCylinder H =
      curry (H ≫ evalAtVertex t Z) := by
  rw [SliceClassification.swapCylinder, ← curry_natural_left, comp_evalAtVertex, ← Category.assoc]
  refine congrArg (fun k ↦ curry (k ≫ uncurry H)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Two pullback squares over the same cospan have equivalent left sides. -/
private theorem areHomotopic_left_of_eq [C.Quasicategory] {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPullbackSquare s) (hs' : IsPullbackSquare s')
    (h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s')
    (h₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s') :
    AreHomotopic (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s') := by
  obtain ⟨x, a, b, c, xa, xb, ac, bc, h⟩ := exists_isSquareWithSides s
  obtain ⟨x', a', b', c', xa', xb', ac', bc', h'⟩ := exists_isSquareWithSides s'
  have e₁ : bc.edge = bc'.edge :=
    SSet.yonedaEquiv.symm.injective (h.right.trans (h₁.trans h'.right.symm))
  have e₂ : ac.edge = ac'.edge :=
    SSet.yonedaEquiv.symm.injective (h.bottom.trans (h₂.trans h'.bottom.symm))
  obtain rfl : b = b' := by rw [← bc.src_eq, e₁, bc'.src_eq]
  obtain rfl : c = c' := by rw [← bc.tgt_eq, e₁, bc'.tgt_eq]
  obtain rfl : a = a' := by rw [← ac.src_eq, e₂, ac'.src_eq]
  obtain rfl := Edge.ext e₁
  obtain rfl := Edge.ext e₂
  have H := hs.areHomotopic_left hs' h h'
  rwa [h.left, h'.left] at H

/-- **Functors and pullback functors.** Let `F : C ⟶ D` preserve pullback squares. Let `P` be the
pullback of slices along `z : s ⟶ t`, and `P'` the pullback along `F z`. Then the functors
`a ↦ F(s ×_t a)` and `a ↦ F s ×_{F t} F a` from the slice over `t` to `D` are equivalent. -/
theorem SlicePullback.areHomotopic_pointSliceMap [C.Quasicategory] [D.Quasicategory] {s t : C _⦋0⦌}
    {z : Edge s t} (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))
    (F : C ⟶ D)
    (hF : ∀ S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare S → IsPullbackSquare (S ≫ F))
    {s' : D _⦋0⦌} {z' : Edge s' (F.app (op ⦋0⦌) t)} (hz : (z.map F).edge = z'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const (F.app (op ⦋0⦌) t))
      (SSet.yonedaEquiv.symm z'.edge)) :
    AreHomotopic ((P.functor ≫ simplicialOvercategoryProjection _) ≫ F)
      (pointSliceMap F t ≫ P'.functor ≫ simplicialOvercategoryProjection _) := by
  let K := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let α : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj D := P.square ≫ (ihom _).map F
  let β : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj D := (pointSliceMap F t ▷ _) ≫ P'.square
  have := functorSimplicialSet_quasicategory K D
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) D
  have h₀α : SSet.ι₀ ≫ α = P.functor ≫ overcategoryArrow _ ≫ (ihom _).map F := by
    rw [← Category.assoc, P.square_zero, Category.assoc]
  have h₀β : SSet.ι₀ ≫ β = pointSliceMap F t ≫ P'.functor ≫ overcategoryArrow _ := by
    rw [← P'.square_zero]; rfl
  have h₁ : SSet.ι₁ ≫ α = SSet.ι₁ ≫ β := by
    rw [← Category.assoc, P.square_one, ← SliceClassification.pointSliceMap_overcategoryArrow,
      ← P'.square_one]
    rfl
  have hα : IsPullbackSquare (SliceClassification.swapCylinder α) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [SliceClassification.swapCylinder_comp_evaluation]
    have h := hF _ (P.isPullbackSquare_objectSquare k)
    rw [SlicePullback.objectSquare, ← uncurry_natural_right, Category.assoc] at h
    exact h
  have hβ : IsPullbackSquare (SliceClassification.swapCylinder β) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [SliceClassification.swapCylinder_comp_evaluation]
    have h := P'.isPullbackSquare_objectSquare ((pointSliceMap F t).app (op ⦋0⦌) k)
    have e : lift (SSet.const k) (𝟙 _) ≫ β = IntervalCorrespondence.intervalEdge
        ((pointSliceMap F t).app (op ⦋0⦌) k) ≫ P'.square := by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [e]
    exact h
  have H := areHomotopic_left_of_eq hα hβ
    ((SliceClassification.const_swapCylinder α _).trans ((congrArg _ h₁).trans
      (SliceClassification.const_swapCylinder β _).symm)) (by
    rw [lift_const_swapCylinder, lift_const_swapCylinder]
    refine congrArg curry ?_
    change (P.square ≫ (ihom _).map F) ≫ arrowEndpoint D 1 = (_ ≫ P'.square) ≫ arrowEndpoint D 1
    have h : (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint D 1 = arrowEndpoint C 1 ≫ F :=
      ihom_map_comp_evalAtVertex _ F
    rw [Category.assoc, Category.assoc, h, ← Category.assoc, P.square_target, P'.square_target,
      whiskerRight_snd_assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, ← hz]
    rfl)
  rw [SliceClassification.const_swapCylinder, SliceClassification.const_swapCylinder] at H
  have H' := (SliceClassification.areHomotopic_swapFamily H).comp_right (arrowEndpoint D 0)
  rw [SliceClassification.swapFamily_swapFamily, SliceClassification.swapFamily_swapFamily] at H'
  change AreHomotopic ((SSet.ι₀ ≫ α) ≫ _) ((SSet.ι₀ ≫ β) ≫ _) at H'
  have h : (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint D 0 = arrowEndpoint C 0 ≫ F :=
    ihom_map_comp_evalAtVertex _ F
  rw [h₀α, h₀β] at H'
  have e₁ : (P.functor ≫ overcategoryArrow _ ≫ (ihom _).map F) ≫ arrowEndpoint D 0 =
      (P.functor ≫ simplicialOvercategoryProjection _) ≫ F := by
    rw [Category.assoc, Category.assoc, h, ← Category.assoc (overcategoryArrow _),
      overcategoryArrow_source, Category.assoc]
  have e₂ : (pointSliceMap F t ≫ P'.functor ≫ overcategoryArrow _) ≫ arrowEndpoint D 0 =
      pointSliceMap F t ≫ P'.functor ≫ simplicialOvercategoryProjection _ := by
    rw [Category.assoc, Category.assoc, overcategoryArrow_source]
  rwa [e₁, e₂] at H'

end

end HigherToposTheory
