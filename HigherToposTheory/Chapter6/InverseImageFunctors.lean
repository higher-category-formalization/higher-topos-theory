module

public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.PointedObjects

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# The ∞-category of inverse image functors

`Fun*(X, Z)` is the full subcategory of `Fun(X, Z)` spanned by the functors which preserve small
colimits and finite limits. For ∞-topoi these are the inverse image functors of geometric morphisms.

- `IsInverseImageFunctor F`: the condition on a functor `F : X ⟶ Z`. Small colimits are indexed by
  `SSet.{u}`, and `X` and `Z` are in `SSet.{u + 1}`.
- `inverseImageFunctors X Z`: the full subcategory, as a subcomplex of `Fun(X, Z)`.
- `inverseImageRestriction`: composition with an inverse image functor `X ⟶ Y`.
- `inverseImageEvaluation U Z`, `inverseImagePointedEvaluation α ho Z`: the evaluations at an object
  and at an arrow `α : 1 ⟶ y` with final source. The second one has values in the pointed objects
  of `Z`, because a left exact functor preserves final objects.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SliceClassification

/-! ### Inverse image functors -/

theorem isFinal_source_of_mem_pointedObjects {Z : SSet.{u}}
    {v : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌} (h : v ∈ (pointedObjects Z).obj (op ⦋0⦌)) :
    IsFinal Z ((arrowEndpoint Z 0).app (op ⦋0⦌) v) := by
  rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero] at h
  exact (stronglyFinal_iff_isFinal (HomotopyCategory.mk ((arrowEndpoint Z 0).app (op ⦋0⦌) v))).1 h

private theorem edgeVertex_source {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h := edge_δ_one (SSet.yonedaEquiv.symm e.edge)
  rw [Equiv.apply_symm_apply, e.src_eq] at h
  exact h.symm

private theorem edgeVertex_target {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h := edge_δ_zero (SSet.yonedaEquiv.symm e.edge)
  rw [Equiv.apply_symm_apply, e.tgt_eq] at h
  exact h.symm

private theorem range_le_pointedObjects {T Z : SSet.{u}} (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj Z)
    (h : ∀ t, IsFinal Z ((g ≫ arrowEndpoint Z 0).app (op ⦋0⦌) t)) :
    Subcomplex.range g ≤ pointedObjects Z := by
  rw [pointedObjects_eq_fullSubcategory]
  exact range_le_fullSubcategory_of_vertices _ _ fun t ↦ (stronglyFinal_iff_isFinal _).2 (h t)

section InverseImages

variable {X Y Z T : SSet.{u + 1}}

/-- The functors which occur as inverse images of geometric morphisms: they preserve small colimits
and are left exact. -/
@[expose] def IsInverseImageFunctor (F : X ⟶ Z) : Prop :=
  PresheafAmbient.PreservesSmallColimits.{u} F ∧ IsLeftExact F

theorem IsInverseImageFunctor.comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsInverseImageFunctor F)
    (hG : IsInverseImageFunctor G) : IsInverseImageFunctor (F ≫ G) :=
  ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp (hG.1 _ (hF.1 q hq)),
    hF.2.comp hG.2⟩

theorem IsInverseImageFunctor.of_geometricMorphism (f : GeometricMorphism.{u, u + 1} Y X) :
    IsInverseImageFunctor f.inverseImage :=
  ⟨fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq, f.leftExact⟩

theorem IsInverseImageFunctor.isFinal {F : X ⟶ Z} (hF : IsInverseImageFunctor F)
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsFinal Z (F.app (op ⦋0⦌) t) := by
  exact isFinal_app_of_isLeftExact hF.2 ht

theorem IsInverseImageFunctor.isPullbackSquare {F : X ⟶ Z} (hF : IsInverseImageFunctor F)
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) :
    IsPullbackSquare (σ ≫ F) := by
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    (hF.2.isLimitDiagram_postcomp (SSet.finite_of_mono (SSet.horn.{u + 1} 2 2).ι) hσ)

/-- **The ∞-category `Fun*(X, Z)`.** The full subcategory of `Fun(X, Z)` spanned by the functors
which preserve small colimits and are left exact. -/
def inverseImageFunctors (X Z : SSet.{u + 1}) : ((ihom X).obj Z).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsInverseImageFunctor ((functionSpaceVertexEquiv X Z).symm (HomotopyCategory.objEquiv x))

theorem exists_inverseImageFunctors_eq (X Z : SSet.{u + 1}) :
    ∃ P, inverseImageFunctors X Z = fullSubcategory _ P := ⟨_, rfl⟩

theorem quasicategory_inverseImageFunctors (X Z : SSet.{u + 1}) [Z.Quasicategory] :
    (inverseImageFunctors X Z : SSet.{u + 1}).Quasicategory := by
  have := functorSimplicialSet_quasicategory X Z
  exact fullSubcategory_quasicategory _

theorem mem_inverseImageFunctors {v : ((ihom X).obj Z) _⦋0⦌} :
    v ∈ (inverseImageFunctors X Z).obj (op ⦋0⦌) ↔
      IsInverseImageFunctor ((functionSpaceVertexEquiv X Z).symm v) := by
  rw [inverseImageFunctors, mem_fullSubcategory_obj_zero]
  rfl

theorem range_le_inverseImageFunctors (g : T ⟶ (ihom X).obj Z)
    (h : ∀ t, IsInverseImageFunctor ((functionSpaceVertexEquiv X Z).symm (g.app (op ⦋0⦌) t))) :
    Subcomplex.range g ≤ inverseImageFunctors X Z :=
  range_le_fullSubcategory_of_vertices _ _ fun t ↦
    (mem_fullSubcategory_obj_zero _ _).1 (mem_inverseImageFunctors.2 (h t))

/-- The functor in `Fun*(X, Z)` given by an inverse image functor. -/
def inverseImageVertex {F : X ⟶ Z} (hF : IsInverseImageFunctor F) :
    (inverseImageFunctors X Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv X Z F, mem_inverseImageFunctors.2 (by rwa [Equiv.symm_apply_apply])⟩

theorem inverseImageVertex_val {F : X ⟶ Z} (hF : IsInverseImageFunctor F) :
    (inverseImageVertex hF).1 = functionSpaceVertexEquiv X Z F := by
  rfl

/-- Composition with an inverse image functor. -/
def inverseImageRestriction {f : X ⟶ Y} (hf : IsInverseImageFunctor f) (Z : SSet.{u + 1}) :
    (inverseImageFunctors Y Z : SSet.{u + 1}) ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) :=
  Subcomplex.lift ((inverseImageFunctors Y Z).ι ≫ (pre f).app Z)
    (range_le_inverseImageFunctors _ fun F ↦ by
      have hF := mem_inverseImageFunctors.1 F.property
      obtain ⟨F, hF'⟩ := F
      obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv Y Z).surjective F
      rw [Equiv.symm_apply_apply] at hF
      refine (congrArg IsInverseImageFunctor ?_).mpr (hf.comp hF)
      rw [Equiv.symm_apply_eq]
      exact functionSpaceVertexEquiv_pre f F)

@[reassoc (attr := simp)]
theorem inverseImageRestriction_ι {f : X ⟶ Y} (hf : IsInverseImageFunctor f) (Z : SSet.{u + 1}) :
    inverseImageRestriction hf Z ≫ (inverseImageFunctors X Z).ι =
      (inverseImageFunctors Y Z).ι ≫ (pre f).app Z :=
  Subcomplex.lift_ι _ _

/-- Evaluation at an object `U` of `X`. -/
@[expose] def inverseImageEvaluation (U : X _⦋0⦌) (Z : SSet.{u + 1}) :
    (inverseImageFunctors X Z : SSet.{u + 1}) ⟶ Z :=
  (inverseImageFunctors X Z).ι ≫ evalAtVertex U Z

/-- Evaluation at an arrow `α : o ⟶ y` of `Y` with final source, as a functor from `Fun*(Y, Z)` to
the pointed objects of `Z`. -/
def inverseImagePointedEvaluation {o y : Y _⦋0⦌} (α : Edge o y) (ho : IsFinal Y o)
    (Z : SSet.{u + 1}) :
    (inverseImageFunctors Y Z : SSet.{u + 1}) ⟶ (pointedObjects Z : SSet.{u + 1}) :=
  Subcomplex.lift ((inverseImageFunctors Y Z).ι ≫ (pre (SSet.yonedaEquiv.symm α.edge)).app Z) (by
    refine range_le_pointedObjects _ fun F ↦ ?_
    have h : ((inverseImageFunctors Y Z).ι ≫ (pre (SSet.yonedaEquiv.symm α.edge)).app Z) ≫
        arrowEndpoint Z 0 = (inverseImageFunctors Y Z).ι ≫ evalAtVertex o Z := by
      rw [Category.assoc]
      refine congrArg (_ ≫ ·) ((pre_evaluation _ (stdSimplex.obj₀Equiv.symm 0)).trans ?_)
      rw [edgeVertex_source]
    rw [h]
    have hF := mem_inverseImageFunctors.1 F.property
    obtain ⟨F, hF'⟩ := F
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv Y Z).surjective F
    rw [Equiv.symm_apply_apply] at hF
    have h := hF.isFinal ho
    rwa [← evalAtVertex_app_functionSpaceVertexEquiv] at h)

@[reassoc (attr := simp)]
theorem inverseImagePointedEvaluation_ι {o y : Y _⦋0⦌} (α : Edge o y) (ho : IsFinal Y o)
    (Z : SSet.{u + 1}) : inverseImagePointedEvaluation α ho Z ≫ (pointedObjects Z).ι =
      (inverseImageFunctors Y Z).ι ≫ (pre (SSet.yonedaEquiv.symm α.edge)).app Z :=
  Subcomplex.lift_ι _ _

/-- The two evaluations agree on the underlying object. -/
theorem inverseImagePointedEvaluation_target {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    {U : X _⦋0⦌} {o : Y _⦋0⦌} (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal Y o)
    (Z : SSet.{u + 1}) : inverseImagePointedEvaluation α ho Z ≫ pointedObjectsTarget Z =
      inverseImageRestriction hf Z ≫ inverseImageEvaluation U Z := by
  rw [pointedObjectsTarget, inverseImagePointedEvaluation_ι_assoc, inverseImageEvaluation,
    inverseImageRestriction_ι_assoc, pre_evaluation]
  refine congrArg (_ ≫ ·) ((pre_evaluation _ (stdSimplex.obj₀Equiv.symm 1)).trans ?_)
  rw [edgeVertex_target]

@[simp]
theorem inverseImageEvaluation_app_inverseImageVertex {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ)
    (U : X _⦋0⦌) :
    (inverseImageEvaluation U Z).app (op ⦋0⦌) (inverseImageVertex hφ) = φ.app (op ⦋0⦌) U :=
  evalAtVertex_app_functionSpaceVertexEquiv φ U

/-- An arrow with final source as a pointed object. -/
def pointedArrow {t z : Z _⦋0⦌} (ht : IsFinal Z t) (s : Edge t z) :
    (pointedObjects Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm s.edge), by
    rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero]
    refine (stronglyFinal_iff_isFinal _).2 ?_
    have h := (evalAtVertex_app_functionSpaceVertexEquiv (SSet.yonedaEquiv.symm s.edge)
      (stdSimplex.obj₀Equiv.symm 0)).trans (edgeVertex_source s)
    exact h.symm ▸ ht⟩

theorem pointedObjectsTarget_app_pointedArrow {t z : Z _⦋0⦌} (ht : IsFinal Z t) (s : Edge t z) :
    (pointedObjectsTarget Z).app (op ⦋0⦌) (pointedArrow ht s) = z :=
  (evalAtVertex_app_functionSpaceVertexEquiv (SSet.yonedaEquiv.symm s.edge)
    (stdSimplex.obj₀Equiv.symm 1)).trans (edgeVertex_target s)

end InverseImages

end

end HigherToposTheory
