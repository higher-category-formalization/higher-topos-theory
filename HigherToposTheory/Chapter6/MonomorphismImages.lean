module

public import HigherToposTheory.Chapter6.CechShiftedSquares
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechTruncation
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects

/-!
# Images of morphisms

Let `C` be a quasicategory with the exactness properties of `ConnectivityAmbient`. We show that a
morphism `f : x ⟶ y` with a Čech nerve factors as an effective epimorphism `x ⟶ z` followed by a
`(-1)`-truncated morphism `z ⟶ y` (`ConnectivityAmbient.exists_image_of_isCechNerveOf`). This is the
factorization of [HTT Example 5.2.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391), without a
truncation functor.

The object `z` is the geometric realization of the Čech nerve. It is `(-1)`-truncated over `y`
because colimits are universal. Precomposition with `x ⟶ z` is injective on homotopy classes of maps
to `0`-truncated objects, and in `C` this makes `x ⟶ z` an effective epimorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open CechTruncation

variable {C : SSet.{u}}

private theorem colimitConeLeg_degreeVertex_zero {V : AugmentedSimplicialObjectIn C} {x y : C _⦋0⦌}
    {f : Edge x y} (hV : IsCechNerveOf V f) :
    (colimitConeLeg (augmentedSimplicialObjectConeEquiv C V) (degreeVertex.{u} 0)).edge =
      f.edge := by
  rw [colimitConeLeg_edge, ← hV.2, ← SSet.yonedaEquiv.symm.injective.eq_iff,
    Equiv.symm_apply_apply, ← augmentationEdgeMap_comp, ← joinEdge_degreeVertex_zero_augmentation]
  simp only [augmentedSimplicialObjectConeEquiv_apply, Category.assoc]

/-- A morphism `f : x ⟶ y` with a Čech nerve factors as an effective epimorphism followed by a
`(-1)`-truncated morphism. -/
theorem ConnectivityAmbient.exists_image_of_isCechNerveOf (hC : ConnectivityAmbient C)
    [C.Quasicategory]
    {x y : C _⦋0⦌} {f : Edge x y} {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerveOf V f) :
    ∃ (z : C _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      IsEffectiveEpimorphism g ∧ IsTruncatedMorphism (-1) p := by
  obtain ⟨c, hc⟩ := hC.exists_isInfinityColimit V.forget
  let ψ := (simplicialUndercategoryVertexEquiv V.forget c).val
  have hψ : simplicialJoinInl _ _ ≫ ψ = V.forget :=
    (simplicialUndercategoryVertexEquiv V.forget c).property
  have hψc : IsColimitDiagram ψ := (isInfinityColimit_iff_isColimitDiagram _ c).1 hc
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_of_isColimitDiagram hψc (augmentedSimplicialObjectConeEquiv C V)
    (by rw [augmentedSimplicialObjectConeEquiv_inl, hψ])
  rw [← hΦ₁] at hψc
  have hT : IsTruncatedObject (-1) (apex Φ) :=
    isTruncatedObject_apex_of_isCechNerveOf_of_forall hC.hasUniversalColimitsOfShape
      hC.exists_isInfinityColimit hV hψc hΦ₂
      (AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve hV.1)
  let : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let k₀ := degreeVertex.{u} 0
  let π := simplicialOvercategoryProjection (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  let l : Edge (CechTruncation.base Φ k₀) (apex Φ) := colimitConeLeg (overDiagram Φ) k₀
  have hf : (overVertexEdgeStruct (target Φ) (CechTruncation.base Φ k₀)).edge = f.edge := by
    rw [← colimitConeLeg_degreeVertex_zero hV, colimitConeLeg_edge,
      ← simplicialOvercategoryHomEquiv_base Φ hΦ₂ k₀]
    rfl
  have hepi : IsEffectiveEpimorphism (l.map π) := by
    refine hC.isEffectiveEpimorphism_of_injective _ fun T hT χ χ' h ↦ ?_
    dsimp only at h
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom χ'
    have hq : IsColimitDiagram (overDiagram Φ ≫ π) := by rwa [overDiagram_projection]
    refine hq.homMk_eq_of_isTruncatedObject hT fun k ↦ ?_
    obtain ⟨e⟩ := nonempty_edge_degreeVertex_zero k
    rw [← homMk_map_comp_homMk_colimitConeLeg _ e, Category.assoc, Category.assoc]
    exact congrArg _ h
  obtain rfl : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (CechTruncation.base Φ k₀) = x := by
    rw [← (overVertexEdgeStruct (target Φ) (CechTruncation.base Φ k₀)).src_eq, hf, f.src_eq]
  obtain rfl : target Φ = y := by
    rw [← (overVertexEdgeStruct (target Φ) (CechTruncation.base Φ k₀)).tgt_eq, hf, f.tgt_eq]
  obtain rfl : overVertexEdgeStruct (target Φ) (CechTruncation.base Φ k₀) = f := Edge.ext hf
  refine ⟨_, l.map π, overVertexEdgeStruct (target Φ) (apex Φ), overEdge_comp_homMk _ l, hepi, ?_⟩
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    overcategoryVertex_overVertexEdgeStruct]
  exact hT

end

end HigherToposTheory
