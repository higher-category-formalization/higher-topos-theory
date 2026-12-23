module

public import HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
public import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
public import HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.LTopEdges
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-!
# Mapping spaces between slices in the undercategory of `LTop`
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-- The point of a mapping space of `LTop` given by an inverse image functor. -/
abbrev lTopHomPoint {X Z : LTopStrict.{u}} {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) :
    (Δ[0] : SSet.{u + 2}) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
  SSet.const ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hφ)).app (op ⦋0⦌) PUnit.unit)

/-- **Mapping spaces in the undercategory of `LTop`.** Let `p : X ⟶ A` be an inverse image functor
and let `α : 1 ⟶ p(U)` be an arrow of `A` with final source, such that evaluation at `α` identifies
the maps from `A` to `Z` with the pairs of an inverse image functor on `X` and a section. For
`φ : X ⟶ Z` the space of sections of `φ(U)` is equivalent to the mapping space from `p` to `φ` in
the undercategory of `LTop` at `X`. If the point `P` goes to a map with underlying functor `ψ`, then
`P` is equivalent to the pair `(p ≫ ψ, ψ(α))`. -/
theorem exists_equivalence_leftMappingSpace_lTop {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (hα : categoricalEquivalences (lTopSectionEvaluation hp α ho Z)) {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) :
    ∃ Θ : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
        leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ)),
      categoricalEquivalences Θ ∧ ∀ (P : (Δ[0] : SSet.{u + 2}) ⟶ _) {ψ : A.val.1 ⟶ Z.val.1}
        (hψ : IsInverseImageFunctor ψ),
        leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (lTopEdge hψ).edge →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) =
          toKanHomotopyCategory.map (lTopHomPoint hψ ≫ lTopSectionEvaluation hp α ho Z) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  have h₃ := fibration_lTopSectionPairsProjection U Z
  obtain ⟨Θ, hΘ, H⟩ := exists_equivalence_leftMappingSpace_undercategoryVertex
    (B := lTopSimplicial.{u}) lTopNerveIso.{u} (LTopStrict.hom hp) (LTopStrict.hom hφ)
    (hyz := h₁) (hxz := h₂) hα (lTopSectionEvaluation_projection _ _ _ _)
  exact ⟨Θ, hΘ, fun P ψ hψ h ↦ H P (LTopStrict.hom hψ) h⟩

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps between
slices in `LTop` under `X`.** Let `U` and `V` be objects of an ∞-topos `X`, with étale inverse images
`π* : X ⟶ X_{/U}` and `ρ* : X ⟶ X_{/V}`. The mapping space `Map_X(V, U)` is equivalent to the
mapping space from `π*` to `ρ*` in the undercategory of `LTop` at `X`. -/
theorem exists_equivalence_leftMappingSpace_lTop_slice_slice {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    ∃ Θ : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U) ⟶
        leftMappingSpace
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ))),
      categoricalEquivalences Θ := by
  have := π.targetTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨Θ, hΘ, -⟩ := exists_equivalence_leftMappingSpace_lTop
    (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
    (sliceUnitSection η) (isFinal_overcategoryVertex_id U) (LTopStrict.of ρ.sourceTopos)
    (categoricalEquivalences_lTopSectionEvaluation_slice π η hη _ _)
    (φ := ρ.inverseImage) (.of_geometricMorphism ρ)
  obtain ⟨d, hd⟩ := exists_mappingSpace_equivalence_lTopSectionPairs_fiber
    (X := LTopStrict.of π.targetTopos) (Z := LTopStrict.of ρ.sourceTopos) (φ := ρ.inverseImage)
    (.of_geometricMorphism ρ) U (isFinal_overcategoryVertex_id V)
  have h₁ := hρ.exists_mappingSpace_equivalence (overcategoryVertex (Edge.id V)) U
  rw [simplicialOvercategoryProjection_overcategoryVertex] at h₁
  obtain ⟨d₁, hd₁⟩ := h₁
  exact ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map d₁ ≫ d ≫ Θ, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hd₁) (categoricalEquivalences.comp_mem _ _ hd hΘ)⟩

end

end HigherToposTheory
