module

public import HigherToposTheory.Chapter6.SliceMappingSpaces

import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Slices and base change of ∞-topoi (HTT Remark 6.3.5.8)

Let `f* : X ⟶ Y` be the inverse image of a geometric morphism of ∞-topoi and let `U` be an object of
`X`. HTT Remark 6.3.5.8 says that
```
    X   ⟶     Y
    ↓          ↓
  X_{/U} ⟶ Y_{/f*(U)}
```
is a pushout square in the ∞-category `LTop` of ∞-topoi and inverse image functors. So mapping
into an ∞-topos `Z` should give a homotopy pullback square of mapping spaces.

- `exists_isPullback_sectionPairs`: the pairs `(φ, 1 ⟶ φ(f*(U)))` with `φ` in `Fun*(Y, Z)` are the
  strict base change of the pairs `(ψ, 1 ⟶ ψ(U))` with `ψ` in `Fun*(X, Z)`.
- `exists_equivalence_pullback_inverseImageCore_slice`: for every `Z`, the mapping space from
  `Y_{/f*(U)}` is equivalent, over the mapping space from `Y`, to the homotopy pullback of the
  mapping spaces from `X_{/U}` and `Y` over the one from `X`.

This is weaker than the printed remark. The pushout square of `LTop` is
`exists_isPushoutSquare_lTop_slice` in `LTopSlicePushouts`. In the present module mapping spaces are
the Kan complexes `inverseImageCore`. The projection from the homotopy pullback to the mapping space
from `X_{/U}` is not identified with the composition with the lower functor of the square, and the
naturality in `Z` is not stated.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

variable {X Y Z : SSet.{u + 1}}

private theorem inverseImageRestriction_evaluation {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    (U : X _⦋0⦌) (Z : SSet.{u + 1}) :
    inverseImageRestriction hf Z ≫ inverseImageEvaluation U Z =
      inverseImageEvaluation (f.app (op ⦋0⦌) U) Z := by
  rw [inverseImageEvaluation, inverseImageRestriction_ι_assoc, pre_evaluation]
  rfl

/-- The pairs of `φ` in `Fun*(Y, Z)` and an arrow `1 ⟶ φ(f(U))` are the base change of the pairs of
`ψ` in `Fun*(X, Z)` and an arrow `1 ⟶ ψ(U)`. -/
theorem exists_isPullback_sectionPairs {f : X ⟶ Y} (hf : IsInverseImageFunctor f) (U : X _⦋0⦌)
    (Z : SSet.{u + 1}) :
    ∃ m : sectionPairs (f.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z,
      m ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      IsPullback m (pullback.snd _ _) (pullback.snd _ _) (inverseImageRestriction hf Z) := by
  have e := inverseImageRestriction_evaluation hf U Z
  let m : sectionPairs (f.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ inverseImageRestriction hf Z)
      (by rw [Category.assoc, e, pullback.condition])
  have h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  refine ⟨m, h₁, IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := inverseImageEvaluation U Z)
    (v₁₃ := pointedObjectsTarget Z) ?_ (pullback.lift_snd _ _ _) (.of_hasPullback _ _)⟩
  rw [h₁, e]
  exact .of_hasPullback _ _

/-- **[HTT Remark 6.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637), on mapping
spaces.** Let `f* : X ⟶ Y` be an inverse image functor and let `U` be an object of `X`. For every
∞-topos `Z`, the mapping space from `Y_{/f*(U)}` to `Z` is the homotopy pullback of the mapping
spaces from `X_{/U}` and `Y` over the one from `X`: the composition with `X ⟶ X_{/U}` is a homotopy
equivalence `c` followed by a Kan fibration `q`, and the mapping space from `Y_{/f*(U)}` is
equivalent over the one from `Y` to the base change of `q`. -/
theorem exists_equivalence_pullback_inverseImageCore_slice (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌} (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (E : SSet.{u + 1}) (c : inverseImageCore
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z ⟶ E)
      (q : E ⟶ inverseImageCore X Z) (d : inverseImageCore (simplicialOvercategory
        (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Z ⟶
          pullback q (inverseImageCoreRestriction (.of_geometricMorphism f) Z)),
      categoricalEquivalences c ∧ Fibration q ∧
      c ≫ q = inverseImageCoreRestriction (.of_geometricMorphism π) Z ∧
      categoricalEquivalences d ∧
      d ≫ pullback.snd _ _ = inverseImageCoreRestriction (.of_geometricMorphism ρ) Z := by
  have := π.targetTopos.quasicategory_ambient
  have := ρ.targetTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors Y Z
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z
  have := quasicategory_inverseImageFunctors (simplicialOvercategory
    (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  have : (sectionPairs (f.inverseImage.app (op ⦋0⦌) U) Z).Quasicategory :=
    quasicategory_sectionPairs hZ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  have hc {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] {g : A ⟶ B}
      (hg : categoricalEquivalences g) : categoricalEquivalences (equivalenceCoreMap g) := by
    have := equivalenceCore_kanComplex A
    have := equivalenceCore_kanComplex B
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hg)
  let Φ := sectionComparison (.of_geometricMorphism π) (sliceUnitSection η)
    (isFinal_overcategoryVertex_id U) Z
  let Ψ := sectionComparison (.of_geometricMorphism ρ) (sliceUnitSection θ)
    (isFinal_overcategoryVertex_id _) Z
  have hΦ : categoricalEquivalences Φ := categoricalEquivalences_sectionComparison_slice
    π.targetTopos π η hη _ rfl _ hZ
  have hΨ : categoricalEquivalences Ψ := categoricalEquivalences_sectionComparison_slice
    ρ.targetTopos ρ θ hθ _ rfl _ hZ
  let q : sectionPairs U Z ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  let r : sectionPairs (f.inverseImage.app (op ⦋0⦌) U) Z ⟶
    (inverseImageFunctors Y Z : SSet.{u + 1}) := pullback.snd _ _
  have hq : IsLeftFibration q := isLeftFibration_sectionPairs_snd hZ U
  have hr : IsLeftFibration r := isLeftFibration_sectionPairs_snd hZ _
  obtain ⟨m, -, hm⟩ := exists_isPullback_sectionPairs (.of_geometricMorphism f) U Z
  have h : IsPullback (equivalenceCoreMap m) (equivalenceCoreMap r) (equivalenceCoreMap q)
      (equivalenceCoreMap (inverseImageRestriction (.of_geometricMorphism f) Z)) := by
    refine IsPullback.of_right (h₁₂ := (equivalenceCore _).ι) (h₂₂ := (equivalenceCore _).ι)
      (v₁₃ := q) ?_ ?_ hq.isPullback_equivalenceCoreMap
    · rw [equivalenceCoreMap_ι, equivalenceCoreMap_ι]
      exact hr.isPullback_equivalenceCoreMap.paste_horiz hm
    · exact (equivalenceCoreFunctor.map_comp m q).symm.trans
        ((congrArg equivalenceCoreMap hm.w).trans (equivalenceCoreFunctor.map_comp r _))
  let i := h.isoPullback
  have hi : categoricalEquivalences i.hom := categoricalEquivalences.of_isIso i.hom
  refine ⟨equivalenceCore (sectionPairs U Z), equivalenceCoreMap Φ, equivalenceCoreMap q,
    equivalenceCoreMap Ψ ≫ i.hom, hc hΦ, hq.fibration_equivalenceCoreMap, ?_,
    categoricalEquivalences.comp_mem _ _ (hc hΨ) hi, ?_⟩
  · exact (equivalenceCoreFunctor.map_comp Φ q).symm.trans
      (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (equivalenceCoreMap Ψ ≫ ·)
      h.isoPullback_hom_snd).trans ?_)
    exact (equivalenceCoreFunctor.map_comp Ψ r).symm.trans
      (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _))

end

end HigherToposTheory
