module

public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter6.PointedObjectsFibration
public import HigherToposTheory.Chapter6.SliceInverseImages

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# The slice ∞-topos classifies sections

HTT Definition 6.3.5.4, Proposition 6.3.5.5 and Corollary 6.3.5.6. All ∞-topoi are in
`SSet.{u + 1}` and have small colimits indexed by `SSet.{u}`, also the test object `Z` in the
universal property.

- `IsClassifyingToposForSections f α ho`: the arrow `α : 1 ⟶ f*(U)` exhibits `Y` as a classifying
  ∞-topos for sections of `U`. The printed square is drawn here with the restriction as the left
  map. Homotopy pullback squares are those of the Joyal model structure.
- `isClassifyingToposForSections_slice`: the slice `X_{/U}` classifies sections of `U`. The right
  adjoint `π*` and the unit are arbitrary, and `α` is any arrow in the homotopy class of the unit.
- `exists_isClassifyingToposForSections`: a classifying ∞-topos exists for every object.
- `exists_leftFibration_inverseImageRestriction_slice`: the composition with `π*` is an equivalence
  followed by a left fibration whose fibre over `φ` is `Map_Z(1, φ(U))`.
- `exists_inverseImageFunctor_slice_iff`: `φ` factors through `π*` if and only if `φ(U)` has a
  section.

The proof differs from the printed one. HTT compares functors on the correspondence of the
adjunction `π_! ⊣ π*` by left Kan extensions. Here the inverse functor is constructed directly, as
the functor `(a ⟶ U) ↦ φ(a) ×_{φ(U)} 1`; see `SliceInverseImages`. In the printed proof the arrow
`α₀` starts at `1_U` and has target `U`, not the final object of `X`.

The printed corollary says that the composition with `π*` itself is a left fibration. This can fail
for every choice of `π*`, which is only determined up to equivalence. Let `U` be an empty space in
the ∞-category `X` of spaces. Parallel edges of its slice are equal, so no `π*` is a monomorphism of
simplicial sets, and then the composition with `π*` is not a left fibration for a suitable `Z`. This
is proved in `SliceLeftFibrationCounterexample`. The statement here holds for every choice of `π*`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint cylinderMappingFiber IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Classifying ∞-topoi for sections -/

section Definition

variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) {U : X _⦋0⦌} {o : Y _⦋0⦌}
  (α : Edge o (f.inverseImage.app (op ⦋0⦌) U)) (ho : IsFinal Y o)

/-- The square of HTT Definition 6.3.5.4,
```
  Fun*(Y, Z) ⟶ Z_*
      ↓          ↓
  Fun*(X, Z) ⟶ Z
```
The upper map is the evaluation at `α`, the left map is the composition with `f*`, the lower map is
the evaluation at `U`, and the right map takes a pointed object `1 ⟶ z` to `z`. -/
theorem sectionClassifyingSquare (Z : SSet.{u + 1}) :
    CommSq (inverseImagePointedEvaluation α ho Z)
      (inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism f) Z)
      (pointedObjectsTarget Z) (inverseImageEvaluation U Z) :=
  ⟨inverseImagePointedEvaluation_target _ α ho Z⟩

/-- **HTT Definition 6.3.5.4.** Let `f : Y ⟶ X` be a geometric morphism of ∞-topoi with inverse
image `f*`, let `U` be an object of `X` and let `α : 1 ⟶ f*(U)` be an arrow of `Y` with final
source. Then `α` exhibits `Y` as a *classifying ∞-topos for sections of `U`* if for every ∞-topos
`Z` the square `sectionClassifyingSquare` is a homotopy pullback square of ∞-categories. Here `X`,
`Y` and `Z` are ∞-topoi in the same universe. -/
def IsClassifyingToposForSections : Prop :=
  ∀ Z : SSet.{u + 1}, IsInfinityTopos.{u, u + 1} Z →
    IsJoyalHomotopyPullback (sectionClassifyingSquare f α ho Z)

/-- The square is a homotopy pullback square exactly when `Fun*(Y, Z)` is equivalent to the
simplicial set of pairs of `φ` in `Fun*(X, Z)` and an arrow `1 ⟶ φ(U)`. -/
theorem isJoyalHomotopyPullback_sectionClassifyingSquare_iff {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    IsJoyalHomotopyPullback (sectionClassifyingSquare f α ho Z) ↔
      categoricalEquivalences
        (sectionComparison (IsInverseImageFunctor.of_geometricMorphism f) α ho Z) := by
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have hf : categoricalFibrations (pointedObjectsTarget Z) :=
    categoricalFibrations_of_isLeftFibration
      (isLeftFibration_pointedObjectsTarget hZ.connectivityAmbient.exists_isFinal)
  rw [← isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback,
    isJoyalHomotopyCartesian_iff_of_fibrantCospan (sectionClassifyingSquare f α ho Z) (𝟙 _) (𝟙 _)
      (Category.id_comp _) (Category.id_comp _) hf
      (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)]
  refine iff_of_eq (congrArg _ ?_)
  apply pullback.hom_ext
  · rw [joyalPullbackGap_fst, Category.comp_id, sectionComparison_fst]
  · rw [joyalPullbackGap_snd, Category.comp_id, sectionComparison_snd]

end Definition

/-! ### The slice -/

section Slice

variable {X Z : SSet.{u + 1}} {U : X _⦋0⦌}

/-- The component `1_U ⟶ π*(U)` of the unit of the adjunction `π_! ⊣ π*` at the final object
`1_U = (U ⟶ U)` of the slice. Since `π_!(1_U) = U`, it is adjoint to the identity of `U`. -/
def sliceUnitSection {r : X ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) r) :
    Edge (overcategoryVertex (Edge.id U)) (r.app (op ⦋0⦌) U) :=
  (homEdge η (sliceOne U)).ofEq rfl
    (congrArg (r.app (op ⦋0⦌)) (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)))

variable [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
  (hX : IsInfinityTopos.{u, u + 1} X)
  (π : GeometricMorphism.{u, u + 1}
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
  (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
  (hη : η.IsUnit)
  (α : Edge (overcategoryVertex (Edge.id U)) (π.inverseImage.app (op ⦋0⦌) U))
  (hα : homMk α = homMk (sliceUnitSection η))
  (ho : IsFinal _ (overcategoryVertex (Edge.id U)))

include hX hη hα

/-- Inverse image functors on the slice are pairs of an inverse image functor `φ` on `X` and an
arrow `1 ⟶ φ(U)`. -/
theorem categoricalEquivalences_sectionComparison_slice (hZ : IsInfinityTopos.{u, u + 1} Z) :
    categoricalEquivalences
      (sectionComparison (IsInverseImageFunctor.of_geometricMorphism π) α ho Z) := by
  have hr := IsInverseImageFunctor.of_geometricMorphism π
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  exact categoricalEquivalences_of_areHomotopic
    (areHomotopic_sectionComparison hZ hr hα.symm ho)
    (categoricalEquivalences_sectionComparison hX hZ hr η hη (sliceUnitSection η) rfl ho)

/-- **HTT Proposition 6.3.5.5.** Let `X` be an ∞-topos, let `U` be an object of `X` and let `π*` be
a right adjoint of the projection `π_! : X_{/U} ⟶ X`. Let `α : 1_U ⟶ π*(U)` be adjoint to the
identity `π_!(1_U) = U`. Then `α` exhibits `X_{/U}` as a classifying ∞-topos for sections of `U`. -/
theorem isClassifyingToposForSections_slice : IsClassifyingToposForSections π α ho :=
  fun _ hZ ↦ (isJoyalHomotopyPullback_sectionClassifyingSquare_iff π α ho hZ).2
    (categoricalEquivalences_sectionComparison_slice hX π η hη α hα ho hZ)

omit hX hη hα in
/-- **Existence of classifying ∞-topoi for sections.** Every object `U` of an ∞-topos `X` has a
classifying ∞-topos for its sections, with underlying ∞-category the slice `X_{/U}`. -/
theorem exists_isClassifyingToposForSections (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    ∃ (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
      (α : Edge (overcategoryVertex (Edge.id U)) (π.inverseImage.app (op ⦋0⦌) U))
      (ho : IsFinal _ (overcategoryVertex (Edge.id U))),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage ∧
        IsClassifyingToposForSections π α ho := by
  have := hX.quasicategory_ambient
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  have := π.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  exact ⟨π, sliceUnitSection η, isFinal_overcategoryVertex_id U, hπ,
    isClassifyingToposForSections_slice hX π η hη _ rfl _⟩

omit hη hα in
/-- **HTT Corollary 6.3.5.6.** Composition with `π*` is a left fibration up to equivalence: it is
the composite of an equivalence `c` and a left fibration `q : E ⟶ Fun*(X, Z)`. The fibre of `q` over
`φ` is equivalent to the mapping space `Map_Z(1, φ(U))`, for every final object `1` of `Z`. -/
theorem exists_leftFibration_inverseImageRestriction_slice
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (E : SSet.{u + 1}) (c : (inverseImageFunctors
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z : SSet.{u + 1}) ⟶ E)
      (q : E ⟶ (inverseImageFunctors X Z : SSet.{u + 1})),
      categoricalEquivalences c ∧ IsLeftFibration q ∧
      c ≫ q = inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z ∧
      ∀ (φ : (inverseImageFunctors X Z : SSet.{u + 1}) _⦋0⦌) (t : Z _⦋0⦌), IsFinal Z t →
        ∃ d : cylinderMappingFiber t ((inverseImageEvaluation U Z).app (op ⦋0⦌) φ) ⟶
            pullback q (SSet.const φ : (Δ[0] : SSet.{u + 1}) ⟶ _), categoricalEquivalences d := by
  have := hX.quasicategory_ambient
  have := hZ.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  refine ⟨sectionPairs U Z, _, pullback.snd _ _,
    categoricalEquivalences_sectionComparison_slice hX π η hη (sliceUnitSection η) rfl
      (isFinal_overcategoryVertex_id U) hZ,
    isLeftFibration_sectionPairs_snd hZ U, sectionComparison_snd _ _ _ _, fun φ t ht ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := exists_mappingSpace_equivalence_pointedObjectsTarget_fiber ht
    ((inverseImageEvaluation U Z).app (op ⦋0⦌) φ)
  have h := (IsPullback.of_hasPullback
    (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
    (SSet.const φ : (Δ[0] : SSet.{u + 1}) ⟶ _)).paste_horiz
      (IsPullback.of_hasPullback (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
  rw [SSet.const_comp] at h
  exact ⟨c ≫ h.isoPullback.inv,
    categoricalEquivalences.comp_mem _ _ hc (categoricalEquivalences.of_isIso _)⟩

omit hη hα in
/-- An inverse image functor `φ` on `X` factors up to homotopy through `π* : X ⟶ X_{/U}` and an
inverse image functor on the slice exactly when `φ(U)` has a section, an arrow with final source. -/
theorem exists_inverseImageFunctor_slice_iff
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) :
    (∃ F : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ Z,
        IsInverseImageFunctor F ∧ AreHomotopic (π.inverseImage ≫ F) φ) ↔
      ∃ t : Z _⦋0⦌, IsFinal Z t ∧ Nonempty (Edge t (φ.app (op ⦋0⦌) U)) := by
  have := hX.quasicategory_ambient
  have := hZ.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  have ho := isFinal_overcategoryVertex_id U
  have := functorSimplicialSet_quasicategory X Z
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  constructor
  · rintro ⟨F, hF, H⟩
    obtain ⟨e⟩ := H.nonempty_iso_app U
    obtain ⟨s, -⟩ := exists_homMk_eq (homMk ((sliceUnitSection η).map F) ≫ e.hom)
    exact ⟨_, hF.isFinal ho, ⟨s⟩⟩
  · rintro ⟨t, ht, ⟨s⟩⟩
    let v : (Δ[0] : SSet.{u + 1}) ⟶ sectionPairs U Z :=
      pullback.lift (SSet.const (pointedArrow ht s)) (SSet.const (inverseImageVertex hφ)) (by
        rw [SSet.const_comp, SSet.const_comp, pointedObjectsTarget_app_pointedArrow,
          inverseImageEvaluation_app_inverseImageVertex])
    obtain ⟨r, -, hr⟩ := (categoricalEquivalences_iff_exists_inverse _).1
      (categoricalEquivalences_sectionComparison_slice hX π η hη (sliceUnitSection η) rfl ho hZ)
    have hr := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
    let x := SSet.yonedaEquiv v
    let F := r.app (op ⦋0⦌) x
    have hF := mem_inverseImageFunctors.1 F.property
    refine ⟨_, hF, ?_⟩
    obtain ⟨e⟩ := hr.nonempty_iso_app x
    have e' := (mapHomotopyCategory (pullback.snd (pointedObjectsTarget Z)
      (inverseImageEvaluation U Z) ≫ (inverseImageFunctors X Z).ι)).mapIso e
    have h₁ : (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫
        (inverseImageFunctors X Z).ι).app (op ⦋0⦌) x = functionSpaceVertexEquiv X Z φ := by
      refine (SSet.yonedaEquiv_comp v _).symm.trans ?_
      rw [pullback.lift_snd_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
      exact inverseImageVertex_val hφ
    have h₂ : (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫
        (inverseImageFunctors X Z).ι).app (op ⦋0⦌) ((r ≫ sectionComparison
          (IsInverseImageFunctor.of_geometricMorphism π) (sliceUnitSection η) ho Z).app
            (op ⦋0⦌) x) =
        functionSpaceVertexEquiv X Z
          (π.inverseImage ≫ (functionSpaceVertexEquiv _ Z).symm F.1) := by
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      have h := (sectionComparison_snd_assoc (IsInverseImageFunctor.of_geometricMorphism π)
        (sliceUnitSection η) ho Z
        (inverseImageFunctors X Z).ι).trans (inverseImageRestriction_ι _ Z)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) F
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← h₁, ← h₂]
    exact ⟨e'⟩

end Slice

end

end HigherToposTheory
