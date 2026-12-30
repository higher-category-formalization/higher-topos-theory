module

public import HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.TruncatedMorphisms

/-! The constant equator cone and identity localization at a final object,
for the degree-one boundary of HTT Remark 6.5.1.5. -/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.Chapter5.ArrowLimits
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

omit [C.Quasicategory] in
private theorem zeroEquator_projection_trivial (hx : IsFinal C x) :
    trivialKanFibrations (simplicialOvercategoryProjection (SSet.const x : Equator 0 ⟶ C)) := by
  have ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).1 hx
  have hp := trivialKanFibrations.of_isPullback (pairSlices_isPullback x x) ht
  have hpair := trivialKanFibrations.comp_mem _ _ hp ht
  erw [simplicialOvercategoryRestrict_projection] at hpair
  have he : pairEquatorIso.hom ≫ (SSet.const x : Equator 0 ⟶ C) = pairDiagram x x := by
    rw [SSet.comp_const, pairDiagram]
    exact coprod.hom_ext (by rw [SSet.comp_const, coprod.inl_desc])
      (by rw [SSet.comp_const, coprod.inr_desc])
  have h := trivialKanFibrations.comp_mem (restrictIso pairEquatorIso he).hom _
    (trivialKanFibrations.of_isIso _) hpair
  rwa [restrictIso, simplicialOvercategoryRestrict_projection] at h

/-- The literal constant cone on the two vertices of `∂Δ[1]` is limiting. -/
theorem isLimit_zeroEquator_of_final (hx : IsFinal C x) :
    IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) (Equator 0) ⟶ C) := by
  let c : simplicialJoin (Δ[0] : SSet.{u}) (Equator 0) ⟶ C := SSet.const x
  apply (isLimitDiagram_iff_trivialKanFibrations_restrict c).2
  change trivialKanFibrations (simplicialOvercategoryRestrict (p := c) (simplicialJoinInr _ _) rfl)
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) (Equator 0)) := mono_inr _ _
  apply trivial_of_rightFibration_categorical (isRightFibration_simplicialOvercategoryRestrict _ _)
  have h : trivialKanFibrations (simplicialOvercategoryProjection (simplicialJoinInr _ _ ≫ c)) := by
    rw [show c = SSet.const x from rfl, SSet.comp_const]
    exact zeroEquator_projection_trivial hx
  apply categoricalEquivalences.of_postcomp _ _ (categorical_of_trivial h)
  rw [simplicialOvercategoryRestrict_projection]
  have hr := trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (p := c) (simplicialJoinInl _ _) (leftAnodyneExtensions_simplicialJoinInl_point _)
    (SSet.comp_const _ x)
  have ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).1 hx
  have ha := trivialKanFibrations.comp_mem _ _ hr ht
  rw [simplicialOvercategoryRestrict_projection] at ha
  exact categorical_of_trivial ha

/-- On a discrete object, the identity itself is a zero-truncation unit. -/
theorem identity_zeroLocalization (hx : IsTruncatedObject 0 x) :
    IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm (Edge.id x).edge) := by
  apply (isLocalizationMorphism_iff_isIso_precompose_edge _ (Edge.id x)).2
  refine ⟨hx, fun z _ ↦ ?_⟩
  have := (isIso_eEdge_iff (Edge.id x)).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
  exact isIso_preHom (eEdge (Edge.id x)) (eVertex C z)

/-- The identity edge of any vertex is final in the point slice over that vertex. -/
theorem isFinal_overcategoryVertex_id (x : C _⦋0⦌) :
    IsFinal _ (overcategoryVertex (Edge.id x)) :=
  (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (Edge.id x)).1
      ((isTruncatedMorphism_neg_two_iff_isIso _).2
        (by rw [HomotopyCategory.homMk_id]; infer_instance)))

/-- A sphere truncation requiring no presentability assumption. Both the
last-vertex evaluation and the unit in the original point slice are identities. -/
@[expose] def SphereTruncation.ofFinalZero (hx : IsFinal C x) : SphereTruncation x 0 where
  cone := SSet.const x
  cone_restrict := SSet.comp_const _ _
  isLimit := isLimit_zeroEquator_of_final hx
  apex := x
  evaluation := Edge.id x
  evaluation_eq := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, SSet.comp_const]
  object := overcategoryVertex (Edge.id x)
  unit := Edge.id _
  isLocalization := identity_zeroLocalization
    (((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id x)).mono (by decide))

end

end HigherToposTheory.RelativeHomotopyBoundary
