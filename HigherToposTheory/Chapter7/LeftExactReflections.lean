module

public import HigherToposTheory.Chapter7.LeftExactReflectionIntersections

import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.DirectImageStalks

/-!
# Left exact reflections and left exact left adjoints

A left exact functor with a fully faithful right adjoint `G` gives a left exact reflection onto the
objects in the essential image of `G`. Conversely, a left exact reflection onto the objects with a
property `P` gives a left exact left adjoint of the inclusion of the full subcategory of these
objects.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private theorem evalAtVertex_curry {A B : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (x : A _⦋0⦌) : curry h ≫ evalAtVertex x B = IntervalCorrespondence.intervalEdge x ≫ h := by
  rw [comp_evalAtVertex, uncurry_curry]

private theorem δ_curry {A B : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) {f g : A ⟶ B}
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    stdSimplex.δ (1 : Fin 2) ≫ curry h = pointOfFunctor f ∧
      stdSimplex.δ (0 : Fin 2) ≫ curry h = pointOfFunctor g := by
  subst h₀ h₁
  constructor <;>
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, pointOfFunctor, uncurry_functionSpaceVertex,
      ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · first
      | rw [stdSimplex.δ_one_eq_const]; rfl
      | rw [stdSimplex.δ_zero_eq_const]; rfl

/-- A left exact functor `F` with a left exact fully faithful right adjoint `G` gives a left exact
reflection onto the essential image of `G`. -/
theorem IsQuasicategoryLeftAdjoint.exists_isLeftExactReflection {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) (hG : SimplicialMap.IsFullyFaithful G)
    (hF : IsLeftExact F) (hG' : IsLeftExact G) :
    ∃ η : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C,
      IsLeftExactReflection (essentialImageProperty G) η := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  obtain ⟨h₀, h₁⟩ := δ_curry η.h η.h₀ η.h₁
  refine ⟨curry η.h, h₀, ?_, fun x ↦ ?_⟩
  · rw [h₁, functorOfPoint_pointOfFunctor]
    exact hF.comp hG'
  · rw [evalAtVertex_curry, ← η.component_yoneda, isLocalizationMorphism_iff_isIso_precompose_edge]
    refine ⟨⟨SSet.HomotopyCategory.mk (F.app (Opposite.op ⦋0⦌) x), ⟨Iso.refl _⟩⟩, fun z hz ↦ ?_⟩
    exact isIso_preHom_of_image (η.component x) ((unit_iff_isIso_preHom hG η).1 hη x) hz

/-- A left exact reflection onto the objects with the property `P` gives a left exact left adjoint
of the inclusion of the full subcategory of these objects. -/
theorem IsLeftExactReflection.exists_leftAdjoint {P : ObjectProperty C.HomotopyCategory}
    (hfin : AdmitsFiniteColimits C.op) {η : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C}
    (hη : IsLeftExactReflection P η) :
    ∃ L : C ⟶ (fullSubcategory C P : SSet.{u}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι ∧ IsLeftExact L ∧
        L ≫ (fullSubcategory C P).ι = functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ η) := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory C P).ι
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  let Φ := functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ η)
  have hΦ (x : C _⦋0⦌) : P (SSet.HomotopyCategory.mk (Φ.app (op ⦋0⦌) x)) := by
    have h := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
      (hη.isLocalizationMorphism x)).1
    rwa [edgeTarget_eq_yonedaEquiv, ← Category.assoc, ← functorOfPoint_app] at h
  let L : C ⟶ (fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift Φ (range_le_fullSubcategory_of_vertices _ _ hΦ)
  have hL : L ≫ i = Φ := Subcomplex.lift_ι _ _
  refine ⟨L, ?_, ?_, hL⟩
  · obtain ⟨e₀, e₁⟩ := δ_curry (uncurry η) rfl rfl
    rw [curry_uncurry] at e₀ e₁
    have h₀ : ι₀ ≫ uncurry η = 𝟙 C := by
      rw [← functorOfPoint_pointOfFunctor (ι₀ ≫ uncurry η), ← e₀, hη.source_eq,
        functorOfPoint_pointOfFunctor]
    have h₁ : ι₁ ≫ uncurry η = L ≫ i := by
      rw [← functorOfPoint_pointOfFunctor (ι₁ ≫ uncurry η), ← e₁, hL]
    let θ : AdjunctionUnitTransformation L i := simplicialHomotopyOfCylinder (uncurry η) h₀ h₁
    refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨θ, ?_⟩
    refine (unit_iff_isIso_preHom hi θ).2 fun x y ↦ ?_
    have h := hη.isLocalizationMorphism x
    rw [show η ≫ evalAtVertex x C = SSet.yonedaEquiv.symm (θ.component x).edge by
      rw [θ.component_yoneda, ← evalAtVertex_curry]
      exact congrArg (· ≫ _) (curry_uncurry η).symm,
      isLocalizationMorphism_iff_isIso_precompose_edge] at h
    exact h.2 _ ((mem_fullSubcategory_obj_zero _ _).1 y.property)
  · refine (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ t ht ↦ ?_
    apply isLimitDiagram_of_fullyFaithful hi
    rw [Category.assoc, hL]
    exact hη.isLeftExact.isLimitDiagram_postcomp ‹_› ht

end

end HigherToposTheory
