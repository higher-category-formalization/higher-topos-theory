module

public import HigherToposTheory.Chapter7.SmallEtaleAffineModelGraphs
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-! The affine restriction adjunction for the chosen local étale models. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure
attribute [local instance] HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

/-- The ordinary right Kan extension along the exact affine inclusion. -/
abbrev extendAffinePresheaves :
    ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) ⥤ ((Site X)ᵒᵖ ⥤ SSet.{u}) :=
  (smallAffineInclusion X).op.ran

def restrictAffineAdjunction : restrictAffinePresheaves X ⊣ extendAffinePresheaves X :=
  (smallAffineInclusion X).op.ranAdjunction SSet.{u}

theorem restrictAffineAdjunction_counit_isIso :
    IsIso (restrictAffineAdjunction X).counit := by
  unfold restrictAffineAdjunction
  let j := (smallAffineInclusion X).op
  let : ∀ F : (AffineSite X)ᵒᵖ ⥤ SSet.{u}, j.HasPointwiseRightKanExtension F :=
    fun F U ↦ inferInstanceAs (Limits.HasLimit (StructuredArrow.proj U j ⋙ F))
  exact Functor.reflective' j

theorem restrictAffinePresheaves_map_cofibration
    {F G : (Site X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    (h : letI := (hullModels X).M; Cofibration f) :
    letI := (affineModels X).M; Cofibration ((restrictAffinePresheaves X).map f) := by
  simp only [cofibration_iff, (hullModels X).hMcof, (affineModels X).hMcof,
    injectiveCofibrations_iff] at h ⊢
  exact fun A ↦ h ((smallAffineInclusion X).op.obj A)

theorem restrictAffineAdjunction_isQuillen :
    letI := (hullModels X).M
    letI := (affineModels X).M
    IsQuillenAdjunction (restrictAffineAdjunction X) := by
  let := (hullModels X).M
  let := (affineModels X).M
  constructor
  · intro F G f hf
    exact (cofibration_iff _).1 (restrictAffinePresheaves_map_cofibration X f
      ((cofibration_iff _).2 hf))
  · intro F G f hf
    exact ⟨(cofibration_iff _).1 (restrictAffinePresheaves_map_cofibration X f
      ((cofibration_iff _).2 hf.1)),
      (weakEquivalence_iff _).1 ((weakEquivalence_restrictAffine_iff X f).2
        ((weakEquivalence_iff _).2 hf.2))⟩

/-- Literal restriction gives a Quillen equivalence of the chosen local models. -/
theorem restrictAffineAdjunction_weakEquivalenceCriterion :
    letI := (hullModels X).M
    letI := (affineModels X).M
    (restrictAffineAdjunction_isQuillen X).WeakEquivalenceCriterion := by
  let := (hullModels X).M
  let := (affineModels X).M
  intro F G _ _ f
  let := restrictAffineAdjunction_counit_isIso X
  rw [Adjunction.homEquiv_counit, weakEquivalence_postcomp_iff]
  exact (weakEquivalence_restrictAffine_iff X f).symm

/-- The resulting equivalence on the actual local weak-equivalence localizations. -/
theorem restrictAffineAdjunction_leftDerived_isEquivalence :
    letI := (hullModels X).M
    letI := (affineModels X).M
    (restrictAffineAdjunction_isQuillen X).leftDerived.IsEquivalence := by
  let := (hullModels X).M
  let := (affineModels X).M
  exact (restrictAffineAdjunction_isQuillen X).left_isEquivalence_iff_criterion.2
    (restrictAffineAdjunction_weakEquivalenceCriterion X)

end HigherToposTheory.SmallEtaleLimitSite
