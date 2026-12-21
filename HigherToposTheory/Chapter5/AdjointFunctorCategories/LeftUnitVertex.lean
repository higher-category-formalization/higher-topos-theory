module

public import HigherToposTheory.Chapter4.GeneralLeftExtension
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.CurryUnits
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RelativeRowRestriction

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

private abbrev Pt := (Δ[0] : SSet.{u})

/-- The actual map out of the left extension cylinder classified by the
right functor and its specified unit. -/
def leftUnitExtension {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) : LeftExtensionCylinder f ⟶ C :=
  (LeftExtensionCylinder.isPushout f).desc η.h g η.h₁

theorem leftUnitExtension_source {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    LeftExtensionCylinder.sourceIn f ≫ leftUnitExtension η = 𝟙 C := by
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, leftUnitExtension,
    IsPushout.inl_desc]
  exact η.h₀

/-- The vertex in the strict restriction fiber represented by the original
unit and right functor, with restriction literally the identity. -/
def leftUnitVertex {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (fixedRestriction (LeftExtensionCylinder.sourceIn f) (identityFunctorVertex C)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst (LeftExtensionCylinder f) Pt ≫ leftUnitExtension η))
    (𝟙 Pt) (by
      have h : (SSet.const (identityFunctorVertex C) : Pt ⟶ (ihom C).obj C) =
          curry (fst C Pt) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [Category.id_comp, h]
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, uncurry_curry, whiskerRight_fst_assoc,
        leftUnitExtension_source, Category.comp_id]))

/-- The fixed-left row fills precisely by strong initiality of its given
unit vertex. This formulation keeps the actual strict restriction fiber. -/
theorem fillLeftUnitRow {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g)
    (hη : IsInitial _ (leftUnitVertex η)) (n : ℕ)
    (a : (boundary.{u} (n+1)).toSSet ⟶
      fixedRestriction (LeftExtensionCylinder.sourceIn f) (identityFunctorVertex C))
    (ha : a.app (op ⦋0⦌) (boundaryFirstVertex n) = leftUnitVertex η) :
    ∃ v : (Δ[n+1] : SSet.{u}) ⟶
      fixedRestriction (LeftExtensionCylinder.sourceIn f) (identityFunctorVertex C),
      (boundary (n+1)).ι ≫ v = a :=
  (isInitial_iff_boundary.1 hη) n a ha

end
end HigherToposTheory.AdjointFunctorCategories
