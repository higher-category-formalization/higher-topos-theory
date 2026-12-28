module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleRestrictionUnit
public import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.PresheafRightAdjoints

/-! The literal restriction is a localization of ambient presheaves. -/

@[expose] public noncomputable section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

local notation "A" => nerve (Discrete I)
local notation "B" => nerve (SmallAffineEtale K)
local notation "j" => nerveMap (smallAffineBasis K)

private def ambientPresheafIso (C : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C where
  hom := { app := fun _ ↦ TypeCat.ofHom ULift.down }
  inv := { app := fun _ ↦ TypeCat.ofHom ULift.up }
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by ext n x; rfl

private theorem isInfinityTopos_affinePresheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) :=
  (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u, u + 1} C).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (ambientPresheafIso C).hom)

/-- Literal chart restriction is a reflective localization of the ambient presheaves. -/
theorem affinePresheafRestriction_isLocalizationFunctor :
    IsLocalizationFunctor (affinePresheafRestriction K) := by
  let R := affinePresheafRestriction K
  let S := presheaves.pushforward j
  have hS : IsQuasicategoryLeftAdjoint S R := presheaves.pushforward_isLeftAdjoint j
  obtain ⟨T, hR⟩ := (isInfinityTopos_affinePresheaves B).exists_rightAdjoint
    (isInfinityTopos_affinePresheaves A) (f := R) (affinePresheafRestriction_preservesSmallColimits K)
  have hcomp : IsQuasicategoryLeftAdjoint (S ≫ R) (T ≫ R) :=
    isQuasicategoryLeftAdjoint_comp S R R T hS hR
  have hadj : IsQuasicategoryLeftAdjoint (𝟙 (presheaves A)) (T ≫ R) :=
    hcomp.of_areHomotopic_left (affinePushforward_restrict_areHomotopic K)
  have hId : IsQuasicategoryLeftAdjoint (𝟙 (presheaves A)) (𝟙 (presheaves A)) :=
    isQuasicategoryLeftAdjoint_of_iso (Iso.refl _)
  exact ⟨T, hR, hR.isFullyFaithful_right_iff_areHomotopic_id.2
    (hadj.areHomotopic_rightAdjoint hId)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
