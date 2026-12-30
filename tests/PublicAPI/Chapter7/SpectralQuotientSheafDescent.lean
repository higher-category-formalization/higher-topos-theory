module

import HigherToposTheory

/-!
Public API check for `HigherToposTheory.Chapter7.SpectralQuotientSheafDescent`.
-/

open CategoryTheory Topology HigherToposTheory.SpectralQuotientSheafDescent

universe u

example : List Lean.Name := [
  ``finite_bad_overlap_shrink,
  ``stalkPushforward_natural,
  ``stalkComparison,
  ``stalkComparison_natural,
  ``stalkComparison_specializes,
  ``stalkComparison_counit,
  ``constructedAdjunction_unit,
  ``isIso_stalkComparison,
  ``isIso_of_isIso_pullback_map,
  ``stalkPushforward_injective_of_specializes,
  ``stalkPushforward_surjective_of_specializes,
  ``Overconvergent,
  ``overconvergent_iff_bijective,
  ``overconvergent_pullback,
  ``Overconvergent.of_iso,
  ``stalkPushforward_generic_bijective,
  ``counit_isIso_iff,
  ``counit_isIso_iff_bijective,
  ``unit_isIso,
  ``isIso_unit,
  ``pullbackFullyFaithful,
  ``mem_essImage_pullback_iff,
  ``valuativeQuotientMap,
  ``valuativeQuotient_proj_genericOf,
  ``valuativeQuotient_genericOf_specializes,
  ``valuativeQuotient_unit_isIso,
  ``valuativeQuotient_counit_isIso_iff,
  ``valuativeQuotientPullbackFullyFaithful,
  ``valuativeQuotient_mem_essImage_iff]

-- Overconvergence unfolds to the invertibility of the specialization maps of stalks.
example {X Y : TopCat.{u}} (p : X ⟶ Y) (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x)
    (F : X.Sheaf (Type u)) :
    Overconvergent p η hgen F ↔ ∀ x : X, IsIso (F.presheaf.stalkSpecializes (hgen x)) :=
  Iff.rfl

-- The stalk comparison unfolds to the stalk of the unit followed by `stalkPushforward`.
example {X Y : TopCat.{u}} (p : X ⟶ Y) (B : Y.Sheaf (Type u)) (x : X) :
    stalkComparison p B x =
      (TopCat.Presheaf.stalkFunctor (Type u) (p x)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B).hom ≫
        ((TopCat.Sheaf.pullback (Type u) p).obj B).presheaf.stalkPushforward (Type u) p x :=
  rfl
