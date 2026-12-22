module

import HigherToposTheory.Chapter1.KanJoyalLocalization

/-! Names exported by the module for HTT Remark 1.2.5.6 and by the general module below it. -/

open HigherToposTheory

example : List Lean.Name := [
  ``isIso_counit_of_isLocalization,
  ``exists_fibrant_iso,
  ``LeftBousfieldLocalization.leftDerivedIdentity,
  ``LeftBousfieldLocalization.rightDerivedIdentity,
  ``LeftBousfieldLocalization.derivedIdentityAdjunction,
  ``LeftBousfieldLocalization.leftDerivedIdentityIso,
  ``LeftBousfieldLocalization.leftDerivedIdentity_isLocalization,
  ``LeftBousfieldLocalization.rightDerivedIdentityFullyFaithful,
  ``LeftBousfieldLocalization.rightDerivedIdentityIso,
  ``LeftBousfieldLocalization.rightDerivedIdentity_essImage_iff,
  ``LeftBousfieldLocalization.exists_derivedUnit_iso,
  ``LeftBousfieldLocalization.bijective_precomp_of_weakEquivalence,
  ``kanQuillen_isFibrant_iff_kanComplex,
  ``kanQuillen_isFibrant_lt_joyal,
  ``joyal_weakEquivalences_lt_kanQuillen,
  ``kanQuillenBousfieldLocalization,
  ``isIso_toJoyalHoCat_map_iff,
  ``isIso_toKanQuillenHoCat_map_iff,
  ``joyalToKanHoCat,
  ``kanToJoyalHoCat,
  ``joyalKanHoCatAdjunction,
  ``joyalToKanHoCatIso,
  ``joyalToKanHoCat_isLocalization,
  ``kanToJoyalHoCatFullyFaithful,
  ``kanToJoyalHoCatIso,
  ``kanToJoyalHoCat_essImage_iff,
  ``exists_joyalKanHoCat_unit_iso,
  ``bijective_toJoyalHoCat_precomp]

-- Instance search finds the localization property, for the general case and for spaces.
universe u v

example {A : Type u} [CategoryTheory.Category.{v} A] [HomotopicalAlgebra.ModelCategory A]
    (h : LeftBousfieldLocalization A) : h.leftDerivedIdentity.IsLocalization
      ((modelWeakEquivalences h.model).map
        (HomotopicalAlgebra.weakEquivalences A).Q) := inferInstance

example : joyalToKanHoCat.{u}.IsLocalization
    (simplicialGeometricWeakEquivalences.{u}.map toJoyalHoCat.{u}) := inferInstance
