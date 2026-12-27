module

import HigherToposTheory.Chapter7.WielandAttachmentHomology

/-! Narrow-import consumer verifying that `WielandAttachmentHomology` exposes its public API
without `import all` and without importing the Book root `HigherToposTheory`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet
open HigherToposTheory HigherToposTheory.SphereAttachment HigherToposTheory.WielandPowerAttachment
open scoped Simplicial

example (d : C(EuclideanSphere 2, EuclideanSphere 2)) (R : AddCommGrpCat.{0}) :
    TopCat.singularHomology₀ε (SphereAttachment.space d) R ≫
        (singularHomologyZeroIso d R).inv =
      𝟙 (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).obj (SphereAttachment.space d)) :=
  ((singularHomologyZeroIso_hom d R).symm =≫ (singularHomologyZeroIso d R).inv).trans
    (singularHomologyZeroIso d R).hom_inv_id

example (k : ℕ) (f : TopCat.toSSet.obj (WielandPowerAttachment.space k) ⟶ (Δ[0] : SSet.{0}))
    (n : ℕ) :
    IsIso (SSet.homologyMap f
      (ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ))) n) := by
  have : QuasiIso (SSet.chainComplexMap f
      (ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ)))) :=
    quasiIso_chainComplexMap_toSSet_localized k f
  exact inferInstance

example : List Lean.Name := [
  ``singularHomologyZeroIso,
  ``singularHomologyZeroIso_hom,
  ``singularHomology_exact,
  ``singularHomology_universal,
  ``singularHomology_acyclic_of_isIso_nsmul,
  ``singularHomology_integral,
  ``singularHomology_integral_zero,
  ``nontrivial_localizationAway,
  ``singularHomology_localized_acyclic,
  ``singularHomology_rational_acyclic,
  ``singularHomology_modSelf,
  ``singularHomology_coprime_acyclic,
  ``isIso_homologyMap_zero_toSSet,
  ``quasiIso_chainComplexMap_toSSet_of_isIso_nsmul,
  ``quasiIso_singularChainComplexMap_of_isIso_nsmul,
  ``quasiIso_chainComplexMap_toSSet_module_of_isUnit,
  ``quasiIso_chainComplexMap_toSSet_localized,
  ``quasiIso_singularChainComplexMap_localized]
