module

import HigherToposTheory.Chapter1.EuclideanSpherePowerHomology

/-! Narrow-import consumer verifying that `SimplicialSingularHomology` and
`EuclideanSpherePowerHomology` expose their full public API without `import all`,
without importing the Book root `HigherToposTheory`, and without any Chapter 7 imports. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open HigherToposTheory HigherToposTheory.SpherePower

example (o : EuclideanSphere 2) (k : ℕ) (R : AddCommGrpCat.{0}) :
    Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).obj
        (TopCat.of (EuclideanSphere 2)) ≅ R) ∧
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj R).obj
        (TopCat.of (EuclideanSphere 2))) ∧
      (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom (powerMap o k)) =
        k • 𝟙 _) ∧
      (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).map (TopCat.ofHom (powerMap o k)) =
        𝟙 _) :=
  ⟨nonempty_singularHomologySphereTwoIso R,
    isZero_singularHomologySphereTwo R 1 (by decide) (by decide),
    singularHomology_map_powerMap o k R (by decide),
    singularHomology_map_powerMap_zero_deg o k R⟩

example (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    SSet.homologyMap (sSetTopAdj.unit.app K) R n ≫ (sSetToSingularIso K R n).inv =
      𝟙 (K.homology R n) :=
  ((sSetToSingularIso_hom K R n).symm =≫ (sSetToSingularIso K R n).inv).trans
    (sSetToSingularIso K R n).hom_inv_id

example : List Lean.Name := [
  ``sSetToSingularIso,
  ``sSetToSingularIso_hom,
  ``sSetToSingularIso_naturality,
  ``singularHomology_map_eq_of_homotopic,
  ``isZero_singularHomology_of_contractible,
  ``singularHomology_map_const_eq_zero,
  ``isZero_sSet_homology_of_contractible_realization,
  ``isIso_sSetPair_chainComplexMap_of_isPushout,
  ``sSet_homologyMap_comp_homology₀ε,
  ``nonempty_singularHomologySphereTwoIso,
  ``isZero_singularHomologySphereTwo,
  ``singularHomologyZeroSphereTwoIso,
  ``singularHomology_map_powerMap,
  ``singularHomology_map_powerMap_zero_deg]
