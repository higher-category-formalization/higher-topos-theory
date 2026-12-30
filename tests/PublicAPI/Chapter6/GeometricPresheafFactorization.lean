module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Factorization of a geometric morphism into presheaves (HTT 6.3.4.5)
example : List Lean.Name :=
  [``GeometricPresheafFactorization.exists_geometricTriangle,
    ``GeometricPresheafFactorization.exists_geometricPresheafFactorization,
    ``GeometricPresheafFactorization.CompactSitePresentation,
    ``GeometricPresheafFactorization.restrict,
    ``GeometricPresheafFactorization.restrict_eq_ambientLift_map_pre,
    ``GeometricPresheafFactorization.hasInvertibleYonedaRestrictionMate,
    ``GeometricPresheafFactorization.presentable_of_topos]

-- The body of `restrict` is exposed, so its comparison with precomposition is definitional.
example {C D : SSet.{0}} (g : C ⟶ D) :
    GeometricPresheafFactorization.restrict.{0,1} g = PresheafAmbient.ambientLift.{0,1}.map
      ((MonoidalClosed.pre ((SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map g))).app
        spaces.{0}) :=
  rfl
