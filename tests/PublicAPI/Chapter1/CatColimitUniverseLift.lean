module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.CatULift,
  ``HigherToposTheory.CatULift.category,
  ``HigherToposTheory.CatULift.hom_ext,
  ``HigherToposTheory.CatULift.id_down,
  ``HigherToposTheory.CatULift.comp_down,
  ``HigherToposTheory.CatULift.upFunctor,
  ``HigherToposTheory.CatULift.downFunctor,
  ``HigherToposTheory.CatULift.upFunctor_comp_downFunctor,
  ``HigherToposTheory.CatULift.downFunctor_comp_upFunctor,
  ``HigherToposTheory.Cat.uliftFunctor,
  ``HigherToposTheory.Cat.hoULiftHom,
  ``HigherToposTheory.Cat.hoULiftInv,
  ``HigherToposTheory.Cat.hoULiftIsoApp,
  ``HigherToposTheory.Cat.hoFunctorULiftIso,
  ``HigherToposTheory.Cat.uliftFunctor_preservesColimits]
