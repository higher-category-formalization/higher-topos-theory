module

import HigherToposTheory

open HigherToposTheory

-- Sheaves on finite Alexandrov spaces and global sections of constant sheaves
example : List Lean.Name := [
  ``FiniteAlexandrovSheafShape.constDiagramFunctor_isLeftAdjoint_evalAtVertex_top,
  ``FiniteAlexandrovSheafShape.isSheaf_iff_smallestRightKan,
  ``FiniteAlexandrovSheafShape.smallestFullRestriction,
  ``FiniteAlexandrovSheafShape.trivialKanFibrations_smallestFullRestriction,
  ``FiniteAlexandrovSheafShape.nonempty_equiv_π₀_constantSheaf_globalSections,
  ``FiniteAlexandrovSheafShape.uliftNerveIso,
  ``FiniteAlexandrovSheafShape.principalOpen,
  ``FiniteAlexandrovSheafShape.principalFunctor,
  ``FiniteAlexandrovSheafShape.principalNerveIso,
  ``FiniteAlexandrovSheafShape.principalRestriction,
  ``FiniteAlexandrovSheafShape.principalNerveIso_basisInclusion_app,
  ``FiniteAlexandrovSheafShape.trivialKanFibrations_principalRestriction,
  ``FiniteAlexandrovSheafShape.categoricalEquivalences_principalRestriction,
  ``FiniteAlexandrovSheafShape.nonempty_equiv_π₀_constantSheaf_globalSections_alexandrov,
  ``FiniteAlexandrovSheafShape.crownCoefficients,
  ``FiniteAlexandrovSheafShape.crownGlobalSections,
  ``FiniteAlexandrovSheafShape.crownMapClassesEquiv,
  ``FiniteAlexandrovSheafShape.crownMapClassesEquiv_nerveMap,
  ``FiniteAlexandrovSheafShape.simplicialMapClass_nerveMap,
  ``FiniteAlexandrovSheafShape.finite_crown,
  ``FiniteAlexandrovSheafShape.simplicialMapClass_norm_ne,
  ``FiniteAlexandrovSheafShape.simplicialMapClass_eq_norm,
  ``FiniteAlexandrovSheafShape.nonempty_equiv_bool_π₀_crown_globalSections,
  ``FiniteAlexandrovSheafShape.not_surjective_crown_globalSections,
  ``FiniteAlexandrovSheafShape.not_surjective_crown_realization]
