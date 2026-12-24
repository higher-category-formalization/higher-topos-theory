module

import HigherToposTheory.Chapter7.AlexandrovCrownMonodromy

/-!
Import and exposure check for `HigherToposTheory.Chapter7.AlexandrovCrownMonodromy`.
-/

open Set CategoryTheory HigherToposTheory.AlexandrovCrown

example : List Lean.Name := [
  ``P,
  ``rel,
  ``principal_minimal,
  ``principal_basis,
  ``cover_principal,
  ``comparable_equal,
  ``every_map_constant,
  ``not_T1,
  ``B,
  ``val,
  ``edge,
  ``Edges,
  ``lab,
  ``system,
  ``edges,
  ``parity,
  ``norm,
  ``norm_parity,
  ``map_lab,
  ``gauge,
  ``gauge_eq,
  ``isoBool,
  ``normIso,
  ``norm_hom_eq,
  ``parity_naturality,
  ``iso_iff,
  ``component,
  ``components,
  ``all_homotopic,
  ``homotopy_classes_subsingleton,
  ``comparison_not_surjective,
  ``Sections,
  ``HigherToposTheory.AlexandrovCrown.restrict,
  ``unique_gluing,
  ``restrict_refl,
  ``restrict_comp,
  ``two_chart_cover,
  ``chart_overlap,
  ``localTrivial,
  ``globalToHom,
  ``twisted_no_global,
  ``untwisted_global,
  ``principal_sheets_distinct,
  ``chart,
  ``chart_natural]

-- Verify `module`-boundary exposure of instances and computational definitions.
example : P.a ≤ P.c := trivial
example : parity (edges (norm true)) = true := rfl
example : components (component (norm true)) = true := rfl
example : components (component (norm false)) = false := rfl
example (s : Sections (norm true) (Ici P.a)) :
    restrict (Subset.rfl : Ici P.a ⊆ Ici P.a) (chart Subset.rfl s) = chart Subset.rfl s :=
  chart_natural Subset.rfl Subset.rfl s
