module

import HigherToposTheory

open HigherToposTheory

-- Actual simplicial finite domination of compact Kan complexes
example : List Lean.Name := [
  ``exists_extension_of_anodyneExtensions,
  ``isSplitEpi_toKanHomotopyCategory_map_iff_exists_homotopy_section,
  ``isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization,
  ``isSplitEpi_toKanHomotopyCategory_map_iff_exists_anodyne_factorization_section,
  ``exists_kanReplacement_domination_of_isSplitEpi,
  ``exists_anodyne_kan_domination_of_isSplitEpi,
  ``nonempty_retract_toKanHomotopyCategory_iff_exists_anodyne_domination,
  ``SimplicialFiniteDomination,
  ``SimplicialFiniteDomination.sourceMap,
  ``SimplicialFiniteDomination.geometricWeakEquivalence_unit,
  ``SimplicialFiniteDomination.isSplitEpi_sourceMap,
  ``SimplicialFiniteDomination.retract_toKanHomotopyCategory,
  ``exists_finite_subcomplex_anodyne_domination_of_isCompactObject,
  ``isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination,
  ``isCompactObject_spaces_iff_exists_anodyne_finite_domination]
