module

import HigherToposTheory

open HigherToposTheory.OrdinarySieveComparison

example : List Lean.Name :=
  [``homotopyYoneda,
    ``homotopyYoneda_obj,
    ``homotopyYoneda_map_homMk,
    ``homotopyYonedaFullyFaithful,
    ``restrictedHom,
    ``representableIso,
    ``representableNatIso,
    ``sieve_arrow_iff_factors,
    ``sieveIso,
    ``sieveIso_commutes]
