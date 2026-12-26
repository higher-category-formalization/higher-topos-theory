module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.4.1.2: condition (1) based homotopy-set characterization and full 5-way TFAE
example : List Lean.Name := [
  ``SimplicialHomotopyGroup.equivPiZero,
  ``SimplicialHomotopyGroup.equivPiZero_mk,
  ``SimplicialHomotopyGroup.equivPiZero_symm_mk,
  ``HasKappaSmallHomotopyInvariants,
  ``hasKappaSmallHomotopyInvariants_lift_iff,
  ``hasKappaSmallHomotopyInvariants_iff_piZero_and_pos,
  ``hasKappaSmallHomotopyInvariants_iff_of_categoricalEquivalence,
  ``hasKappaSmallHomotopyInvariants_of_isEssentiallyKappaSmall,
  ``EssentiallySmallHomotopyCardinals.cardLT_components_of_fibration,
  ``isEssentiallyKappaSmall_of_hasKappaSmallHomotopyInvariants,
  ``isKappaSmall_minimalModel_of_hasKappaSmallHomotopyInvariants,
  ``isKappaSmall_of_isMinimalQuasicategory_of_hasKappaSmallHomotopyInvariants,
  ``isEssentiallyKappaSmall_iff_hasKappaSmallHomotopyInvariants,
  ``essentiallyKappaSmall_tfae]
