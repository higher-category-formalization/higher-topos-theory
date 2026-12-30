module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Strict local lifting for simplicial presheaves
example : List Lean.Name := [
  ``StrictLocalLifting.LocallyLift,
  ``StrictLocalLifting.locallyLift_iff,
  ``StrictLocalLifting.locallyLift_iff_exists,
  ``StrictLocalLifting.StrictLocalAcyclic,
  ``StrictLocalLifting.strictLocalAcyclic_iff,
  ``StrictLocalLifting.localLift_finite_mono,
  ``StrictLocalLifting.LocallyLift.comp,
  ``StrictLocalLifting.LocallyLift.of_isPullback,
  ``StrictLocalLifting.StrictLocalAcyclic.id,
  ``StrictLocalLifting.StrictLocalAcyclic.comp,
  ``StrictLocalLifting.StrictLocalAcyclic.of_isPullback]
