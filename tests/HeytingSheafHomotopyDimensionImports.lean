module

import HigherToposTheory.Chapter7.HeytingSheafHomotopyDimension

/-!
Import regression test: the statements on homotopy dimension and hypercompleteness for sheaves of
spaces on Heyting spaces can be used after importing only
`HigherToposTheory.Chapter7.HeytingSheafHomotopyDimension`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

example [IsHeytingSpace X] (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  hasHomotopyDimensionLE_sheavesOfSpace_of_isHeytingSpace X hX

example [IsHeytingSpace X] (hX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f)
    {U : Opens (ULift.{u + 1} X)} (hU : IsCompact (U : Set (ULift.{u + 1} X))) :
    Function.Surjective (mapπ₀ (sheafSectionsRestriction F (le_top : U ≤ ⊤))) :=
  hf.surjective_mapπ₀_sheafSectionsRestriction hX ht hU

example [IsHeytingSpace X] (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n ∧
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ ∧
    HasEnoughPoints (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  ⟨hX.isLocallyOfHomotopyDimensionLE_sheavesOfSpace, hX.hypercompletion_sheavesOfSpace_eq_top,
    hX.hasEnoughPoints_sheavesOfSpace⟩

example [NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_sheavesOfSpace_eq_top_of_noetherianSpace hX
