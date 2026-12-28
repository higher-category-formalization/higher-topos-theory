module

public import HigherToposTheory.Chapter7.WielandGEM
public import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Kan complexes in the Wieland tower

The tuple model of a generalized Eilenberg–MacLane space inherits the Kan
property from the categorical product of its cocycle complexes.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The target of each tower attachment is Kan for any family of degrees. -/
theorem gem_kanComplex {ι : Type} (d : ι → ℕ) : (gem d).KanComplex := by
  let X : ι → SSet.{0} := fun i ↦ cocycles (ZMod 2) (d i)
  let e : gem d ≅ ∏ᶜ X :=
    (gemIsLimit d).conePointUniqueUpToIso (limit.isLimit (Discrete.functor X))
  have : (∏ᶜ X).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi X (fun _ ↦ inferInstance)
  exact isFibrant_of_fibration e.hom

end HigherToposTheory.WielandTower
