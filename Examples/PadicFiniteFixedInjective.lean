module

import HigherToposTheory.Chapter7.PadicInjectiveStalkAcyclicity
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.AB

/-! The native adjunction at a nontrivial quotient and a concrete injective
abelian sheaf obtained from an injective presentation. -/

noncomputable section

open CategoryTheory Rep HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicFiniteFixedInjective

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local notation "Q" => Multiplicative (ZMod 2)

private abbrev V := Rep.leftRegular ℤ Q
private abbrev A := inflateFiniteDiscreteRep (p := 2) 1 V
private abbrev F := (discreteIntegralToAbelianSheaf 2).obj A

/-- The finite-level adjunction sends the identity of the inflated actual
regular representation to its native fixed representation, retaining the
basis unit. -/
example :
    let f := finiteIntegralInflationHomEquiv (p := 2) 1 V A (𝟙 A)
    (f.hom (MonoidAlgebra.single 1 1)).val = MonoidAlgebra.single 1 1 := rfl

/-- The genuine injective presentation of this abelian sheaf gives a stalk
whose level-one ordinary coefficient representation is injective. -/
example : Injective (ordinaryFiniteRep (abelianStalkTopRep (Injective.under F)) 1) :=
  injective_ordinaryFiniteRep_abelianStalk (Injective.under F) 1

/-- The stalk of the injective presentation of the nontrivial inflated
regular-representation sheaf has vanishing actual H¹ and H⁴. -/
example :
    Subsingleton (continuousCohomology 1 (abelianStalkTopRep (Injective.under F))) ∧
    Subsingleton (continuousCohomology 4 (abelianStalkTopRep (Injective.under F))) :=
  ⟨stalk_continuousCohomology_succ_subsingleton (Injective.under F) 0,
    stalk_continuousCohomology_succ_subsingleton (Injective.under F) 3⟩

end HigherToposTheory.Examples.PadicFiniteFixedInjective
