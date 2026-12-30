module

import HigherToposTheory.Chapter7.BarCohomologyInflation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-! A nonidentity cyclic quotient on the actual bar resolution and ordinary cohomology. -/

open CategoryTheory Rep Finsupp HigherToposTheory.BarCohomologyInflation

namespace HigherToposTheory.Examples.BarCohomologyInflation

local notation "G" => Multiplicative (ZMod 4)
local notation "H" => Multiplicative (ZMod 2)

/-- Actual reduction from the cyclic group of order four to order two. -/
def reduction : G →* H :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- In degree two, the actual map sends the tuple `(1,3)` and coefficient group
index 2 to `(1,1)` and group index 0, retaining the integral coefficient 5. -/
example : ((barQuotientMap (R := ℤ) reduction).f 2).hom
    (Finsupp.single ![Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd 3]
      (MonoidAlgebra.single (Multiplicative.ofAdd 2) (5 : ℤ))) =
    Finsupp.single ![Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd 1]
      (MonoidAlgebra.single (Multiplicative.ofAdd 0) (5 : ℤ)) := by
  rw [barQuotientMap_f, barMapComponent_single]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The underlying trivial integral coefficient map for the actual restriction. -/
def coefficientMap : Rep.res reduction (Rep.trivial ℤ H ℤ) ⟶ Rep.trivial ℤ G ℤ :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- The genuine ordinary group cohomology map is represented by the actual bar map
and coefficient morphism in every degree. -/
example (n : ℕ) : groupCohomology.map reduction coefficientMap n ≫
    (HomologicalComplex.homologyMapIso
      (groupCohomology.inhomogeneousCochainsIso (Rep.trivial ℤ G ℤ)) n).hom =
    (HomologicalComplex.homologyMapIso
      (groupCohomology.inhomogeneousCochainsIso (Rep.trivial ℤ H ℤ)) n).hom ≫
      HomologicalComplex.homologyMap (pullbackHomCochains reduction (barQuotientMap reduction) coefficientMap) n :=
  barHomologyIso_natural reduction coefficientMap n

end HigherToposTheory.Examples.BarCohomologyInflation
