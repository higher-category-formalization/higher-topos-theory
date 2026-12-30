module

import HigherToposTheory.Chapter3.EnrichedModel.ExcellentTransfer

open CategoryTheory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.SquareZeroCofibrancy
open scoped HigherToposTheory.SquareZeroCofibrancy

-- The corrected HTT Lemma A.3.2.20 detects that the square-zero model has a noncofibrant
-- object: sets are excellent and the copower of the unit is monoidal left Quillen, but the
-- target is not excellent.
example : ¬ ∀ X : Counterexample.{0}, IsCofibrant X := fun h ↦
  (not_isExcellentModelCategory_of_monoidal_isQuillenAdjunction.{0}).2.2.2.2
    ((isExcellentModelCategory_iff_allCofibrant_of_monoidal_isQuillenAdjunction
      copowerUnitAdjunction_isQuillenAdjunction isExcellentModelCategory_type
      satisfiesAxiomsOneToFour_counterexample).2 h)

-- Along the identity functor the corrected lemma recovers the excellence of sets.
example : IsExcellentModelCategory (Type 0) :=
  isExcellentModelCategory_of_monoidal_isQuillenAdjunction (F := 𝟭 (Type 0))
    (adj := Adjunction.id) ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩ isExcellentModelCategory_type
    satisfiesAxiomsOneToFour_type type_allCofibrant
