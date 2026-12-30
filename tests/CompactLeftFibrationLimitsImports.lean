module

import HigherToposTheory.Chapter4.SimplexCategoryCardinality
import HigherToposTheory.Chapter5.CompactLeftFibrationLimits

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

-- For an uncountable cardinal, the homotopy limit over a category with countably many arrows is
-- compact, in the model-categorical form of HTT §A.2.8 and with separate universes.
example {C : SSet.{1}} [HomotopicalAlgebra.ModelCategory (Over C)]
    (hCof : HomotopicalAlgebra.cofibrations (Over C) = covariantCofibrations C)
    (hW : HomotopicalAlgebra.weakEquivalences (Over C) = covariantHEquivalences C)
    {κ : Cardinal.{2}} (hκ : Cardinal.aleph0 < κ)
    (hC : HasSmallKappaFilteredColimits.{1, 2, 0} C κ) {J : Type 1} [SmallCategory J]
    [Countable (Arrow J)] {F : J ⥤ Over C}
    (hF : ∀ j, IsKappaCompactLeftFibration.{1, 2, 0} κ (F.obj j)) {c : Cone F}
    (hc : IsHomotopyLimit c) (hpt : leftFibrations c.pt.hom) :
    IsKappaCompactLeftFibration.{1, 2, 0} κ c.pt := by
  refine .of_isCovariantHomotopyLimit hC (hasCardinalLT_nerve_nonDegenerate_of_arrow hκ ?_) hF
    ((isCovariantHomotopyLimit_iff_isHomotopyLimit hCof hW c).2 hc) hpt
  exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_lt (by simpa using hκ)

-- The index `ℕᵒᵖ` of a tower qualifies, raised to the universe of the base.
example {κ : Cardinal.{2}} (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT (nerve (AsSmall.{1} ℕᵒᵖ)).N κ := by
  let e : Arrow (AsSmall.{1} ℕᵒᵖ) → ℕ × ℕ := fun f ↦
    ((AsSmall.down.obj f.left).unop, (AsSmall.down.obj f.right).unop)
  have he : Function.Injective e := by
    rintro ⟨⟨a⟩, ⟨b⟩, f⟩ ⟨⟨a'⟩, ⟨b'⟩, g⟩ h
    obtain rfl : a = a' := Opposite.unop_injective (congrArg Prod.fst h)
    obtain rfl : b = b' := Opposite.unop_injective (congrArg Prod.snd h)
    exact congrArg Arrow.mk (ULift.down_injective (Subsingleton.elim (α := a ⟶ b) f.down g.down))
  have := he.countable
  exact hasCardinalLT_nerve_nonDegenerate_of_arrow hκ
    ((Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_lt (by simpa using hκ))

example : List Lean.Name :=
  [``IsCovariantHomotopyLimit, ``isCovariantInjectivelyFibrant_iff,
    ``leftFibrations_of_isCovariantInjectivelyFibrant, ``isKappaCompactLeftFibration_limit,
    ``hasCardinalLT_simplices_nerve_of_arrow, ``IsKappaCompactLeftFibration.piObj,
    ``leftFibrations_relativeNerveOverProjection, ``isPullback_relativeNerveOverProjection,
    ``trivialKanFibrations_sectionSpaceRestriction_relativeNerveOver]

end HigherToposTheory
