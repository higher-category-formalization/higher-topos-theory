module

import HigherToposTheory.Chapter7.NisnevichFieldTests
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat

/-! A genuine moving family of field-valued points in the original residue presentation:
the target points are Bool, the family members swap them, and each residue-field map
is the actual nonidentical ULift ring equivalence. No scheme-theory import is needed. -/

open HigherToposTheory.NisnevichFieldTests

namespace HigherToposTheory.NisnevichFieldTestsMoving

private abbrev κ (_ : Bool) : Type := ℚ
private abbrev ky (_ : Bool) (_ : PUnit.{1}) : Type := ULift.{0} ℚ

local instance κField (x : Bool) : Field (κ x) := inferInstanceAs (Field ℚ)
local instance kyField (i : Bool) (y : PUnit.{1}) : Field (ky i y) :=
  inferInstanceAs (Field (ULift.{0} ℚ))

private def p (i : Bool) (_ : PUnit.{1}) : Bool := !i

private def ρ (i : Bool) (y : PUnit.{1}) : κ (p i y) →+* ky i y :=
  (ULift.ringEquiv : ULift.{0} ℚ ≃+* ℚ).symm.toRingHom

-- The family point and field maps are the actual given maps.
example : p false PUnit.unit = true := rfl
example : p true PUnit.unit = false := rfl
example : ρ true PUnit.unit (3 : ℚ) = (⟨3⟩ : ULift.{0} ℚ) := rfl

private theorem residueWitness : ResidueIdentities κ ky p ρ := by
  intro x
  refine ⟨!x, ⟨PUnit.unit, (ULift.ringEquiv : ULift.{0} ℚ ≃+* ℚ).toRingHom⟩, ?_⟩
  cases x <;> refine Sigma.ext rfl (heq_of_eq ?_) <;> exact RingHom.ext (fun _ ↦ rfl)

-- Read back the original residue map's bijectivity from its actual retraction.
example : TrivialResidues κ ky p ρ :=
  (residueIdentities_iff_trivialResidues κ ky p ρ).mp residueWitness

-- Recover a genuine lift in every test field from the actual bijective family.
private theorem allTests : AllFields κ ky p ρ :=
  (allFields_iff_trivialResidues κ ky p ρ).mpr
    ((residueIdentities_iff_trivialResidues κ ky p ρ).mp residueWitness)

example (K : Type) [Field K] (s : Point κ K) :
    ∃ (i : Bool) (t : Point (ky i) K), push κ ky p ρ i t = s :=
  allTests K inferInstance s

-- An actual identity at the target point true, not merely existence of a
-- lift at some unspecified point.
example : ∃ t : Point (ky false) ℚ,
    push κ ky p ρ false t = ⟨true, RingHom.id ℚ⟩ := by
  refine ⟨⟨PUnit.unit, (ULift.ringEquiv : ULift.{0} ℚ ≃+* ℚ).toRingHom⟩,
    Sigma.ext rfl (heq_of_eq ?_)⟩
  exact RingHom.ext (fun _ ↦ rfl)

end HigherToposTheory.NisnevichFieldTestsMoving
