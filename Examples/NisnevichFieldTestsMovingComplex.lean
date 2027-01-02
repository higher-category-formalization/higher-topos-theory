module

import HigherToposTheory.Chapter7.NisnevichFieldTests
import Mathlib.Basic.Complex.Basic

/-! The actual real-to-complex field extension underlying the existing
Examples/NisnevichSchemeLifts negative control, now exercised within the
small residue-field presentation without scheme-theory imports. -/

open HigherToposTheory.NisnevichFieldTests

namespace HigherToposTheory.NisnevichFieldTestsMovingComplex

private theorem ofReal_not_surj : ¬ Function.Surjective Complex.ofRealHom := by
  intro h
  obtain ⟨r, hr⟩ := h Complex.I
  have he := congrArg Complex.im hr
  change (r : ℂ).im = Complex.I.im at he
  simp at he

private abbrev κ (_ : PUnit.{1}) : Type := ℝ
private abbrev ky (_ : PUnit.{1}) (_ : PUnit.{1}) : Type := ℂ
private def p (_ : PUnit.{1}) (_ : PUnit.{1}) : PUnit.{1} := PUnit.unit
private def ρ (i : PUnit.{1}) (y : PUnit.{1}) : κ (p i y) →+* ky i y :=
  Complex.ofRealHom

-- The family is not completely decomposed, as its residue field map is
-- the genuine non-surjective inclusion of the reals into the complexes.
example : ¬ AllFields κ ky p ρ := by
  intro h
  obtain ⟨i, y, _, hb⟩ := (allFields_iff_trivialResidues κ ky p ρ).mp h PUnit.unit
  exact ofReal_not_surj hb.surjective

-- Over the larger testing field ℂ the same given point does lift.
example : ∃ (i : PUnit.{1}) (t : Point (ky i) ℂ),
    push κ ky p ρ i t = ⟨PUnit.unit, Complex.ofRealHom⟩ := by
  refine ⟨PUnit.unit, ⟨PUnit.unit, RingHom.id ℂ⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  exact RingHom.id_comp Complex.ofRealHom

-- But the original identity test over ℝ has no lift along that same point map
-- and same residue map, applying the actual stronger negative theorem.
example : ¬ ∃ (i : PUnit.{1}) (t : Point (ky i) ℝ),
    push κ ky p ρ i t = ⟨PUnit.unit, RingHom.id ℝ⟩ := by
  rintro ⟨i, ⟨y, r⟩, h⟩
  change (⟨PUnit.unit, r.comp Complex.ofRealHom⟩ : Point κ ℝ) =
    ⟨PUnit.unit, RingHom.id ℝ⟩ at h
  have hr : r.comp Complex.ofRealHom = RingHom.id ℝ :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (larger_test_is_not_identity_test Complex.ofRealHom ofReal_not_surj).2 ⟨r, hr⟩

end HigherToposTheory.NisnevichFieldTestsMovingComplex
