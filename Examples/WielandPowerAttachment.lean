module

import HigherToposTheory.Chapter7.WielandPowerAttachment

/-! The relation at two allows the identity on the bottom sphere to extend
from the fourth-power attachment to the square attachment. At zero even
the bottom-sphere identity extends to a retraction. -/

open HigherToposTheory HigherToposTheory.WielandPowerAttachment

namespace HigherToposTheoryExamples.WielandPowerAttachment

example : ∃ F : C(space 4, space 2), F.comp (bottom 4) = bottom 2 := by
  apply (extends_iff_pow_eq_one 4 (bottom 2) rfl).2
  rw [show 4 = 2 * 2 from rfl, pow_mul, bottomClass_pow, one_pow]

example : ∃ r : C(space 0, EuclideanSphere 2),
    Function.LeftInverse r (bottom 0) := by
  obtain ⟨r, hr⟩ := (extends_iff_pow_eq_one 0 (ContinuousMap.id _) rfl).2 (pow_zero _)
  exact ⟨r, DFunLike.congr_fun hr⟩

end HigherToposTheoryExamples.WielandPowerAttachment
