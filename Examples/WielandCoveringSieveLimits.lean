module

import HigherToposTheory.Chapter7.WielandCoveringSieveLimits

/-! The genuine period-four to period-two covering sieve has a limit cone
of continuous-loop singular complexes, with the period-four circle as a
non-discrete compactly generated target. -/

noncomputable section

open CategoryTheory HigherToposTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandCoveringSieveLimits

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual degree-two covering sieve gives a limit cone in the Book's
spaces with non-discrete circle target. -/
example : IsLimitDiagram (wielandLoopSieveCone
      (Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2))))
      (wielandCircleCG 2 2)) := by
  apply wielandLoopSieveCone_isLimit
  refine (mem_wielandTopology_iff 2 _).2 ?_
  exact ⟨⟨2⟩, proj (by decide : 1 ≤ 2), Sieve.le_generate _ _ _ (Presieve.singleton_self _)⟩

end HigherToposTheory.Examples.WielandCoveringSieveLimits
