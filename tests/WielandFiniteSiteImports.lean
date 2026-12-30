module

import HigherToposTheory.Chapter7.WielandFiniteSite

/-! The small model and the underlying sets should compute pullbacks through
a single import, without an extra import for the finite-action instances. -/

open CategoryTheory Limits
open HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

example : HasFiniteLimits (FiniteActions p) := inferInstance

example {X Y Z : FiniteSite p} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback ((finitePoints p).map (pullback.fst f g))
      ((finitePoints p).map (pullback.snd f g)) ((finitePoints p).map f) ((finitePoints p).map g) :=
  (IsPullback.of_hasPullback f g).map (finitePoints p)
