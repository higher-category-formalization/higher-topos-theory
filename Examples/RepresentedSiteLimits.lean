module

import HigherToposTheory.Chapter6.RepresentedSiteLimits

/-! For the actual non-discrete circle target, the original covering sieve
of the Wieland site becomes a limit under the actual contravariant
represented restriction along printed Yoneda. -/

noncomputable section

open CategoryTheory HigherToposTheory HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.LocalEquivalences

namespace HigherToposTheory.Examples.RepresentedSiteLimits

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def cover : Sieve (⟨1⟩ : WielandObj 2) :=
  Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))

/-- The entire native represented cone of the actual covering sieve is a
limit for the original loop-space presheaf with circle target. -/
example : IsLimitDiagram (representedCocone
    (circleLoopSpacePresheaf 2 (cgForgetToTop.obj (wielandCircleCG 2 2)))
    (wielandSieveSiteCocone cover ≫ printedYonedaEmbedding (nerve (WielandObj 2)))) := by
  apply wielandSieveSiteCocone_represented_isLimit
  exact (mem_wielandTopology_iff 2 cover).2
    ⟨⟨2⟩, proj (by decide : 1 ≤ 2), Sieve.le_generate _ _ _ (Presieve.singleton_self _)⟩

end HigherToposTheory.Examples.RepresentedSiteLimits
