module

import HigherToposTheory.Chapter7.WielandOuterSieveFiber

/-! If the outer sieve arrow has standard orbit domain, the identity probe
in that fiber is terminal even in the full pointwise comma category. -/

open CategoryTheory Limits HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X) {U : WielandObj p}
    (a : (orbitInclusion p).obj U ⟶ X) (ha : R a)

example :
    let s := R.arrows.categoryMk a ha
    IsTerminal ((includeProbe (orbitInclusion p) R s).obj (CostructuredArrow.mk (𝟙 _))) := by
  intro s
  let adj := pushProbeAdj (orbitInclusion p) R s
  let t := CostructuredArrow.mkIdTerminal (S := orbitInclusion p) (Y := U)
  apply IsTerminal.ofUniqueHom (fun z ↦ (adj.homEquiv _ _) (t.from ((pushProbe _ _ _).obj z)))
  intro z f
  apply (adj.homEquiv _ _).symm.injective
  exact t.hom_ext _ _

end
