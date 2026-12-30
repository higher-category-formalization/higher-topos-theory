module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheafComparison

/-!
# `F₀` in two topologies

HTT Remark 6.2.2.15 defines `F₀` from a sieve alone. For topologies `J ≤ J'` and a `J`-covering
sieve `S`, the presheaves `F₀` built from `J`, from `J'` and from the chaotic topology are all
equivalent. For the maximal sieve this compares `F₀` in an arbitrary topology with `F₀` in the
chaotic topology.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.SieveLimitPresheafComparison

universe u

/-- For topologies `J ≤ J'` and a `J`-covering sieve, `F₀` built from `J'` agrees with the presheaf
`F₀` of the arbitrary sieve. -/
example {C : SSet.{u}} [C.Quasicategory] {J J' : InfinityGrothendieckTopology C}
    (hJ : ∀ c, J.sieves c ⊆ J'.sieves c) {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (F : (presheaves C) _⦋0⦌) :
    IsIsomorphic (HomotopyCategory.mk (sieveLimitPresheaf J' S (hJ c hS) F))
      (HomotopyCategory.mk (sieveLimitPresheafOfSieve S F)) :=
  let ⟨e₁⟩ := isIsomorphic_sieveLimitPresheaf_of_le hJ S hS F
  let ⟨e₂⟩ := isIsomorphic_sieveLimitPresheaf_sieveLimitPresheafOfSieve J S hS F
  ⟨e₁.symm ≪≫ e₂⟩

/-- For the maximal sieve, `F₀` in any topology agrees with `F₀` in the chaotic topology. -/
example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌)
    (F : (presheaves C) _⦋0⦌) :
    IsIsomorphic (HomotopyCategory.mk (sieveLimitPresheaf J ⊤ (J.top_mem' c) F))
      (HomotopyCategory.mk (sieveLimitPresheafOfSieve (⊤ : ObjectSieve c) F)) :=
  isIsomorphic_sieveLimitPresheaf_sieveLimitPresheafOfSieve J ⊤ (J.top_mem' c) F

end HigherToposTheory.Examples.SieveLimitPresheafComparison
