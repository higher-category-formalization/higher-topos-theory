module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf

/-!
# `F₀` for the maximal sieve

HTT Remark 6.2.2.15 computes `F₀(f)` as the limit of `E ↦ F(E)` over the pullback sieve
`f^* C⁽⁰⁾_{/c}`. The maximal sieve covers in every Grothendieck topology and its pullback along
every `f : d ⟶ c` is again maximal, so for `C⁽⁰⁾_{/c} = C_{/c}` the value `F₀(f)` is the limit of
`F` over the whole overcategory `C_{/d}`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.SieveLimitPresheaf

universe u

private theorem eqRec_top {C : SSet.{u}} {a b : C _⦋0⦌} (h : a = b) :
    (h ▸ (⊤ : ObjectSieve a)) = ⊤ := by
  subst h; rfl

/-- For the maximal sieve, in any Grothendieck topology, `F₀(f)` is the limit of `F` over the
whole overcategory `C_{/d}` of the source `d` of `f`. -/
example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌)
    (F : (presheaves C) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSieveLimit (⊤ : ObjectSieve (edgeVertex (overVertexEdge c v) 0)) F
      ((presheaves.vertexEquiv _ (sieveLimitPresheaf J ⊤ (J.top_mem' c) F)).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm v))) := by
  have h := isSieveLimit_sieveLimitPresheaf J ⊤ (J.top_mem' c) F v
  rwa [eqRec_top, ObjectSieve.pullback_top] at h

end HigherToposTheory.Examples.SieveLimitPresheaf
